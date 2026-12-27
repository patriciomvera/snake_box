import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s31472 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116553870278663) (lf 57349) (lf 57349)) (node (lf 2214846487) (lf 8486340043499488362550) (lf 2214846487) (lf 2214846487)) (node (lf 55530236715075) (lf 7305577260705321746440) (lf 55530236715075) (lf 55530236715075)) (node (lf 60480320979018) (lf 8781623065464292442182) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 10268778629) (lf 810731500642664472) (lf 10268778629) (lf 10268778629)) (node (lf 11611185285) (lf 116560715481146) (lf 11611185285) (lf 11611185285)) (node (lf 42336231399437) (lf 118756651761676) (lf 42336231399437) (lf 42336231399437)) (lf 1859795)) (node (node (lf 14026940553) (lf 837755297430192156) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 14227767368) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 7305631313796454940698) (lf 46734814781461) (lf 46734814781461)) (lf 3260687)) (node (node (lf 1253401) (lf 116559775957036) (lf 1253401) (lf 1253401)) (node (lf 65424633159703) (lf 131955623329876) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376087631) (lf 118758665027626) (lf 6376087631) (lf 6376087631)) (lf 3244369))) (node (node (node (lf 1597573) (lf 14228185172) (lf 1597573) (lf 1597573)) (node (lf 1318945) (lf 1053942375476953142) (lf 1318945) (lf 1318945)) (node (lf 954875284410613892) (lf 114358336749576) (lf 954875284410613892) (lf 954875284410613892)) (lf 62129856929839)) (node (node (lf 81000834017453136398098442) (lf 9371810764144247308312) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879637157) (lf 9371981919621785370682) (lf 11879637157) (lf 11879637157)) (node (lf 936861435992506508) (lf 720657308400746516) (lf 936861435992506508) (lf 936861435992506508)) (lf 16712130791)) (node (node (lf 14161207443) (lf 8855355975473992138780) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605713) (lf 15704342600) (lf 35737416605713) (lf 35737416605713)) (node (lf 972894631594852500) (lf 7674593220167616217120) (lf 972894631594852500) (lf 972894631594852500)) (lf 3244315)) (node (node (lf 119307280507017) (lf 9150620983040286703660) (lf 119307280507017) (lf 119307280507017)) (node (lf 32438948806682) (lf 126458467762266) (lf 32438948806682) (lf 32438948806682)) (node (lf 7181492323) (lf 13153894462) (lf 7181492323) (lf 7181492323)) (lf 10201653272))) (node (node (node (lf 1409392645) (lf 15435874311) (lf 1409392645) (lf 1409392645)) (node (lf 725166411895472272) (lf 126456051843126) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 44535120453701) (lf 7969930263337716285448) (lf 44535120453701) (lf 44535120453701)) (lf 140203907735727)) (node (node (lf 1187979) (lf 8486457120597125791768) (lf 1187979) (lf 1187979)) (node (lf 129204361732267) (lf 116561118134336) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893198023) (lf 122055723565076) (lf 13893198023) (lf 13893198023)) (lf 69826908110910)) (node (node (lf 83418980732527781374738436) (lf 9150620974244193681436) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460881) (lf 1117024657037197384) (lf 12953460881) (lf 12953460881)) (node (lf 5973286937) (lf 93469494558756) (lf 5973286937) (lf 5973286937)) (lf 3162411)) (node (node (lf 102815008792731) (lf 9150449850652492824628) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823216705591) (lf 128658296356966) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778798116) (lf 122059079008326) (lf 6778798116) (lf 6778798116)) (lf 864785690750451723))) (node (node (node (lf 1105927) (lf 1117019160754192486) (lf 1105927) (lf 1105927)) (node (lf 15235113123) (lf 7822284280641524072506) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 720652910354235404) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7583957040)) (node (node (lf 1140957193) (lf 9150666008041444212760) (lf 1140957193) (lf 1140957193)) (node (lf 26391299309604) (lf 8855473088855513284672) (lf 26391299309604) (lf 26391299309604)) (node (lf 131955422773452) (lf 96767089967126) (lf 131955422773452) (lf 131955422773452)) (lf 3350935)) (node (node (lf 7822230220957683957892) (lf 9371783753541599313964) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388627) (lf 139651667968076) (lf 12282388627) (lf 12282388627)) (node (lf 14967070923) (lf 93469628776486) (lf 14967070923) (lf 14967070923)) (lf 3227973)) (node (node (lf 17594132414476) (lf 9150566944242804670516) (lf 17594132414476) (lf 17594132414476)) (node (lf 4765294659) (lf 9371999957110039068772) (lf 4765294659) (lf 4765294659)) (node (lf 16577781959) (lf 972886377069330494) (lf 16577781959) (lf 16577781959)) (lf 12214255627)))) (node (node (node (node (lf 548869) (lf 1105992) (lf 548869) (lf 548869)) (node (lf 4228112411) (lf 7822284278442500816950) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 7969669054559328321544) (lf 55530505183301) (lf 55530505183301)) (lf 131407411962059)) (node (node (lf 221195) (lf 6863008534118911098904) (lf 221195) (lf 221195)) (node (lf 125906229502117) (lf 9371900854828492554298) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336164282380) (lf 936825693676224524) (lf 42336164282380) (lf 42336164282380)) (lf 2023543)) (node (node (lf 7674638256168252833928) (lf 864776895194464284) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468971) (lf 1080980466318344264) (lf 7449468971) (lf 7449468971)) (node (lf 396363501956268052) (lf 108861986488346) (lf 396363501956268052) (lf 396363501956268052)) (lf 3195157)) (node (node (lf 18143619768329) (lf 9371900847131911159852) (lf 18143619768329) (lf 18143619768329)) (node (lf 135801968320663) (lf 9150611997831264501844) (lf 135801968320663) (lf 135801968320663)) (node (lf 12913288357382577569822) (lf 936842186350641194) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3244383))) (node (node (node (lf 1204363) (lf 1117009263874179083) (lf 1204363) (lf 1204363)) (node (lf 87045020344130017658339344) (lf 7822338321638029361206) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1026937276964839556) (lf 882780298319216648) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 69826438324327)) (node (node (lf 95118293049477) (lf 10201137176) (lf 95118293049477) (lf 95118293049477)) (node (lf 1368201) (lf 918839882200711232) (lf 1368201) (lf 1368201)) (node (lf 6376005711) (lf 91269397528596) (lf 6376005711) (lf 6376005711)) (lf 16577781943)) (node (node (lf 1220629) (lf 8855392004271011168284) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795126800) (lf 1035953265466703944) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376022039) (lf 10737926176) (lf 6376022039) (lf 6376022039)) (lf 3178785)) (node (node (lf 119307817394313) (lf 7527091336166825705524) (lf 119307817394313) (lf 119307817394313)) (node (lf 12550750362) (lf 139652607492186) (lf 12550750362) (lf 12550750362)) (node (lf 15772459235) (lf 14496235582) (lf 15772459235) (lf 15772459235)) (lf 1035911486239457304))) (node (node (node (lf 4630683653) (lf 15704612970) (lf 4630683653) (lf 4630683653)) (node (lf 864779649611399312) (lf 139650191573046) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 44535120453641) (lf 666609714825691148) (lf 44535120453641) (lf 44535120453641)) (lf 140203773485263)) (node (node (lf 1695889) (lf 8486484142194890063896) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 9371900858127027437632) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714439) (lf 7305793440084505690132) (lf 16040714439) (lf 16040714439)) (lf 140204243271902)) (node (node (lf 117110136283283) (lf 9372062967922403770396) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 116561923440716) (lf 1466419) (lf 1466419)) (node (lf 136903762026649) (lf 107763145932836) (lf 136903762026649) (lf 136903762026649)) (lf 3178801)) (node (node (lf 120409073868947) (lf 1026919677798449204) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251522628260181950494) (lf 131957099724906) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369543845) (lf 122059347443786) (lf 15369543845) (lf 15369543845)) (lf 11543863340))) (node (node (node (lf 581639) (lf 7084252369413516525592) (lf 581639) (lf 581639)) (node (lf 55528894275619) (lf 918836583665827898) (lf 55528894275619) (lf 55528894275619)) (node (lf 129206375243971) (lf 7969732107153134878732) (lf 129206375243971) (lf 129206375243971)) (lf 16174948529)) (node (node (lf 2214731785) (lf 810733699665920028) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292645) (lf 9150666030031676768320) (lf 97318390292645) (lf 97318390292645)) (node (lf 131955422757008) (lf 111060741341206) (lf 131955422757008) (lf 131955422757008)) (lf 3260681)) (node (node (lf 1677910035) (lf 8412580083304722071596) (lf 1677910035) (lf 1677910035)) (node (lf 3557179428) (lf 8634112166567665778764) (lf 3557179428) (lf 3557179428)) (node (lf 122610245066907) (lf 108862791794726) (lf 122610245066907) (lf 122610245066907)) (lf 3162439)) (node (node (lf 88521223397517) (lf 131953475846196) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 9150639029324633423974) (lf 13356277955) (lf 13356277955)) (node (lf 1892581) (lf 999913472794427454) (lf 1892581) (lf 1892581)) (lf 12483387450)))) (node (node (node (node (lf 286739) (lf 126452897726536) (lf 286739) (lf 286739)) (node (lf 6375858207) (lf 8633941017687197483062) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 7969732104954111623176) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 130857656139946)) (node (node (lf 1269899) (lf 9150404799263056248856) (lf 1269899) (lf 1269899)) (node (lf 10846928735012479320070) (lf 128655343566906) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082829) (lf 675621312126959636) (lf 114912724082829) (lf 114912724082829)) (lf 8121147447)) (node (node (lf 5570207763) (lf 981870486714122268) (lf 5570207763) (lf 5570207763)) (node (lf 11879702699) (lf 1026940568519524424) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530389) (lf 130852219371546) (lf 119311307530389) (lf 119311307530389)) (lf 3326229)) (node (node (lf 48930482233365) (lf 126455380754476) (lf 48930482233365) (lf 48930482233365)) (node (lf 1107986125593821334) (lf 9371981933915436531796) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139652943790238) (lf 7969876238833885413418) (lf 139652943790238) (lf 139652943790238)) (lf 3285391))) (node (node (node (lf 1597587) (lf 14630871130) (lf 1597587) (lf 1597587)) (node (lf 88521357631641) (lf 8043735279319965663286) (lf 88521357631641) (lf 88521357631641)) (node (lf 6912811079) (lf 999873890375680008) (lf 6912811079) (lf 6912811079)) (lf 110621361578709332299202606)) (node (node (lf 7526974222789667537028) (lf 1080947480969412632) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450121) (lf 1053947873035092032) (lf 1450121) (lf 1450121)) (node (lf 7449731147) (lf 96766955749396) (lf 7449731147) (lf 7449731147)) (lf 991350)) (node (node (lf 29139004497941) (lf 125354795368476) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849709) (lf 1144039658134208584) (lf 132503030849709) (lf 132503030849709)) (node (lf 531476438982475846) (lf 118757993938976) (lf 531476438982475846) (lf 531476438982475846)) (lf 3326241)) (node (node (lf 972865490711134344) (lf 8412535051706494795828) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35738356244527) (lf 9150639022727563657306) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007363) (lf 111063828348996) (lf 15504007363) (lf 15504007363)) (lf 864776899690758172))) (node (node (node (lf 11074084997) (lf 16643981323) (lf 11074084997) (lf 11074084997)) (node (lf 2886000675) (lf 9371972910223507357750) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 6493929530858903093260) (lf 48933166948361) (lf 48933166948361)) (lf 9372026984762366017710)) (node (node (lf 1302663) (lf 128653061865496) (lf 1302663) (lf 1302663)) (node (lf 8633913991695816810634) (lf 126456722931776) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62127843434569) (lf 7969930269934786052116) (lf 62127843434569) (lf 62127843434569)) (lf 140204243271902)) (node (node (lf 117110136316053) (lf 7084369473998944649260) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187603) (lf 9150539935839179931724) (lf 3557187603) (lf 3557187603)) (node (lf 136354006204568) (lf 122056797306916) (lf 136354006204568) (lf 136354006204568)) (lf 3309873)) (node (node (lf 8043618171440365453450) (lf 112162266251316) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362584096) (lf 139654083887216) (lf 4362584096) (lf 4362584096)) (node (lf 61029808136231) (lf 122060286967896) (lf 61029808136231) (lf 61029808136231)) (lf 918833289358835764))) (node (node (node (lf 1630343) (lf 9150287705672744402968) (lf 1630343) (lf 1630343)) (node (lf 55528894275589) (lf 1026922976333332538) (lf 55528894275589) (lf 55528894275589)) (node (lf 129207314768067) (lf 7453250294686092181516) (lf 129207314768067) (lf 129207314768067)) (lf 974899)) (node (node (lf 5436088337) (lf 6863008536317934354460) (lf 5436088337) (lf 5436088337)) (node (lf 792728653582860428) (lf 13690830920) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 745555) (lf 130851950936086) (lf 745555) (lf 745555)) (lf 3195149)) (node (node (lf 84022336846697872777953286) (lf 981879282807144492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 9150666036628746534988) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794261) (lf 122056931524646) (lf 1794261) (lf 1794261)) (lf 3342663)) (node (node (lf 10537361549) (lf 9150620987438333214772) (lf 10537361549) (lf 10537361549)) (node (lf 13624729795) (lf 9372063008604333998182) (lf 13624729795) (lf 13624729795)) (node (lf 16712081637) (lf 1071978764487606334) (lf 16712081637) (lf 16712081637)) (lf 918839886428602432)))) (node (node (node (node (lf 1106053) (lf 1026932874287022156) (lf 1106053) (lf 1106053)) (node (lf 10671579287) (lf 954863182198407222) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 9127313416) (lf 125908377182403) (lf 125908377182403)) (lf 1957999)) (node (node (lf 42334217805837) (lf 102264782405656) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282355879) (lf 8855464078357723643962) (lf 12282355879) (lf 12282355879)) (node (lf 14027432133) (lf 693635710636474388) (lf 14027432133) (lf 14027432133)) (lf 974951)) (node (node (lf 12013707411) (lf 1053928081825792028) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 1117012562409111624) (lf 16040452263) (lf 16040452263)) (node (lf 14564368581) (lf 90170691190816) (lf 14564368581) (lf 14564368581)) (lf 3277079)) (node (node (lf 84122774184073) (lf 139649520484396) (lf 84122774184073) (lf 84122774184073)) (node (lf 32439015923739) (lf 9150666041026793046100) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859683) (lf 114361021104176) (lf 1859683) (lf 1859683)) (lf 3219847))) (node (node (node (lf 872488965) (lf 15301640199) (lf 872488965) (lf 872488965)) (node (lf 106113677893785) (lf 9371900852629469298742) (lf 106113677893785) (lf 106113677893785)) (node (lf 1035941177349128326) (lf 7969876220142187741192) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507192090799)) (node (node (lf 139275) (lf 8043699234030272217112) (lf 139275) (lf 139275)) (node (lf 90067113590792198824411146) (lf 7822338327135587500096) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 107762072190996) (lf 14027448523) (lf 14027448523)) (lf 16712122584)) (node (node (lf 29139004465157) (lf 136349911810076) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879686289) (lf 1144040757645852744) (lf 11879686289) (lf 11879686289)) (node (lf 5973385289) (lf 999887084515213344) (lf 5973385289) (lf 5973385289)) (lf 3227943)) (node (node (lf 50031738707987) (lf 837768491569725492) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356211743) (lf 128658162139236) (lf 35738356211743) (lf 35738356211743)) (node (lf 8634112179769926238370) (lf 130855037943876) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 10470121500))) (node (node (node (lf 13221601413) (lf 1035953267681312868) (lf 13221601413) (lf 13221601413)) (node (lf 11476983971) (lf 9150666024534118629430) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 693631312589963276) (lf 50032947060803) (lf 50032947060803)) (lf 1974385)) (node (node (lf 1695903) (lf 9150611964845915668504) (lf 1695903) (lf 1695903)) (node (lf 26941055131685) (lf 139650862661696) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226540220432) (lf 90170020102166) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3227907)) (node (node (lf 6641530511650192507012) (lf 9371765739143089799212) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170915) (lf 126457528238156) (lf 12148170915) (lf 12148170915)) (node (lf 52232909840411) (lf 999889283538468900) (lf 52232909840411) (lf 52232909840411)) (lf 3309887)) (node (node (lf 18143888236557) (lf 8486457135990288580660) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581216) (lf 9150621013826612281444) (lf 1581216) (lf 1581216)) (node (lf 16040911075) (lf 936856480001851454) (lf 16040911075) (lf 16040911075)) (lf 864791193341919286))) (node (node (node (lf 9740205138888510980100) (lf 8486276976612030644248) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148056227) (lf 1144016568389795898) (lf 12148056227) (lf 12148056227)) (node (lf 8634058124478159274122) (lf 107761535320076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 64877763379250)) (node (node (lf 11879456909) (lf 100066027552796) (lf 11879456909) (lf 11879456909)) (node (lf 96768634421388) (lf 1080976068271767624) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698569923) (lf 8191246163922941165590) (lf 14698569923) (lf 14698569923)) (lf 3326221)) (node (node (lf 711652314142883974) (lf 1144008871808401452) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 99517749035156) (lf 9150566961834990714964) (lf 99517749035156) (lf 99517749035156)) (node (lf 1745053) (lf 7969786166841337839658) (lf 1745053) (lf 1745053)) (lf 3293515)) (node (node (lf 10537312397) (lf 7527109351664846848054) (lf 10537312397) (lf 10537312397)) (node (lf 15235375299) (lf 76974940848136) (lf 15235375299) (lf 15235375299)) (node (lf 136355549855972) (lf 7969930297422576746566) (lf 136355549855972) (lf 136355549855972)) (lf 1053947875249963072))))) (node (node (node (node (node (lf 90117) (lf 116557292929096) (lf 90117) (lf 90117)) (node (lf 4228128799) (lf 9150422830154240180278) (lf 4228128799) (lf 4228128799)) (node (lf 55530505150531) (lf 7969660047360073564168) (lf 55530505150531) (lf 55530505150531)) (node (lf 60480320978986) (lf 8191291228506517274698) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 10268844169) (lf 8486313005409049673752) (lf 10268844169) (lf 10268844169)) (node (lf 15369347237) (lf 8412670162993851039802) (lf 15369347237) (lf 15369347237)) (node (lf 44535388872717) (lf 122055186694156) (lf 44535388872717) (lf 44535388872717)) (lf 1859763)) (node (node (lf 11879587985) (lf 102265050841116) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 1026937269984591944) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 91269800181786) (lf 48933972254741) (lf 48933972254741)) (lf 3293455)) (node (node (lf 18143619768341) (lf 8412670155297269645356) (lf 18143619768341) (lf 18143619768341)) (node (lf 531458844581576742) (lf 136353669906516) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 8523604059) (lf 122057199960106) (lf 8523604059) (lf 8523604059)) (lf 3260753))) (node (node (node (lf 1204359) (lf 14227767307) (lf 1204359) (lf 1204359)) (node (lf 35736342749213) (lf 1080963973643829302) (lf 35736342749213) (lf 35736342749213)) (node (lf 1026932878448541828) (lf 118756383326216) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 69826572574823)) (node (node (lf 95117487743109) (lf 918817891968155672) (lf 95117487743109) (lf 95117487743109)) (node (lf 11208532105) (lf 9150639005135377612858) (lf 11208532105) (lf 11208532105)) (node (lf 1695823) (lf 7305631310497920057364) (lf 1695823) (lf 1695823)) (lf 16712130743)) (node (node (lf 12013756563) (lf 9150503880653881835548) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446957) (lf 16107044936) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376071239) (lf 7969759139746015428640) (lf 6376071239) (lf 6376071239)) (lf 3277083)) (node (node (lf 88520954912905) (lf 9150666019036560490540) (lf 88520954912905) (lf 88520954912905)) (node (lf 102816351084699) (lf 128657491050586) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181459523) (lf 13288128574) (lf 7181459523) (lf 7181459523)) (lf 10200743947))) (node (node (node (lf 2483134469) (lf 15436144742) (lf 2483134469) (lf 2483134469)) (node (lf 864779649745649816) (lf 128655075131446) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 48933166964805) (lf 8191291192222633558024) (lf 48933166964805) (lf 48933166964805)) (lf 140203773485287)) (node (node (lf 1187975) (lf 8855392002071987912728) (lf 1187975) (lf 1187975)) (node (lf 102815948431523) (lf 8412670166292385923136) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 130851816718356) (lf 14966972619) (lf 14966972619)) (lf 69826907979838)) (node (node (lf 83418980840614172431630340) (lf 9371981903129110954012) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16174817457) (lf 1144046255204073544) (lf 16174817457) (lf 16174817457)) (node (lf 8120901657) (lf 7969759141945038684196) (lf 8120901657) (lf 8120901657)) (lf 3195179)) (node (node (lf 102814874558611) (lf 918833285130944564) (lf 102814874558611) (lf 102814874558611)) (node (lf 96111964126363120197550110) (lf 131956831289446) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 55531914428452) (lf 130855172161606) (lf 55531914428452) (lf 55531914428452)) (lf 864785695783780396))) (node (node (node (lf 73735) (lf 1117021359777448042) (lf 73735) (lf 73735)) (node (lf 8338730055520019054755) (lf 8412580091001303466042) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 7305631306099873546252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175194321)) (node (node (lf 2214731789) (lf 774704902646890524) (lf 2214731789) (lf 2214731789)) (node (lf 26391299309580) (lf 9150620994035402981440) (lf 26391299309580) (lf 26391299309580)) (node (lf 114912791199888) (lf 10066837526) (lf 114912791199888) (lf 114912791199888)) (lf 3178761)) (node (node (lf 7822230220957885309060) (lf 864785691287486508) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550824099) (lf 8486529206778466173004) (lf 12550824099) (lf 12550824099)) (node (lf 14967070875) (lf 96768163708966) (lf 14967070875) (lf 14967070875)) (lf 3260741)) (node (node (lf 15944663597068) (lf 125356405981236) (lf 15944663597068) (lf 15944663597068)) (node (lf 5033730115) (lf 9150666049822886068324) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 999907975236206654) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 12214951990)))) (node (node (node (node (lf 155655) (lf 589835) (lf 155655) (lf 155655)) (node (lf 6375596059) (lf 105565330604086) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 84671522357256) (lf 55531042054213) (lf 55531042054213)) (lf 131407411962027)) (node (node (lf 352267) (lf 7084369463003828371480) (lf 352267) (lf 352267)) (node (lf 125905692565637) (lf 119859250413626) (lf 125905692565637) (lf 125905692565637)) (node (lf 43985633050636) (lf 999876089398935564) (lf 43985633050636) (lf 43985633050636)) (lf 8523817079)) (node (node (lf 1204243) (lf 105563585773596) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 1117009263874179144) (lf 4228243495) (lf 4228243495)) (node (lf 46734747664404) (lf 114359544709146) (lf 46734747664404) (lf 46734747664404)) (lf 3227925)) (node (node (lf 48930482233367) (lf 119858310889516) (lf 48930482233367) (lf 48930482233367)) (node (lf 100617260679318) (lf 8634112170965712289876) (lf 100617260679318) (lf 100617260679318)) (node (lf 140202699612319) (lf 972870983906476074) (lf 140202699612319) (lf 140202699612319)) (lf 3277151))) (node (node (node (lf 1335435) (lf 1117009265149542484) (lf 1335435) (lf 1335435)) (node (lf 10625473221738958618640) (lf 112162400469046) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1630279) (lf 891787497708175368) (lf 1630279) (lf 1630279)) (lf 69826438324303)) (node (node (lf 112711552835717) (lf 1026904284635660312) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879620745) (lf 954868679756546112) (lf 11879620745) (lf 11879620745)) (node (lf 7449747535) (lf 7231871355800711905300) (lf 7449747535) (lf 7449747535)) (lf 1144050661371723958)) (node (node (lf 29138736029715) (lf 9150539909450900865052) (lf 29138736029715) (lf 29138736029715)) (node (lf 91882494649641645491191824) (lf 1053967664244621384) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5570617367) (lf 107762877497376) (lf 5570617367) (lf 5570617367)) (lf 3211553)) (node (node (lf 720660063086346376) (lf 7822239241346715402292) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 102816283967642) (lf 8855464095949909688410) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789635) (lf 14898937918) (lf 15369789635) (lf 15369789635)) (lf 1116976279800709144))) (node (node (node (lf 4630814725) (lf 16107044871) (lf 4630814725) (lf 4630814725)) (node (lf 1335331) (lf 8486529194683838267446) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 7305577262904345001996) (lf 48933166964745) (lf 48933166964745)) (lf 140203773485231)) (node (node (lf 1302667) (lf 9150566928849641881624) (lf 1302667) (lf 1302667)) (node (lf 129205167022243) (lf 119859653066816) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040845519) (lf 7453367392674450538516) (lf 16040845519) (lf 16040845519)) (lf 17114775790)) (node (node (lf 99516339658901) (lf 810742495758942252) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 8486457149184428113996) (lf 3691421747) (lf 3691421747)) (node (lf 16644776148) (lf 108862657576996) (lf 16644776148) (lf 16644776148)) (lf 3211569)) (node (node (lf 6862900449933387776138) (lf 1035926877187407924) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581121) (lf 136355146301546) (lf 1581121) (lf 1581121)) (node (lf 125909249589412) (lf 118761215164496) (lf 125909249589412) (lf 125909249589412)) (lf 1116987274916986924))) (node (node (node (lf 1122439) (lf 702645109585575960) (lf 1122439) (lf 1122439)) (node (lf 29140078338053) (lf 954865381221662778) (lf 29140078338053) (lf 29140078338053)) (node (lf 129207314784459) (lf 91268860657676) (lf 129207314784459) (lf 129207314784459)) (lf 132507124760752)) (node (node (lf 3288473609) (lf 8486313007608072929308) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292621) (lf 9372062987713613070400) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 114359276273686) (lf 1728595) (lf 1728595)) (lf 3293449)) (node (node (lf 30238650343447) (lf 9150449846254446313516) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557179412) (lf 9150621000632472748108) (lf 3557179412) (lf 3557179412)) (node (lf 122610245001371) (lf 111061815083046) (lf 122610245001371) (lf 122610245001371)) (lf 3211591)) (node (node (lf 10805813403) (lf 136351522422836) (lf 10805813403) (lf 10805813403)) (node (lf 13624713411) (lf 9371999958209550696550) (lf 13624713411) (lf 13624713411)) (node (lf 16712081639) (lf 1071971067906097214) (lf 16712081639) (lf 16712081639)) (lf 1053944576715079738)))) (node (node (node (node (lf 548883) (lf 136348770959432) (lf 548883) (lf 548883)) (node (lf 10805829787) (lf 9150449851752004452406) (lf 10805829787) (lf 10805829787)) (node (lf 97926681079912863791333380) (lf 91268592222216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 130857655943338)) (node (node (lf 1400971) (lf 9371765728147973521432) (lf 1400971) (lf 1400971)) (node (lf 10847144907794593103878) (lf 131953878499386) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980293) (lf 7231799298206673846292) (lf 13758980293) (lf 13758980293)) (lf 8523800679)) (node (node (lf 1812127763) (lf 10469572636) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 1035947767908483144) (lf 16040468655) (lf 16040468655)) (node (lf 14295916741) (lf 999883785980330010) (lf 14295916741) (lf 14295916741)) (lf 3162391)) (node (node (lf 48929945329673) (lf 128654404042796) (lf 48929945329673) (lf 48929945329673)) (node (lf 135252212498582) (lf 8855491114249139077204) (lf 135252212498582) (lf 135252212498582)) (node (lf 1144036915530023070) (lf 11811668016) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3309935))) (node (node (node (lf 1597603) (lf 1117012562409111563) (lf 1597603) (lf 1597603)) (node (lf 106113677910173) (lf 116560447045686) (lf 106113677910173) (lf 106113677910173)) (node (lf 6912860231) (lf 1071931485487349768) (lf 6912860231) (lf 6912860231)) (lf 132507192090855)) (node (node (lf 7527046280383705464964) (lf 1116976278525247512) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96768164659336) (lf 1080969471201968192) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989319) (lf 7231916391796985692180) (lf 6375989319) (lf 6375989319)) (lf 8121139288)) (node (node (lf 46731190542357) (lf 126454307012636) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460911) (lf 1053968763756265544) (lf 12953460911) (lf 12953460911)) (node (lf 531476438982475798) (lf 122056528871456) (lf 531476438982475798) (lf 531476438982475798)) (lf 3195173)) (node (node (lf 972865490711117960) (lf 8486322028001467220020) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 35738356244511) (lf 9150666044325327929434) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007331) (lf 114362363281476) (lf 15504007331) (lf 15504007331)) (lf 85770967253020))) (node (node (node (lf 13221568645) (lf 16644137080) (lf 13221568645) (lf 13221568645)) (node (lf 11476967587) (lf 8855473083357955145782) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 82472767504396) (lf 48933703852041) (lf 48933703852041)) (lf 8855513644349823500462)) (node (node (lf 1433735) (lf 131951596797976) (lf 1433735) (lf 1433735)) (node (lf 8633913990596238000266) (lf 128655746220096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843418185) (lf 87970996813846) (lf 62127843418185) (lf 62127843418185)) (lf 3162371)) (node (node (lf 99516339626117) (lf 100067101294636) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959873587) (lf 119860458373196) (lf 3959873587) (lf 3959873587)) (node (lf 16644776088) (lf 130852890460196) (lf 16644776088) (lf 16644776088)) (lf 3211583)) (node (node (lf 8043618172539877081226) (lf 9150503893848021368884) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362469408) (lf 139654620758136) (lf 4362469408) (lf 4362469408)) (node (lf 531485236082262086) (lf 130856380121176) (lf 531485236082262086) (lf 531485236082262086)) (lf 981883684142137396))) (node (node (node (lf 1122313) (lf 774702703623634968) (lf 1122313) (lf 1122313)) (node (lf 10773132750418740527108) (lf 1053944574500208698) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8043708269824413548682) (lf 7969759128750899150860) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 811091)) (node (node (lf 5436219409) (lf 7084369465202851627036) (lf 5436219409) (lf 5436219409)) (node (lf 96768634470564) (lf 1026932871938015304) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698586323) (lf 891795194289569814) (lf 14698586323) (lf 14698586323)) (lf 3244301)) (node (node (lf 100615582834835) (lf 11543314476) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148162724) (lf 9372062994310682837068) (lf 12148162724) (lf 12148162724)) (node (lf 1794253) (lf 130853024677926) (lf 1794253) (lf 1794253)) (lf 3162443)) (node (node (lf 88521223348365) (lf 9150666023434607001652) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 9150666053121420951658) (lf 14161600707) (lf 14161600707)) (node (lf 1974501) (lf 7674737355146901635140) (lf 1974501) (lf 1974501)) (lf 981890281211904064)))) (node (node (node (node (lf 1138821) (lf 1117004865827602439) (lf 1138821) (lf 1138821)) (node (lf 14966579355) (lf 12214403126) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 107761266884616) (lf 125907840311429) (lf 125907840311429)) (lf 62129856929895)) (node (node (lf 80999653353768227677749252) (lf 9150422813661565763608) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503646887) (lf 9150611983537613340730) (lf 15503646887) (lf 15503646887)) (node (lf 114912724033677) (lf 7231817312605183361044) (lf 114912724033677) (lf 114912724033677)) (lf 7986798647)) (node (node (lf 14161191059) (lf 1080949679992668188) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 1144034160575987784) (lf 1450033) (lf 1450033)) (node (lf 14564368533) (lf 7969732118148251156512) (lf 14564368533) (lf 14564368533)) (lf 3293463)) (node (node (lf 119307280507029) (lf 8855464070661142249516) (lf 119307280507029) (lf 119307280507029)) (node (lf 34088820293674) (lf 9372026969911710318676) (lf 34088820293674) (lf 34088820293674)) (node (lf 6913040483) (lf 118759067680816) (lf 6913040483) (lf 6913040483)) (lf 1105931))) (node (node (node (lf 1409359877) (lf 15301927012) (lf 1409359877) (lf 1409359877)) (node (lf 106113677893777) (lf 119858981978166) (lf 106113677893777) (lf 106113677893777)) (node (lf 126457193447558) (lf 7674737322161552801800) (lf 126457193447558) (lf 126457193447558)) (lf 140203907735783)) (node (node (lf 253969) (lf 112160387203096) (lf 253969) (lf 253969)) (node (lf 90068884478223274941366282) (lf 8412634137495366893632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448519) (lf 108861583835156) (lf 14027448519) (lf 14027448519)) (lf 2089087)) (node (node (lf 46732801187861) (lf 139648446742556) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686381) (lf 1080992560946430024) (lf 16174686381) (lf 16174686381)) (node (lf 8120901717) (lf 8191246169420499304480) (lf 8120901717) (lf 8120901717)) (lf 3260711)) (node (node (lf 85231410240267290920763402) (lf 102266661453876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 131956697071716) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 111063962566726) (lf 1876069) (lf 1876069)) (lf 1116978477548142603))) (node (node (node (lf 11074183301) (lf 1080989262411497483) (lf 11074183301) (lf 11074183301)) (node (lf 12013854883) (lf 9372062982216054931510) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 7305604284502109274124) (lf 58829979623499) (lf 58829979623499)) (lf 62129856716849)) (node (node (lf 1695919) (lf 9150620972045170425880) (lf 1695919) (lf 1695919)) (node (lf 26941055131661) (lf 8486529200181396406336) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716465226540187664) (lf 91269531746326) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3260675)) (node (node (lf 7822122132367603810436) (lf 7084387488397454164012) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170899) (lf 128656551526476) (lf 12148170899) (lf 12148170899)) (node (lf 51683154083914) (lf 1071946878650138660) (lf 51683154083914) (lf 51683154083914)) (lf 3350935)) (node (node (lf 15944730714125) (lf 8855392017465150701620) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953452704) (lf 9371981942711529554020) (lf 12953452704) (lf 12953452704)) (node (lf 15504007367) (lf 972885277557686334) (lf 15504007367) (lf 15504007367)) (lf 100064618414134))) (node (node (node (lf 9740205143286557491204) (lf 8855211858086892765208) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15369281699) (lf 7822338323837052616762) (lf 15369281699) (lf 15369281699)) (node (lf 1679437) (lf 108861046964236) (lf 1679437) (lf 1679437)) (lf 2023651)) (node (node (lf 14026940557) (lf 9150404801462079504412) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 1117004865827602504) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 7969930271034297679894) (lf 14698569875) (lf 14698569875)) (lf 3162383)) (node (node (lf 819738705199775878) (lf 7822338316140471222316) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12148048020) (lf 125358553464916) (lf 12148048020) (lf 12148048020)) (node (lf 1679517) (lf 107763548586026) (lf 1679517) (lf 1679517)) (lf 3342667)) (node (node (lf 720662262378037388) (lf 7822257256844736544822) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8338874188302428700867) (lf 81372987424776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1925227) (lf 8191291226307494019142) (lf 1925227) (lf 1925227)) (lf 1116998270033264704))))) (node (node (node (node (node (lf 155653) (lf 116557561364552) (lf 155653) (lf 155653)) (node (lf 6375612447) (lf 864791188845625398) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021443) (lf 82472499068936) (lf 55531042021443) (lf 55531042021443)) (node (lf 60480320782378) (lf 8191327260602071187536) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 684626317392527492) (lf 8855247886883911794712) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12148056197) (lf 8855392020763685584954) (lf 12148056197) (lf 12148056197)) (node (lf 43985633099844) (lf 130851279847436) (lf 43985633099844) (lf 43985633099844)) (lf 1728691)) (node (node (lf 14027071633) (lf 9150422815860589019164) (lf 14027071633) (lf 14027071633)) (node (lf 3154468903) (lf 1035944469373550664) (lf 3154468903) (lf 3154468903)) (node (lf 48384216547396) (lf 10335272986) (lf 48384216547396) (lf 48384216547396)) (lf 3326223)) (node (node (lf 13745439023113) (lf 8855392013067104190508) (lf 13745439023113) (lf 13745439023113)) (node (lf 531458844581576726) (lf 139652204838996) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 69825364451359) (lf 130853293113386) (lf 69825364451359) (lf 69825364451359)) (lf 3342673))) (node (node (node (lf 1335431) (lf 14228217940) (lf 1335431) (lf 1335431)) (node (lf 35736342732825) (lf 1116992771199664182) (lf 35736342732825) (lf 35736342732825)) (node (lf 1026937276495052932) (lf 122054918258696) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 62129856897071)) (node (node (lf 95118293082253) (lf 954846689523990552) (lf 95118293082253) (lf 95118293082253)) (node (lf 1368229) (lf 9150666026733141884986) (lf 1368229) (lf 1368229)) (node (lf 5436465227) (lf 7969714097152671875092) (lf 5436465227) (lf 5436465227)) (lf 17114783975)) (node (node (lf 14161240211) (lf 116558702215196) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446929) (lf 16643981384) (lf 62126769446929) (lf 62126769446929)) (node (lf 6376071191) (lf 96767761055776) (lf 6376071191) (lf 6376071191)) (lf 3293467)) (node (node (lf 119307817394325) (lf 9372062976718496792620) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550815914) (lf 131956025983066) (lf 12550815914) (lf 12550815914)) (node (lf 7181459491) (lf 13556596798) (lf 7181459491) (lf 7181459491)) (lf 10201686040))) (node (node (node (lf 4630618117) (lf 15435874315) (lf 4630618117) (lf 4630618117)) (node (lf 864779649745649808) (lf 131953610063926) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 40136939708425) (lf 8191327221019652587528) (lf 40136939708425) (lf 40136939708425)) (lf 131407411994831)) (node (node (lf 1302673) (lf 9150539907251877609496) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 8634031095177303195712) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 972858889278570516) (lf 16040714443) (lf 16040714443)) (lf 69826371108926)) (node (node (lf 99516071190675) (lf 9150638988642703196188) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686353) (lf 1144050653250650184) (lf 16174686353) (lf 16174686353)) (node (lf 66526426865737) (lf 7969786163542802956324) (lf 66526426865737) (lf 66526426865737)) (lf 3244331)) (node (node (lf 120409073885339) (lf 981883680853655604) (lf 120409073885339) (lf 120409073885339)) (node (lf 96114251527134608856825886) (lf 136354877866086) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6778552356) (lf 114362765934666) (lf 6778552356) (lf 6778552356)) (lf 94562832187399))) (node (node (node (lf 188423) (lf 1117024658312331376) (lf 188423) (lf 188423)) (node (lf 1351717) (lf 8486367067296275890234) (lf 1351717) (lf 1351717)) (node (lf 129206509478091) (lf 7969714092754625363980) (lf 129206509478091) (lf 129206509478091)) (lf 16175194289)) (node (node (lf 3288473613) (lf 8486276978811053899804) (lf 3288473613) (lf 3288473613)) (node (lf 24741830492172) (lf 9371981922920320254016) (lf 24741830492172) (lf 24741830492172)) (node (lf 1080978823360118928) (lf 107762206408726) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3211529)) (node (node (lf 1237015) (lf 7527136367765052981292) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 9150611993433217990732) (lf 12550824083) (lf 12550824083)) (node (lf 14698504347) (lf 11140579366) (lf 14698504347) (lf 14698504347)) (lf 3293509)) (node (node (lf 17594132365324) (lf 126455917625396) (lf 17594132365324) (lf 17594132365324)) (node (lf 5570601027) (lf 9372026978707803340900) (lf 5570601027) (lf 5570601027)) (node (lf 16175128805) (lf 1071965570347876414) (lf 16175128805) (lf 16175128805)) (lf 1144014370239397942)))) (node (node (node (node (lf 548871) (lf 1138760) (lf 548871) (lf 548871)) (node (lf 4228112407) (lf 8412580088802280210486) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 87970057289736) (lf 55531042086981) (lf 55531042086981)) (lf 131407411765419)) (node (node (lf 614411) (lf 819738699897421848) (lf 614411) (lf 614411)) (node (lf 8412526040113556504708) (lf 125356808634426) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082885) (lf 1071933684510605324) (lf 114912724082885) (lf 114912724082885)) (lf 8121147495)) (node (node (lf 1543675923) (lf 9150449837458353291292) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 1144030862041055304) (lf 7449468967) (lf 7449468967)) (node (lf 48384216432660) (lf 118757591285786) (lf 48384216432660) (lf 48384216432660)) (lf 3277077)) (node (node (lf 48929945346057) (lf 9150566939844758159404) (lf 48929945346057) (lf 48929945346057)) (node (lf 135252212596902) (lf 8855473099850629562452) (lf 135252212596902) (lf 135252212596902)) (node (lf 139652943790286) (lf 999892582073352234) (lf 139652943790286) (lf 139652943790286)) (lf 3318163))) (node (node (node (lf 1597579) (lf 14630838362) (lf 1597579) (lf 1597579)) (node (lf 10625612834976808796176) (lf 8412634131997808754742) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4899528771) (lf 936823494652968968) (lf 4899528771) (lf 4899528771)) (lf 69826438324271)) (node (node (lf 112711552966797) (lf 1035911484024619032) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450149) (lf 12885491776) (lf 1450149) (lf 1450149)) (node (lf 5302214727) (lf 93468420816916) (lf 5302214727) (lf 5302214727)) (lf 2039929)) (node (node (lf 29139004465171) (lf 119857237147676) (lf 29139004465171) (lf 29139004465171)) (node (lf 11216124835161333678096) (lf 1080989262411497544) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6375923735) (lf 108862389141536) (lf 6375923735) (lf 6375923735)) (lf 3244321)) (node (node (lf 972865490711134356) (lf 8043600170231632674868) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 102816283967642) (lf 9150612001129799385178) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789603) (lf 15972810814) (lf 15369789603) (lf 15369789603)) (lf 1143997877564981272))) (node (node (node (lf 9463472261) (lf 16643981319) (lf 9463472261) (lf 9463472261)) (node (lf 2617548835) (lf 8855464076158700388406) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 6051207673089068548108) (lf 48933703852101) (lf 48933703852101)) (lf 140203773452495)) (node (node (lf 1433739) (lf 125354526933016) (lf 1433739) (lf 1433739)) (node (lf 6862972516324592599178) (lf 9150566950839874437184) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125297862) (lf 7969876226739257507860) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114775774)) (node (node (lf 117108525703317) (lf 9150395803058917769260) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959857203) (lf 8634031101774372962380) (lf 3959857203) (lf 3959857203)) (node (lf 14564360344) (lf 114360215797796) (lf 14564360344) (lf 14564360344)) (lf 3244337)) (node (node (lf 8043492070650799079562) (lf 1116991671688036404) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356162593) (lf 139653681234026) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 122059750096976) (lf 1892455) (lf 1892455)) (lf 864790088797028363))) (node (node (node (lf 1237127) (lf 8486204919017992585240) (lf 1237127) (lf 1237127)) (node (lf 55528894341157) (lf 981886979388538938) (lf 55528894341157) (lf 55528894341157)) (node (lf 129206509461699) (lf 93467883945996) (lf 129206509461699) (lf 129206509461699)) (lf 974947)) (node (node (lf 5435957257) (lf 8855247889082935050268) (lf 5435957257) (lf 5435957257)) (node (lf 95119232770189) (lf 954875276826345544) (lf 95119232770189) (lf 95119232770189)) (node (lf 696403) (lf 118757322850326) (lf 696403) (lf 696403)) (lf 3326217)) (node (node (lf 3691192343) (lf 9371810775139363586092) (lf 3691192343) (lf 3691192343)) (node (lf 29140413874196) (lf 9371981929517390020684) (lf 29140413874196) (lf 29140413874196)) (node (lf 120410684874907) (lf 114360350015526) (lf 120410684874907) (lf 120410684874907)) (lf 3227975)) (node (node (lf 86322065875085) (lf 139650057355316) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 9150666050922397696102) (lf 14161584323) (lf 14161584323)) (node (lf 1974503) (lf 999917870841004094) (lf 1974503) (lf 1974503)) (lf 1116994971498381370)))) (node (node (node (node (lf 548899) (lf 13690830859) (lf 548899) (lf 548899)) (node (lf 10805829783) (lf 9371810780636921724982) (lf 10805829783) (lf 10805829783)) (node (lf 97926681115943859833552900) (lf 93467615510536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 129207784521898)) (node (node (lf 1663115) (lf 7084387477402337886232) (lf 1663115) (lf 1663115)) (node (lf 10847144912193109417990) (lf 136351925076026) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112713566560397) (lf 7969669061156398088212) (lf 112713566560397) (lf 112713566560397)) (lf 1040503)) (node (node (lf 10134659219) (lf 1026906483658915868) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 1053962166686400584) (lf 11745452199) (lf 11745452199)) (node (lf 14295916693) (lf 6125057710773940551712) (lf 14295916693) (lf 14295916693)) (lf 3211543)) (node (node (lf 48930482233353) (lf 131952938975276) (lf 48930482233353) (lf 48930482233353)) (node (lf 1531963) (lf 9150639019429028773972) (lf 1531963) (lf 1531963)) (node (lf 139652943691934) (lf 107763951239216) (lf 139652943691934) (lf 139652943691934)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 1117012563684425818) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677910169) (lf 8855392018564662329398) (lf 106113677910169) (lf 106113677910169)) (node (lf 98531217785703672605851654) (lf 7305793433487435923464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140203907735787)) (node (node (lf 7527046286980976582794) (lf 1143997876692123672) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1400875) (lf 1116998268757803072) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 7969786154746709934100) (lf 7449731143) (lf 7449731143)) (lf 991320)) (node (node (lf 29138736029701) (lf 128653330300956) (lf 29138736029701) (lf 29138736029701)) (node (lf 16174686383) (lf 1080990361923141704) (lf 16174686383) (lf 16174686383)) (node (lf 531473140044840982) (lf 130852622024736) (lf 531473140044840982) (lf 531473140044840982)) (lf 3162407)) (node (node (lf 1269787) (lf 8855256909476329340980) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 9372063002007264231514) (lf 69823350956091) (lf 69823350956091)) (node (lf 15772442819) (lf 118760409858116) (lf 15772442819) (lf 15772442819)) (lf 981870490002604060))) (node (node (node (lf 10000375941) (lf 17046683659) (lf 10000375941) (lf 10000375941)) (node (lf 12013838499) (lf 9371981917422762115126) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 6272586616372495335436) (lf 1663051) (lf 1663051)) (lf 9372026984762365821102)) (node (node (lf 1695879) (lf 136349643374616) (lf 1695879) (lf 1695879)) (node (lf 8633913991695749628042) (lf 131954281152576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396576851988690042896) (lf 6272631657866327261206) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3187075)) (node (node (lf 117110136348821) (lf 8855256905078282829868) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 9150566957436944203852) (lf 12282405043) (lf 12282405043)) (node (lf 136354006204568) (lf 882795691482005540) (lf 136354006204568) (lf 136354006204568)) (lf 3244351)) (node (node (lf 1286173) (lf 9371864822732938641460) (lf 1286173) (lf 1286173)) (node (lf 12953452704) (lf 8634112179761805312100) (lf 12953452704) (lf 12953452704)) (node (lf 531485236082262054) (lf 130856782774366) (lf 531485236082262054) (lf 531485236082262054)) (lf 1080962874132037643))) (node (node (node (lf 9739988966106397196292) (lf 7527046284777389129752) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10773348923200854310916) (lf 1080966172667084858) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634004080183119200394) (lf 96766418878476) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 811059)) (node (node (lf 9731940489) (lf 819740898920677404) (lf 9731940489) (lf 9731940489)) (node (lf 96768634470540) (lf 1035940071326974024) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916739) (lf 972859988790198294) (lf 14295916739) (lf 14295916739)) (lf 3260685)) (node (node (lf 100615985504407) (lf 1026915279751938092) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148162708) (lf 119860995244116) (lf 12148162708) (lf 12148162708)) (node (lf 1794205) (lf 8191291208715307974694) (lf 1794205) (lf 1794205)) (lf 3195211)) (node (node (lf 10805813397) (lf 9372062981116543303732) (lf 10805813397) (lf 10805813397)) (node (lf 15235342531) (lf 9372063010803357253738) (lf 15235342531) (lf 15235342531)) (node (lf 2040037) (lf 7969885260326791331908) (lf 2040037) (lf 2040037)) (lf 12885426187)))) (node (node (node (node (lf 1204357) (lf 1117004867103031372) (lf 1204357) (lf 1204357)) (node (lf 14966579351) (lf 1026920777310076982) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 108860778528776) (lf 125908377182341) (lf 125908377182341)) (lf 69826572574827)) (node (node (lf 81000833945388945089052676) (lf 9371783742546483036184) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005875298467) (lf 9371972912422530613306) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027432077) (lf 7305604288900155785236) (lf 14027432077) (lf 14027432077)) (lf 974903)) (node (node (lf 10403111059) (lf 1116978477548503068) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622125) (lf 15301640264) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307415701) (lf 6272640670563140157472) (lf 119311307415701) (lf 119311307415701)) (lf 3162395)) (node (node (lf 88520954929289) (lf 9150611975841031946284) (lf 88520954929289) (lf 88520954929289)) (node (lf 34088820293658) (lf 9372062998708729348180) (lf 34088820293658) (lf 34088820293658)) (node (lf 7181475939) (lf 122057602613296) (lf 7181475939) (lf 7181475939)) (lf 702645106632753159))) (node (node (node (lf 2483101701) (lf 15301640203) (lf 2483101701) (lf 2483101701)) (node (lf 106113677861009) (lf 9150566945342316298294) (lf 106113677861009) (lf 106113677861009)) (node (lf 126457663250566) (lf 7969885227341442498568) (lf 126457663250566) (lf 126457663250566)) (lf 132507192058031)) (node (node (lf 385055) (lf 9150503878454858579992) (lf 385055) (lf 385055)) (node (lf 90068884532267569981440010) (lf 8486421113790339317824) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966989007) (lf 114359142055956) (lf 14966989007) (lf 14966989007)) (lf 69826438225983)) (node (node (lf 46732801122309) (lf 8486529180390187106332) (lf 46732801122309) (lf 46732801122309)) (node (lf 132504104607917) (lf 1117021358502264904) (lf 132504104607917) (lf 132504104607917)) (node (lf 5973385241) (lf 7969930276531855818784) (lf 5973385241) (lf 5973385241)) (lf 3309863)) (node (node (lf 85232590831888008332066826) (lf 864790089333997620) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 136354743648356) (lf 69823350956063) (lf 69823350956063)) (node (lf 55531981545509) (lf 114362497499206) (lf 55531981545509) (lf 55531981545509)) (lf 1116978478823964700))) (node (node (node (lf 13221666949) (lf 1117018061242564708) (lf 13221666949) (lf 13221666949)) (node (lf 15235080355) (lf 864793387868880954) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 6125039685380314759180) (lf 58829979639883) (lf 58829979639883)) (lf 7584202832)) (node (node (lf 7600842271574581133446) (lf 9371981900930087698456) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 24741897609229) (lf 9150611986836148224064) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595533) (lf 6494019608349008805910) (lf 132505178595533) (lf 132505178595533)) (lf 3293443)) (node (node (lf 7822230220957885309074) (lf 837764093523214380) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550856883) (lf 131955086458956) (lf 12550856883) (lf 12550856883)) (node (lf 51683154083866) (lf 7969885242734605287460) (lf 51683154083866) (lf 51683154083866)) (lf 3178821)) (node (node (lf 18143888187405) (lf 9150539922645040398388) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953452704) (lf 8855491123045232099428) (lf 12953452704) (lf 12953452704)) (node (lf 16577847527) (lf 1071964470836232254) (lf 16577847527) (lf 16577847527)) (lf 981884783653765174))) (node (node (node (lf 9740205143287027277830) (lf 9150359763266782461976) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 125905692565667) (lf 112162668904506) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 111060070252556) (lf 44535388921925) (lf 44535388921925)) (lf 2023635)) (node (node (lf 10805715081) (lf 9371765730346996776988) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 1144026463994478664) (lf 3288719403) (lf 3288719403)) (node (lf 981901281160872082) (lf 87971265249306) (lf 981901281160872082) (lf 981901281160872082)) (lf 3211535)) (node (node (lf 819742003801809030) (lf 9150503889449974857772) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1499191) (lf 126458065109076) (lf 1499191) (lf 1499191)) (node (lf 119860996178076) (lf 108863060230186) (lf 119860996178076) (lf 119860996178076)) (lf 3178833)) (node (node (lf 1302559) (lf 102266795671606) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 666607515802435592) (lf 1613893) (lf 1613893)) (node (lf 61030076801099) (lf 8781587036667273412678) (lf 61030076801099) (lf 61030076801099)) (lf 1144019867797536832))))) (node (node (node (node (node (lf 286725) (lf 589831) (lf 286725) (lf 286725)) (node (lf 2080595991) (lf 7527136373262611120182) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 675614715057192968) (lf 46734412161093) (lf 46734412161093)) (lf 58830449360938)) (node (node (lf 106507) (lf 9150395792063801491480) (lf 106507) (lf 106507)) (node (lf 15369412773) (lf 9150539925943575281722) (lf 15369412773) (lf 15369412773)) (node (lf 43985633099788) (lf 882782497342472204) (lf 43985633099788) (lf 43985633099788)) (lf 135255098540210)) (node (node (lf 14027202705) (lf 9371783744745506291740) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 1053958868151468104) (lf 4228243499) (lf 4228243499)) (node (lf 48384216547348) (lf 107762474844186) (lf 48384216547348) (lf 48384216547348)) (lf 3178773)) (node (node (lf 48929945346069) (lf 9150539918246993887276) (lf 48929945346069) (lf 48929945346069)) (node (lf 100617327796375) (lf 8855464092651374805076) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523604047) (lf 882798990016888874) (lf 8523604047) (lf 8523604047)) (lf 3162463))) (node (node (node (lf 1597575) (lf 1035944471588290644) (lf 1597575) (lf 1597575)) (node (lf 35736342732817) (lf 1144014369366540342) (lf 35736342732817) (lf 35736342732817)) (node (lf 8412670172895966150788) (lf 130851011411976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 69826572574767)) (node (node (lf 112711552868493) (lf 981868287690866712) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450151) (lf 9372062984415078187066) (lf 1450151) (lf 1450151)) (node (lf 5436465223) (lf 90169885884436) (lf 5436465223) (lf 5436465223)) (lf 17114783927)) (node (node (lf 7748434236364146507923) (lf 8486457122796149047324) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 17046683720) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973270551) (lf 7969786161343779700768) (lf 5973270551) (lf 5973270551)) (lf 3326235)) (node (node (lf 119307280490633) (lf 819754093060210740) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550815898) (lf 136354072559706) (lf 12550815898) (lf 12550815898)) (node (lf 15504023779) (lf 13959299134) (lf 15504023779) (lf 15504023779)) (lf 1026904287253135384))) (node (node (node (lf 2483200005) (lf 15704342539) (lf 2483200005) (lf 2483200005)) (node (lf 864779649745617040) (lf 136351656640566) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 48933703852103) (lf 81373255860236) (lf 48933703852103) (lf 48933703852103)) (lf 131407411994799)) (node (node (lf 1433745) (lf 119856968712216) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 9150539929242110165056) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966972615) (lf 999880487445446676) (lf 14966972615) (lf 14966972615)) (lf 140204310388959)) (node (node (lf 99516339626131) (lf 9150666010240467468316) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497320592) (lf 8043735291414593568844) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426865689) (lf 11006361636) (lf 66526426865689) (lf 66526426865689)) (lf 3309867)) (node (node (lf 120409073901723) (lf 12080185396) (lf 120409073901723) (lf 120409073901723)) (node (lf 96114251527134608588390430) (lf 139653412798566) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789637) (lf 118760812511306) (lf 15369789637) (lf 15369789637)) (lf 11543085067))) (node (node (node (lf 319495) (lf 1144050653250650119) (lf 319495) (lf 319495)) (node (lf 29140078338083) (lf 9150449853951027707962) (lf 29140078338083) (lf 29140078338083)) (node (lf 120410282221763) (lf 8191075021639542636556) (lf 120410282221763) (lf 120410282221763)) (lf 132507191877809)) (node (node (lf 5435957261) (lf 9150359765465805717532) (lf 5435957261) (lf 5435957261)) (node (lf 26391299260428) (lf 9150639008433912496192) (lf 26391299260428) (lf 26391299260428)) (node (lf 131955422773392) (lf 108861718052886) (lf 131955422773392) (lf 131955422773392)) (lf 3227913)) (node (node (lf 30238247673875) (lf 7822284272944942678060) (lf 30238247673875) (lf 30238247673875)) (node (lf 1482805) (lf 9371972922318135263308) (lf 1482805) (lf 1482805)) (node (lf 122610245066955) (lf 107763280150566) (lf 122610245066955) (lf 122610245066955)) (lf 3342661)) (node (node (lf 88521223397525) (lf 128654940913716) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 9372063007504822370404) (lf 5033746499) (lf 5033746499)) (node (lf 16711999717) (lf 972891874627551294) (lf 16711999717) (lf 16711999717)) (lf 864793392365174842)))) (node (node (node (node (lf 548875) (lf 125353386082376) (lf 548875) (lf 548875)) (node (lf 6375596055) (lf 8486367065097252634678) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021381) (lf 90169080578056) (lf 55531042021381) (lf 55531042021381)) (lf 130857656139978)) (node (node (lf 1155211) (lf 100065759117336) (lf 1155211) (lf 1155211)) (node (lf 1368103) (lf 126456320278586) (lf 1368103) (lf 1368103)) (node (lf 14027432139) (lf 82473304375316) (lf 14027432139) (lf 14027432139)) (lf 991351)) (node (node (lf 1812111379) (lf 9371810766343270563868) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 14630469704) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 122056126218266) (lf 119311307530437) (lf 119311307530437)) (lf 3293461)) (node (node (lf 18143619751945) (lf 125355869110316) (lf 18143619751945) (lf 18143619751945)) (node (lf 135252212596886) (lf 9150621005030519259220) (lf 135252212596886) (lf 135252212596886)) (node (lf 122610177917086) (lf 1071950177185021994) (lf 122610177917086) (lf 122610177917086)) (lf 3162479))) (node (node (node (lf 1335443) (lf 14630469643) (lf 1335443) (lf 1335443)) (node (lf 10625612834976808763408) (lf 9150503894947532996662) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5302198343) (lf 972852292208803848) (lf 5302198343) (lf 5302198343)) (lf 110620845065368920025317422)) (node (node (lf 6346382602072256233604) (lf 1053925882802536472) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351817) (lf 1026926274868215872) (lf 1351817) (lf 1351817)) (node (lf 6375989323) (lf 7231889370199221420052) (lf 6375989323) (lf 6375989323)) (lf 8121139288)) (node (node (lf 46732801122323) (lf 9150566931048665137180) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702701) (lf 1117018059967332424) (lf 11879702701) (lf 11879702701)) (node (lf 7986536471) (lf 114359947362336) (lf 7986536471) (lf 7986536471)) (lf 3277089)) (node (node (lf 972861642219094152) (lf 100067638165556) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356244535) (lf 9150621008329054142554) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772475619) (lf 108864805060676) (lf 15772475619) (lf 15772475619)) (lf 810733698323546123))) (node (node (node (lf 10000343173) (lf 16644104312) (lf 10000343173) (lf 10000343173)) (node (lf 2885984291) (lf 9150611981338590085174) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 6272568601973985820684) (lf 44535120437257) (lf 44535120437257)) (lf 9372026984762366017742)) (node (node (lf 1695883) (lf 126454038577176) (lf 1695883) (lf 1695883)) (node (lf 8633859947400709554314) (lf 125357211287616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 8781532965983954173972) (lf 1712209) (lf 1712209)) (lf 17114710238)) (node (node (lf 99516071190661) (lf 6863008545114027376684) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187619) (lf 8855392030659290234956) (lf 3557187619) (lf 3557187619)) (node (lf 136354006204568) (lf 118758262374436) (lf 136354006204568) (lf 136354006204568)) (lf 3260721)) (node (node (lf 8043618172539944263818) (lf 1144013269854912564) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362584112) (lf 136355548954736) (lf 4362584112) (lf 4362584112)) (node (lf 61029808365607) (lf 130855843250256) (lf 61029808365607) (lf 61029808365607)) (lf 98965106786356))) (node (node (node (lf 1368199) (lf 8855139800492854706200) (lf 1368199) (lf 1368199)) (node (lf 55528357404677) (lf 12482838586) (lf 55528357404677) (lf 55528357404677)) (node (lf 129207314800843) (lf 7231889365801174908940) (lf 129207314800843) (lf 129207314800843)) (lf 974931)) (node (node (lf 3288604689) (lf 9150395794262824747036) (lf 3288604689) (lf 3288604689)) (node (lf 97318390243469) (lf 981896874993221704) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 122055857782806) (lf 6107603027) (lf 6107603027)) (lf 3178765)) (node (node (lf 3691241495) (lf 918828887084433452) (lf 3691241495) (lf 3691241495)) (node (lf 3557064724) (lf 9150639015030982262860) (lf 3557064724) (lf 3557064724)) (node (lf 999919527894007962) (lf 118758396592166) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293511)) (node (node (lf 10537361557) (lf 8486529193584326639668) (lf 10537361557) (lf 10537361557)) (node (lf 15235326147) (lf 9372026979807314968678) (lf 15235326147) (lf 15235326147)) (node (lf 2040039) (lf 1071975465952673854) (lf 2040039) (lf 2040039)) (lf 105557948629003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13691347020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966595743) (lf 918834384642572342) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 96766150443016) (lf 125907840311491) (lf 125907840311491)) (lf 1071985919098699946)) (node (node (lf 1155085) (lf 837753098406936600) (lf 1155085) (lf 1155085)) (node (lf 12282290339) (lf 139650460008506) (lf 12282290339) (lf 12282290339)) (node (lf 13758980237) (lf 84672327663636) (lf 13758980237) (lf 13758980237)) (lf 8523800631)) (node (node (lf 10403094675) (lf 1035913683047874588) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 1080983764853276744) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 6493992592248802672672) (lf 117112149942421) (lf 117112149942421)) (lf 3227927)) (node (node (lf 88520954929301) (lf 136350985551916) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576050203) (lf 9371999948313946046548) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144036915530023070) (lf 108863462883376) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3187075))) (node (node (node (lf 1089541) (lf 1144034161448697946) (lf 1089541) (lf 1089541)) (node (lf 88521223381137) (lf 9150539923744552026166) (lf 88521223381137) (lf 88521223381137)) (node (lf 113263053914246) (lf 7674728314962298044424) (lf 113263053914246) (lf 113263053914246)) (lf 132507192090831)) (node (node (lf 7527046286980775231620) (lf 7822338305145354944536) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 58827831877675) (lf 1144019866924679232) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 9932619796) (lf 7449862223) (lf 7449862223)) (lf 16712130777)) (node (node (lf 46732801155093) (lf 131951865233436) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460909) (lf 1117019159478976584) (lf 12953460909) (lf 12953460909)) (node (lf 1777753) (lf 972865486348337184) (lf 1777753) (lf 1777753)) (lf 3211559)) (node (node (lf 50031738724379) (lf 9150404814656219037748) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356211759) (lf 126459138850916) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772442787) (lf 122058944790596) (lf 15772442787) (lf 15772442787)) (lf 10469212171))) (node (node (node (lf 11074117765) (lf 17046790270) (lf 11074117765) (lf 11074117765)) (node (lf 15235063971) (lf 9150639002936354357302) (lf 15235063971) (lf 15235063971)) (node (lf 50033081294923) (lf 84671790792716) (lf 50033081294923) (lf 50033081294923)) (lf 9372026984762097385646)) (node (node (lf 1433759) (lf 139648178307096) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 136352327729216) (lf 1417261) (lf 1417261)) (node (lf 101553901283135817486237712) (lf 6493992586751244533782) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3195139)) (node (node (lf 117110136283269) (lf 9150404810258172526636) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 125358016593996) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 936838887815757860) (lf 1794139) (lf 1794139)) (lf 3277119)) (node (node (lf 18143888236565) (lf 116560312827956) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581232) (lf 8855473108646722584676) (lf 1581232) (lf 1581232)) (node (lf 531481387455791142) (lf 891820483057057854) (lf 531481387455791142) (lf 531481387455791142)) (lf 1116991671687872523))) (node (node (node (lf 79791760533807327459983364) (lf 94568200896536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611185315) (lf 1116994970222919738) (lf 11611185315) (lf 11611185315)) (node (lf 8634058124478226456714) (lf 7969786150348663422988) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 679987)) (node (node (lf 10805715085) (lf 7822239228152575868956) (lf 10805715085) (lf 10805715085)) (node (lf 95119165653132) (lf 1053954470104891464) (lf 95119165653132) (lf 95119165653132)) (node (lf 14295916691) (lf 1071939182068744214) (lf 14295916691) (lf 14295916691)) (lf 3293453)) (node (node (lf 6715326495144419672198) (lf 1116987273641525292) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 99517749035156) (lf 8486484175180238897236) (lf 99517749035156) (lf 99517749035156)) (node (lf 1745101) (lf 96768432144426) (lf 1745101) (lf 1745101)) (lf 3244363)) (node (node (lf 10805813389) (lf 837769591081353270) (lf 10805813389) (lf 10805813389)) (node (lf 14161633475) (lf 9372063014101892137072) (lf 14161633475) (lf 14161633475)) (node (lf 2040049) (lf 7969930296323065118788) (lf 2040049) (lf 2040049)) (lf 1026926274868150283)))) (node (node (node (node (lf 1335429) (lf 14227767303) (lf 1335429) (lf 1335429)) (node (lf 999887088878043286) (lf 1035927976699035702) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1026937276964839618) (lf 111059801817096) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 62129856929871)) (node (node (lf 81000834017446539126980612) (lf 9150449835259330035736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486322024707295297670) (lf 9150620990736868098106) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758931085) (lf 87970862596116) (lf 13758931085) (lf 13758931085)) (lf 17114800375)) (node (node (lf 12013723795) (lf 112160655638556) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446959) (lf 15435874376) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295802005) (lf 91270202834976) (lf 14295802005) (lf 14295802005)) (lf 3195163)) (node (node (lf 119307817394327) (lf 8634112148975479734316) (lf 119307817394327) (lf 119307817394327)) (node (lf 34088820228122) (lf 125358956118106) (lf 34088820228122) (lf 34088820228122)) (node (lf 6778806339) (lf 130853695766576) (lf 6778806339) (lf 6778806339)) (lf 83571943997464))) (node (node (node (lf 4630585349) (lf 15301959780) (lf 4630585349) (lf 4630585349)) (node (lf 7084274890716363292816) (lf 125356540198966) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1035941177349128326) (lf 8191246156226359771144) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 140203907735759)) (node (node (lf 81605370723245044590002182) (lf 116558433779736) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102816082665643) (lf 9150503900445091135552) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040730831) (lf 118757188632596) (lf 16040730831) (lf 16040730831)) (lf 69826908110942)) (node (node (lf 83417800140907063963435012) (lf 9150611967044938924060) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030833297) (lf 1144042956669141064) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120901705) (lf 91270471270436) (lf 8120901705) (lf 8120901705)) (lf 3326247)) (node (node (lf 85232590957989897477251082) (lf 7527136372163099492404) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576148527) (lf 139653278580836) (lf 34638576148527) (lf 34638576148527)) (node (lf 6778798148) (lf 118760544075846) (lf 6778798148) (lf 6778798148)) (lf 1144000076588236828))) (node (node (node (lf 13221798021) (lf 1144039659006836836) (lf 13221798021) (lf 13221798021)) (node (lf 12013887651) (lf 7527136375461634375738) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 87970325725196) (lf 58829979607107) (lf 58829979607107)) (lf 7584202800)) (node (node (lf 1187857) (lf 9150638986443679940632) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 9371972915721065496640) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579089) (lf 8191120063133374562326) (lf 132505178579089) (lf 132505178579089)) (lf 3318163)) (node (node (lf 7822230218758660702340) (lf 9150422824656682041388) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388643) (lf 136353133035596) (lf 12282388643) (lf 12282388643)) (node (lf 50033282596890) (lf 7969930278730879074340) (lf 50033282596890) (lf 50033282596890)) (lf 3195205)) (node (node (lf 17594132414484) (lf 119858847760436) (lf 17594132414484) (lf 17594132414484)) (node (lf 1597507) (lf 9150639028225121796196) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 936857579513495614) (lf 16040911047) (lf 16040911047)) (lf 12214919222))) (node (node (node (lf 9731907717) (lf 9371720692151699734552) (lf 9731907717) (lf 9731907717)) (node (lf 12148121765) (lf 9150503897146556252218) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921869) (lf 114358605185036) (lf 44535388921869) (lf 44535388921869)) (lf 2023603)) (node (node (lf 11879456905) (lf 7084387479601361141788) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 981901273039798344) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 720660606935629850) (lf 1744981) (lf 1744981)) (lf 3244303)) (node (node (lf 819742003734659206) (lf 9371864818334892130348) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307581975) (lf 128657088397396) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 114360618450986) (lf 1826911) (lf 1826911)) (lf 3211601)) (node (node (lf 2214846491) (lf 8412553067204515938358) (lf 2214846491) (lf 2214846491)) (node (lf 46734143692867) (lf 7231790284410349322248) (lf 46734143692867) (lf 46734143692867)) (node (lf 61030076604459) (lf 8191327255104513048646) (lf 61030076604459) (lf 61030076604459)) (lf 112159246352456))))))
set_option maxRecDepth 524288 in
private def p31472 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a8e0338ea29d7b044c0328ebc9e9307fc7a444e9812613a272dc05b1cb5386e0388e1a9ea304147174473812a11ca05bc08f016d02ce04780b288eb025423a429f80de0a7a16ac09305a90b3604982cc859f024c16742d181260b4270bc0931c2d0b4e04982d282ef01b40bb417f80da05fa042c06b010902c604780b0815f023c05740b5811e02d20bcc06d02f104960488124839b02440e641cb8122072a0e8c09103a110ee038843a887b01c421e4e4387e2390a71bc0531c6d38360378e0c8e831d0415d4f4f8d3619e27a6c19504553d2e0c08f449e033c0403a4f498112043c0eb81ba9e8f16d401a4f45822a05ee036817a9e8708540bec06d02f91d2e180874a9e830f34116474b81de0f3419347438e961d0a373c6e70f2a1cb41154f098b06160478483c89e7f198c273443f80e210fa79ec2170b293cee72785949e7318d436747598f1a1d62674cd6b06fe33a23bdc75b0ef51c763cb871c9deb021c07282df0086026a39ec0171dea1cf279bc10d030605c279ac21501b9387e0298e1e9e671a54360470185be0394750429380ce0a4a05fc701017d3cc62788e189e5f12f406e48ff927a027a478c8f1077623fa796c33301b90cd619a80dc8e1b1e443864f2b8cb6135a794c3cd04513c9e3b486e28dc3018c04686e11e293b1676280be9d470c1475147758f321dd2792c0930622037223bc09508ed3c8e19f80dc9e43040c1204479812a11e278fc44f09a93c761e689089e371a7433c4f198072027a78ac4a500c60f9c78a4f1780c63c5622484348e0b1c1405f46fb817e1bec3cb86e300f13c4e76e878087330e6433c4f118df602fa752cea505253c2678480be9e1b018c7864f0f81d201f6031807c9e1b00f403a4ebf80c63afa785c3cd06593b167628294878f1af41e34f098e021d5e3c887569d6b02fc75a822e9d6f005c05f8eb70dad1d1e3c687469e0f04547814f0581b6139a781c06d043a05e23b0c7950ec11dc63ad8770927b24f405f46fd8dfa02fa75cc397017e3ae40dd4e27817e136c71386fa9e033b7c1144eff80c6038404d80771dfb3b7437942b9872e0ae277dc08b05713be63c2875b0df13bde3a3878d0ded3b5e04780f905de3b5a36fc6df0f093bd63c686dc8e071c0c05f4e55869a0daa3a0c7411caa0c9a779c2a107193bc615683d69ddf0d4c1e0839c9d8303dc76047098e121e643724eed869a0e72775c4ef0cf13ba626585928edf03d43b74e99818a032c74c4ee781fa08fa772c34d06d13b8e15d80bf1d6e1d0a770c7970e811ce63ca87389dbf1cb476ec7950dcd3b6e0eb82289db304141234e4d809e3932378c7990de13a7e74f83289daf015c0574ed58f321d0a762cec50e713b3e0338ece9d8707fc0ec80bf013a24f637d87970ddd239607282df06511dbe047804d015d1cd647288eb04da24f2370c7710dbf02fc37087048dab1cd439e86d50dbe1b8c3b78ec28dff1bfc05f4ec39d8601e2769c0bf086a1bfc3b6c7950ed93b4639e878d0edd3b3e12882929d9b0374014817886570cac05f4ecb81360c9c764c6f10e971e643a54ec7812a12e406e4e4b9c9602fa38bc7950e2d3b163ca86fe9c971c04725817086571c0c19587518dbe1d42761c00908693b0604781f31d311c4e3cb87129d7f01d474ec0bf1d3a1b8a391c7910e453af610381709d771e5c39a471f8f321c7a3b4c7970ed13ae638f8eb78f321bf275ace9d0e51073e04881ce9d6702fc37d86d50e5208aa38cc7190f221cea758c7130f2e1b8a757c229027e3ab63958eab8f321c22720c0951c813aa636f873c9d4f16743004ea58e7a02fc36f870283a702440e94ea384a20a420e9c11d03a53a861938e9f817e1d2474ec7970df53a6e15683dc9d3301540574e978d161b0274ac6930d813a4e14383729d2302440e94e8f8d161ac2746c63b0d95097612d825d0d0d3a2e1a083dc9d131a343574e87836e077a742c10504893a0e27685069d030d541ba4e7f81b6165273ec6a30d7139ee12b80349cf31a5c3614e77829639d61ab83749ce70d5c0a883749bfb188c2188dfc9ce305b41c24e6f8d3e1b2a736c3a707520d8c1674e6b8d0e39a601780310b7113a618a82ce89c3138406484e89ccf1a5c1dd83829ccb14e4731c4ed0a09398600e80310841397e2638e3c9cbb0f5c1214e5b86e204640ac4e2187e2388272cc09509820fc423c4e57822a056272ac7970e91394e06280c90b1d3946263821d0b1d393e06480d9048110de03884369c9b01ac07e81a30109392e3c887189c93176c2f086869c8f0d5c1b94e45819e035401a425784aa095c3434e4380e2130421b4e41898611e227ec11b09f938fe25e8e3d842e163a71dc4a509b138e607e8215033a090271bc0fd1c6b01ac0d480848f0f1e5c3c34249822a056a121c249018a090a719cbbf1c631a7c35c4e2f897a139a716c0d7048938ae08183469c5313543b48e278f2e1df2712c69f0d4a17e2711c3130cad388604a84c108e5387610b82408b2302541f58e1c887301c41f484388b1b164406c858c9c3f01ac08080849c3b123425c84729c3712ec21b4e1988b6156a70bc2590599181622d86049c2b116c2af4125824a0732359c6910d65384e27a84f70069384619186609c1f0d4c1d7839a9c1b096418a829e9c1713c42ad4e0986460b82703c4d316bd) (ReplayFast.packedGroup 6 0x343c6d583c10fba06dc3df48499062160c42b483f87ce3ada40bc16d19dd1f263dc87c9019e032c2c788171062160c3668856902f023c64180931b060b6c16e8d9d055a35423dcd0950d7214dc2b8808f005a006c0498573084220343e487b9104a205c203809909da20fc63782b71091425606780cb012a024433e869f0b2a15ba849d0870fc53fce3478ff2a0570f048155091881a16fa41fc09501263e4441f908f881a1412846c58f0d9d422e64f8c9703b2311a844c13706d5421e34886b0a10b0d2c840508386960daa840c13106d541fe1368ee488af115c22c8eb6a0fb116c3004e718d3a39c283dc4ed0a7a141a83cc13b06d541ce2ce82b708b6181a41bc2651dc91ff62bf855c8bb3176434347e5836e34123ecc7fd0fca0ed43ec47fd875e0f043fe47dd906e0f043ee4cff86a641ca650c09501263ec2630c59d0b81316613f82f6989331646248ca103b6318262ccc5919fd41de15583dca0eb09443695073836e0e72838c03900ee3bf43c7506f84720f62836c029019605fa835c4ef0a0d326631a866a98b332640ee8c589893075c0ec8c489d633ac40b8506980b202ca1cdc2b70735419e12f82610d0d419604582fd0e05418e033824d0da5418618582110dfd417e0a7837aa0bb03e417580b2a0b717ec16750598206415e10b80dca0ab36d42278dcaa0a7132421e505186220ba4827c253059941360288084a097102c2e2481989de1572407c59d0b851ffe40787ff08162062407c40d080e203a824c323079d411e01c904588fe0272821c55908c13bde16d809b1dee3bea820c4ef1c313d7e7af86f2a07f3bf404d4f7180923dc281ec0eb00e940ee228850300ee1c240a0503983ee091281bc5b1206b1aa4343474385fa0c9c3a18efaa0670bf412782d9057540c610c811d02fd40562609014a05f180c816c2b5074940ae15b861d1b1d40a60fa83d8a04f0d741d250258b3619e2811c59b0b81408619b83dca03f052c1ba501d84fe0dca0b1c117039505760b1801d02b9406e30e86c0a03319fc1ba50178996195a80ac3f1087d10a6276850a883f107c0108428a027016424a83eb0841404634185caa01f0ff4244500d86ae0eaa805c08701163fda804c28706ed401e143837aa00b0d2c1dd8384a0070d541bb5001858a0eaa7ffc5a90c1d3ff634586ae9ff70d0c1ee4ff98e661dfa791c3311e45190632080dc9fef0c8c1714ff58276078a7f9c53b0d5d3fc616286109fdf1a3c3574fed858a0e927f5c33d0cd50e861a683a09fd3094c1674fe78d121aba7f2c33707ad3f8e2ce86069fc313bc2af4fdf811a12c43c64fdd811e03dc06e4fdb80b202c21e4c39707913c9e21a8f2700f13cbe10b81051e5d3f660ee809a9faf16bc3074fd5807e111421a8f2700ed3f4e02680b08ad3086408e81ca824b15a40924f9781363e5c1154fd182460d5c0e54fcf841a0dfc0b84fcd81ce0114241809e9f9713241fd4f478b6e3d1a7e4c5570b1d3b0625e859485df07d411f41f382063b040f9805505de02c42bb8fa49f8f035c1234fc587ea0fcc3434fc3842a091a75cc08b060e3ae2751c49d03ee02c238cc37f021a3a8c38c817099d333a46d24fc1803a05e27dfc115033205e21e1c75707853ef6277855a9f770d541b94fb983b208a27dbc4a90f193ed601c844f090601dc7d9cefd01393ec631a86129e6b01b479a4faf81c200e403a4fad86121bfa7d5c0db09c53ea61cb820903753e9e1ae83aa9f4b056c0b1811906e53e8e32b86551f4316bc30a4f9f8c6e03727cec11502fd3e6e0bc8031086d3e66115809d1f2f1bc43954f959eae10927c9c4c708793e462d486149f1f1c2c3794f8d83b208aa7c5cf1309a93e2622986e700f93e1e1f48f85898e10da7c1c71d03793dce7b9813e9f0312ec7bc4f7f890602727bec4bb09c53dee1a6839a9ef30fa421b4f778066108a7bac35307393dce38987069ee3140c0a04f6f872a06ea12bc25705193db676e80789ed70f8421a4f69822a05da7b3c77d09a93d963c6877d09b13d8e017811f06ea0a327b0c5c908493d7e76e80749ebb07fc0eb803b1e013d6e1f484248e83022c16c824f0e813d6608282409eaf0fbc1f686869eab082c3c64f5386960da2765c0e500860b7c7654f37820a138a78fc4091e33134c2424f17822a05e21c9c4ef080e14121c5c38b0cfe0e4a788c2d708f602ca768ced108691d0617e87409d97021c7654701810e1c0247fc08711fd3a960338ea49d8b019c7624ec381c63b0a370c4ad0dc11b5603486d48573022c15c4f0b81da3c7a77fc4a909b539761808f0a8f33021c77f47978af639723cac5791cb91e4e1008f368f23129c78b478f810e3c6203cc06300f101d6031807480f7018c03d407780c601da0ddc08903750a460338290813f021c04f42bb81160aea0dec089037910d603484348137021c04d4463811a118a0dfc089037d0a56033829482e301940b84461811a118204ec0870139028604380a0857b022c15e46d98f2a1b62385c7950e151e363cb8f108da71e5c36947858f2e1e3a3b9c7970ee51d6e3ad87848ecf1d6c3b3478b8f1a1e4a3afc7910f151cbe3c8872e8daf1e6436b47338f321d7a36ec7990e65005e36e80168db71b6c00b46d98db2005a36bc6d7002d1b4e36980169e0303a40318f0087870e5c10483070785)) (q (ReplayFast.packedGroup 6 0x372a64dcdbf1927114c6de4c0984da0dba421d10309c920ee038806b183a308c2238c209043009c00c84990a3e1082297c5371fdd034669784491a59008e41080230862210a011c52f0f3e008c6808023104214bc41d80d5018601ac60d844101a2308241dc027003220ec28e8c9a9077112406a80c300e217b427391068a5f20843cf884f0a5e112c7f7452f90421e7c427806d00d632cc604852f0d5d20863cf884f01aa030c038806b199e324c41085451e4e30f46fa844f081637e4665883a99273b0c29b879f19253b0e038806b1d8632cc61e4ec3999e03540618071196637d422790e31bf1333e0118071199e14746598dbe999f1e7c4278071104215142a58dbe999717cc2734cb38f3e14fc4274caf80e236f2011c02300e232ea649cfef109d008e6498445004632ae2248cbc993717a4212438187021aba649c06b17f50ae60448ec281a317b4273402381aa030c27184e70cd23cfc24c8ccf196603ac011848f1995008e0378cab0ba20c3425a806d1926035406184e308f6139c32c80d301a201840118025011a0f9c15c85fb0bfe32bc16782d71d3e43bc103857b039a326a884cce5031234aa883cdbd220b11146d94f61804e00647b04d018a3a152a631cf5f01391e860ee87a098b7316c68081db18c5316e0ee81d718b5440e2f98422a1eb15cc60050f18d161afa872c46b0c1d3e3e1268ea49e4f1e7c2a54cc987ce1182600c0d1004615ec0e647b389de14123d0c09d1f1e0502332c30d05fe309c3328c168f3f0344061806b0f3e43d43d98809180215241238cc90892110460d851d21e21e82664c54921d61e82600c07100d6009c00c8c01183a439487f4c0180d6009c00c8449088233225ffd0ff1839200e00a80071e4d1ffe1a58c6e8f6705ac87a87b30a921e823e7c03f00ee104c39986e48f6717d487a87b3025214dc40488211076142620584ed0a111ece3d9879f004e00644048bff084a179c0388843086232ea3d9c7ff180201ac03681ab04721e7c0388027003217d421290ff10061ecc09d87cf21fb3bc41bd4c0182d61e823ffc0d501a201ac01380191802200c2fa8425184a306c3ff858e980301ac0138019180233268728c1a98031e7c038806b088230725ffc07117fe11242278cc897ff01c40358c0108822ffa878c06d00d643c20b5c06d00de0e2c0b547db8d2a1b0a0b5d0f50f3e43f40b587db0892113c038806d19ce36bc0c2851d19751f6e87e80d501a201b43ed816d19de44062b8858e82d71f7c036806b02da30120b3c16b02ce3ada87fc449089e36ba87ec85921e943e62248dc09fab0f847ea479f8f3e43d687a90f8a1f71a4c31186bea1f301b40388dd11b8243de2938ceea1eb035406886b90d3e16523d4cc23031630123cfc0d501a21e7c2ca87a8a1e3327c8788bfb00da01ac879c183180943c60368c9f00d6303264fcc9f0312063c6474c9f993e061466950ef81aa030c2b984e2a1db061467547a98f5203540618dcd21c715dc27150df831234ca3d4c7a910b306042a648278186035427384e30cd21e5a408cc2519de061466047a98f3e0354068806f0b2a35c43cf87a901a203542ca80711b9a3cfc6e085d11ba91ea63cf80d501a2030c40887a90bd6139c2ca8dcc90231e7c06a80d10a92165406a80c3004e00646e684e70bd617c4408882710b210942058db69cf30eec73c47098e1201d286ec57b08411e7e87190df01aa030c038806d00d617bc2fb84e719d636f4610879f030a32f428e8db3088a43740b687daa1d701c4036806b19ce30740c48d2c8f3f1ea4218879ea1d30a24873d01106e5438e01380190bee17d421280d50186139c038806b1b7a30846d984451011437e34f854921be0354068858f0186009c00c85f709ce438c872c5f50849438e0358c2100e236f46d98445100617d43ffc5730ffd438634c9024a1bf1b246e68f3f81aa030c79f50dd80de01b41c54ea585fe3a9236ac6d50525436e1ae83a6a1b308640d08178a1af093486ac30d05253db626a8f6d0f01434e02680f5010943460108027005a00cc7098520a19f129423e8461082243363b08776a197391421f50c9899210fa863c5af0c2d431624a90c387d611ca860c10f03b606f277bc6a70d951c9618180e50dfd0ae6231862f0f161de2002c39705b60ae40dd800500223bda15cc7250e461d1c37a82b9000e026a77bc2fd1ded42fe032820f0e0542f61fc8686a177065c0bc50b9824205fa304c4c50c120fe423a4ecd80da3b3285bc1b70ab942d604c81e48c7718ec859c6a50d9142c620590af8b3a16fa856c66f0a0d42ae35386cca15310242df50a78b3616fa852c0990915428e1ad814906f1428630d85a10c01427e02c80b69f4302540498fa0a13b0f5c18d865ea13736e461384451b8542666098d67088a35a284ad0950f59425e047809305120bda84ac08f01260cdc178c27f05e1424e13f837a9d1b152435c47ad8f5a1fa266fc13320f531be34d85a10cf131b63528e8c90931a2436547e386a60f041cd47b985be31b23d6d09310a61ee43d6906f0aea212434f87dd8d721f262bc854c8f5b1ee43f187ad0d3e1ae406780cb0d9a0f642c782390f7f15c42a647ada0da033c065859507b208e404980911a1e36ac1e083970f5a05b466f47b98fc6033c06580910f72163c3e4869f1092) (ReplayFast.packedGroup 6 0x466e354910e85cb0264172519980ae02c28cbc265232b0c6c1795193a106291a8c8c26506d143d625c90f4a31f19fc1d35131a262142a214c13b0851463609d840d0851462e206850ca11f13b4847518986ba40da89dc3eb2275445e88b86cca30f13c433c4809803220228c2c8df0a822cf28c1c5e30bf1460611288cca2ff1a542c186c285d70bb417582b2a2fb00c4010815ea2f719b43035179805e3a428bbc0ad062945d619d82f8a2e71a5c1dd86c0846308c406e5171836e0e828b7c13b1ca944868908606a2db1a942f1516b8c323bda8b4c5451641459e1c79165843204740e65163820a139a8b0c5830ab5457e277850a862b0cdc18a515d8b36456e1a58f4ea2b32e4c3118b8a966b18743148b34a2af08d41ec51558c3a18a45e151538c3a18a45c651518b0639e282ad0551845453e19e83d6a1eb131433540d3a1ea06c2012c02501a60b525c8c61b1721453621885d2a1e31874878514b88163992299c33705f105960b28532a29304ec84151478276141a20dc41b228b0a2c2e551438cea0daa8a0c94702762e6274ac6231d2944fe10980dca27b04ec1b7513b8506172a89cc40b101d0c5614182f884b3096418a82d4a26f1a7c3665135822e0582899c33905f144c633b836aa25f0c5c32a4f6d81da3db2002c30100093e5e0718f96a25b08740bf4eb984123ae27c4c0ed1f113d8e08a8f62818703bc061406f81c601ba867c3e3219d1c960438724a2571024853506180ce41827a6c0e91e990f2618383c88e33083438c46e181da1b823d0c2130f4143be02190ee9eff039c7bf5039842e40e27ecc0411fb13ed60738fb49ebb063c7ae4eff81e23bfa72ec0ef1cb91e6601c8798982b129460a51298436009a657c041195d42ee10a90baa1b3047486c5127842e3a12751c0f71d451e4e03287928f1f03843c7512586ae0e92891c14b1d01049610d81249c2f0c5470b46d58ba21b52890c6730abd447e044808b07414476265911b862e037288cc5a10c0d445e33f83a4a22709b4172510f86ba0e3283dc13720f5443634a86bea20f0d5c1d350f582fa3e740d950ed85b21d2a401c4c5062e183432946d590061b5286ac05b02c14196206880ea0b7327c611503f8d321a3c34a8bf0a07b408c2e0859d16d13fe62c18f309fa73f4c59c861b167d3f4e311861d16652db659c840916d93e665c7840d16d520ee01c883a9ec306848694f3f849a0c2c1484ecf81ea3f4a761c04f022a06640ad4d7b8d0e3d5c655c5b3006930561f1847d08c1213e2ef90c889d30964274483b81c240fc03a47df8b6a11a430747a183d60902328c03b2079193e32780db0ca11e7e16282f28ccb129c1f0844d09060114073853d08223fe426a462f8a7a150c5c1438180a60212174c68d0d6105ae1a5867881ab174486a40c383ba4432037c0410f41018639b8290804f15ac0e640239df61d1c8324019804601ac00c802700c206140c38c2280c3009c889806d00d630142258cec804f008c00c806b222601b40138c05088a11246728cab21d9009e00c8181222614b40b585528033444c036806b003230142968019004e20ec29b806f00da1f7c3cf884f00d601b4602806f0702304a013c0d50186138c0358019093a2fe4247911300d6006460f84ad011a11ec0118cab183601241f0806d180a04340378c1301aa030c030802709ce199433490f5182e302c07282070df9009e043806f00d6304c0698061004a1dd437886d71f32118c1268c150bf6303c16782d705d2027c0728c16803318bc07480eb01c2444c22480191b3231d48878d248033035406180190cd2139a00cc62f01c2444c22480711076441c63f80270032127c761462f804600ec03a862f1af63b3c41d80270032124c7614ecf8046444c224806d19d604340378d6d10761b8c01d8dc5011a0f9c8318d4d0a323d826bdccab0c5d1e166ea8dc90bfe360a317d113088a01bc6b384491b661bac3a886e30f0a3aec06a80d3018601c4035802509ce3cfc32c86692136365425a85d106060ca4767862f05ae416c6bd51158bea152a889c07100da339c0378d6922260dfc3efc38b0fbd444e0388da2a22312342c885710841443e06180191d45443616f809aa217083c0b8510386460f4a875c40b0a7237d2871c4ff08413c061008f00995f07746574f998116094436b4caf81c60272416c57b09c5209e38587208f4307747cc479b8082038c3d040238f36209c011482190423072413c06b00e2307403688218a5a30123cdc07100de438c6b48caf0f36438c4108071197634b40d288268f3732bc416803f21c6008c0388061044203a410290eb1e7e01d46e186e3096e0c343cd878c995f20b422790e3195d43be16f809e905b438c41680711b5d438e222882d004601b4793c52d19c93b0e28c84209a0309341484ccf856e383a665c62307763a52655c0d50186300624c84e290872fec6558cba905b20840118071004e006428c84210ae6124c6008ccb108636ec4168d08999701ac01380190a3210842b98c010926307c605882d8ab220b2421c0270032208428c84210932008c03684490a5a33aa410c0d50186009c00c883b1042332c24c8842999701c40358ccb183a11446d74ccb8896110c60d4821907601c40358cbf184636fc4108c9b888a36d241dc0711076326c2258cb38892))) (q (q (ReplayFast.packedGroup 6 0x2be60648596948717bc5bb49af83820e9a4c9c40b15f5262e206840b15dd150e30d8e6c837747c41d2412f8af249542a1812f03762ef429d8b7a92a7168430145438a860d241ab895313ce48bc4c949538af226bc9298af90a860d742ba8a431302254c4c5869109de470a521d06522a926be57c859d0a860d741ab8349135e275c34885751dd6277a4ccc2391ff519de2d88caa8a8715e42a18af91fe62dfa2a1c54314862be42ba9253133214ec4c08b750b0619da4cccb85233e2662929c6b515f1150e2bc854313ae494c29d92568a87407c92992570a76150c45f5257a4ae3ff492952578af249549298a43170a27b42a3901f11ad19de13683a706d206d433b855ca4ab3fbc929c57915f149460b68cd2a49f09e41428034a49b11542ad4af9837604bc5de81bb249a15d42bd8af8a49b06ec5c14a43948604bc9268ff316f5493652181bb025e2ef2910c4a51d6d478677c84d4a38b118c8dec7730ddd39b6630865f05b248da011c2fd0045290e52181bb22f63fcc0dd8bcb13d646f47368a46a37b13b42ce8f1aa2f731bc5c1506584da203c281836e9cdb1a9c8f04c6f8d1e1ac2521c5750376290c2bd8ff315f32f2c5d3899720ca2d7a521c57506ae2dfc5ba84f10af646f45a44839881a102c57c41ef881a102c57841bb83de04bc41c857503de04bc8d88a3f17722e7c2778c6f03760d5c883837503ce0f620ddd1b103de04bc51f81bb107315e45bd41bb83de04bc2bd8b57131e2b3c5dc883d107207541ca8575173e116c52184ef244206d488389e306963d4c1b582d922f606ea521c4ef148631be4f1834b18de17bc5db4a43879e0eec8838bbf036a1ff489b41ef9cda264c0f789e704da3d4c8d88a429cdb15d48d88e6d0af607bc926924f0b3a1a5427885831c3247144e8524f8b3a277c51d8695069615e433c84ed16e946f622d91bca49b49344cc51bd8abe46f47f1524d949246844f6524ba26e48d42c75155a34228ca403d155100e2f42924c4f11e370d2c78d506588b64192923c2a5072149161328372a48709b4920c3690cea170291fc323247b476c737523b8d3e48e62a686b8a46f167430152359cde132c89b52338986163a918ce6f062e4492917c26d06d148b609b9082a4573f1421f5227881a1eca912c1290a6e141a90ec5390a7a22a290cc0d909c504be8e3812ea42718642bf91a6a423036c18b908ca38f0d5c74951918996163a8b4c12102f53c6635286ca83df0d5c1ba81ef074d27862bf9136935b18748b949a986924642428c45b2141201e30d8bc68fff0c441d2412f8bea04ba359c0c90b2904be2ba812e8c0b130c23a43938afe1b320ddcf53008e0d2c0b585a51c3219e470a820b0b46043c0dd412f8af604bc2bc92110c0a274c4e689dd07262782302c12f0af615e490e92110c0a1ffc35989ac8fff1ffc1c986b3134d1ffe35989a88c0b04bc2bc921d24221acc4d5412fa43a15ec1ca81d50af204bc302880716be2c9490a8ba717961ffc2038e191e3215fc31d4807a45615148b4920f15e22c3c4b988071016116c1a5869109de3f841b583691c3219e4087813d04ce082c2d181ba8c0b15e430246dba10e2862302d1c7170504be2bc922703aa0e543028a4716be2c945e98851109a48545d38bcb244a0d2c20386971c3219e422d84892426082c2d285a3008204bc0ddc1bb0e461b6a302d219245615148b48af1161e116c302919d1646179458f522b8d6628ac50d83931475489e5c18e8f170948762bd921d244d48a609b88b2a44f15e486d81b5244b2d7c90a8ba71c2a2f2a911c4071cc948862778e14a43f007c0198420a43b15e490dd20b0d69448622d9120a06b169c81a5219964e2ea490c85450f6548665b08407164d485e20b85ca8fff291c5e292150ffe2f2a90acba709de2e0a909c50b170548464f589c70a8a275a907ca330a8a286a906d1f50749482e906853b241548365c1853f1601482e29c8b24a4131abc345c68b0d221a3452a520782f20e2a902c5ad04f6172a736c69f0d9a39bc265858f019639b2901c4772403130c26291a6a3ff168430d8602a3fb0e9c1d4809323e947ee0488093075147e62658e3ca3ef150c29f88a89e333c645d351f586c60d9401a51f3a31e1b32736c21b1cd947c618b86caa3df0504756822a9e332f3c5af8b2508b63c62817c5a10c5240ba8f6c2ad0b9547ae11d83daa21b160c88646058c3a116c3028601056a19cc1d481b51c2947a6311865c9cdb035c73651e785b2197a8f2c2b50751478e2c186be9bfb134c6fe516189e245828f0c35d074a13a488751df8cda1b028eec2b5204d476e30c865ea3b30c8c32f4d178646089468b51d783ce07328eac5b30d0d474e34183a4a3a304c40f151cf80ba108a8e6c0ef1f1d35ee3548d7aa3970eec1e751c986ba1a8c34351c7a10e28ca8e2c679069628aa8e1c59d02d6254a8e0c40d08162bda8dfc05f084946f60da82b5075546ee34986bea3370a6c8cd51b986920e928dbd1430c0146d604c8c82a36709b489e51b186ba409c35184e9071946be351838ca35b0d0c1eb456d8ada1a1a8d5c0d7047d46a61a1866a868b420c51f4335868a0cd28d3c69f0d91469634d86b0a347015c05b51a184da3d4a8cfc26d18121ad4281880ea0cb10347f1848905ba419285ec3f7217946762d086290c01) (ReplayFast.packedGroup 6 0xd44096836aa6e33bf43c7536f81fa41329b6c56b1c794dae33a8368a6d3071486d4feb9fd604ba9b3c49101f612e42725365858a409a9b1c2a707ad242e485893a85270bfc14953618de232ba9afcb010276244a9aec29f05654b3e07692cea6b711fc7b6492b927204ec5c145478a8e233a477c92b026e23ba9acc239036527c646d813713e14bc602492f0a4cf499c46b53578d2e0f0436053558b5e184295ec217042647ca91ad235226e39bc95e83d8a6a716bc3218610a6a30ebc70783cf269f0ad48ca534d98de23529a5c4551fad4b5618d92d49eef007c7bb4f0d81d63c329a4c055016d4d1e3218ef6a68b03f412052bb89964aea958c21b074d35ee93f8d7a869f0d3c1b551ef80c603ac17e80be9d970f341808ecaa19b043410091ee99fb0f8c23190cd0825315e02692b095cb1874301456d8ada0eaa2cfc2c507520e94341812322521852201cae519fa315a13ac2df002a002439b86f10dba43bc13a859f080616fa319c6331fad49ce0ff82050406344a572c1dd18ad14f646d853d171d0a56185829494cb19f49394a0f95ca29941e08a0e8dab12d436a5343856e29a422d8a6ca683038403c4705840603c4382533f8c9e194c26586cc99470c5c16a4c9d897610f2625cc4b1946076464e4c5798be075c62b4cfd83b633f299ec03d00ed4cee397874e8f531ea40ca818919d94ce60168422a66f419c1665335898615ac86153338986430a998c55703993ad61808eb4a65f0c2c3c6532d87ce12b421a532b807201da992c01d26494ca610e817ca64f022c0448c548e87093c16c8742a64b00c42114ea181160bf416c8ea0a6470764021809ca64335a41bf8da2a63f1d9c37c4fc381fa3f0a98ec0f104554a8e08e92a29caf013c72b531b809e057a98cc0fd048d4c5e0be817b018a0074042531595b224ec11288d6a627111c26a5311a1a60aca987c15106f54c3625284d6a617017c1465309a50600d40a28374a60f130c23945878b0e02fa87ad0f50c6e183a97fc23507a9242e97f890aa60b0a1c7dd52ffa5fe24dc74789390bde24cc981c62321394bfe2fb92fea60314ec49252ff9d1e24e297ec0f309523a8296ac59d25aa170297dc05f18e547f603691fd023a00d297cc5591a050afe16482bf025d4bde10981ca9e5703cc79546fb80c61bea97ac03b021e075c07481bd255601da168c10f03fe06f2130c2d1059a09843074f4d840a3d32979c11d225140ee01d903aa5e30f842218503082144be306912ea5df16a430852ed8c6a1842975c5491c614ba66b7837f1b514b9e1d883cea5cb16bc7f852e38a5a33b282dc54f20b5437e67790df18494b866d685d11b453b4625a824d1da14b7e3068474a5bb09b48114edf81d208a476f8076a5b735a42968d70a5b30d3433c52d79826174460e52d5a46e099415a82f2a5a70b1489252d19fe20b148e9473d849a1cf479f40c38082030a1e4c209079143be07290eea07303dc81c4fd981c63f6285dc1152175059e032816688af023422b4e4b80ca392a768c5d11da20352967c44f007e01da966c0511cf54b2e941901ea5930174730815aa58f013c04252c586361982961c05d084142061ad837483771b2c18b81bb0752048c0e64641869a420231fc63f0c814b0627792bf8266141a95ec3d725770c4c82c52b9997e308c0c28ceca56f031c0648654a56b184470b85e2a56705cc1c852b181ea02ca002c0e500094abe1da89b8a55b1a0c33d838e8b5b16b413d829704c54aae38f86e4a55307ec81881aaa53b032c2ca4889876a2222907d20f148d18f6319863d05a94a460638fc6a33b01740af517986c23a42879d29115d535e601a81c323f90cc617b82f906620b5264fcc9f181a43cc5fd4d7788b646726a0c09101260eaa3dccd770f7235026a2d1790599350e6c08d9b05b6320263bcda11b6e1af46dc4c73812a4a72634cc691af231dc16e8d4498d331a416c82df18e531a663482db1a85253e1dd83b5129d4a9e1da839c86230c441898610a54b0c441665219818a4862951c21902f13dfe0228f7ea543094c169529f843204740bb529d87d600d294dc0db05994a662ff82baa52f0fdc23952958b062e9a57cc0c515f14a4e0f481ed0365401634b9004a5232a9c1d78a5a81a30344606528f9b5249ee6e886bd1ba549a61da8a7e998b49a46625261a4c249ea4fbc3b513ed4a3601d8076a5170fa4941528982421a1a93cd2791b994a1e30a863905994a160a38034a5070d641ad8034a4ff0d7c93f5281843a06c293fc361006949f625e84e29f1306547c4527b94ce0f0450950a3a1460de41ac8034942328443148a0ea4f3373c35e8da6a4ef05541bd526f97a649bc5c2527582960dea939c685071949c65608545155949be2a28b26a4d349a467a526d9b52366c1e68d30913b0ebc44e526b8b062dd2934c185185d499e2c188c6a4cb2e0429c8b22a4c729841e08a08a4c30eec1da8a02a4bf08741c5525d8d4608da08dc11902361a1a92dc0c901b2091a11bc361071908c611b8230a4b30ed474a525789a6198289dc5750af60b142d486150c22131489d8472a4ab14ec29f8afea4a73fa4892522f85be20ea7b2c65b1ec947c623e8f6ca3870fa421d519f82da33b28aad24f06e5264e2068992a29b186c8a650659df21362775c9a304da27ca655c7750efd)) (q (ReplayFast.packedGroup 6 0x111c2218c36986b30f461a8451089a30ea61acdf308a630d261ecc3d1be92ffe5ff8dbca84f19ec34193f4a84b1abc33690a8a8470c7c312865e9ce30ebc73854218266329279dc2171e750a7614e82629ce30d4c738541f8d4e436c1ae9166a83b0a6c1c5541b876a45fa9cbc6a10d714afe27692be999b107c66653858b36174a6fcc133216930f661e8df89b0b04ec0ef4bf59b0a321416d8d9e97db2fd45f6862917e52fd630e862317d12fc65f88bf70c362fd277ad38518311b7669a8cf10312309a13ac4bf272d09ce126806705be010c043873704ea1bc436e86d71dea0d44139541981320b9aa0bc6431fad5056353838ca6fb1854307921d862e195a45fd21d1602150445f4ee38a3a337266ac08b1dc5313e02e937c85b3335416c8c4ea8270b2c1315411869a0db2a07cd1f19b60624609540d9ac20e5c6b24e87844a3a1aa05c373281319fc35c54078b364242a02d28b0d99500e25384d6a63f0114208931f0139351e7a38614969f34fc6a3837f19b120e641c8b0908122d3aa00c20104553c060c48f00a7ff064498e53fd83223dc297ac18f25e94fee49485b91cd2007c0ac528b87b20f5c95d86ca80e301c49454cdd80ba45f42124cd5812e0b6466a82df19b91ee604b82db0f714fe67e28436a357007c017815a9183031c8d5488380ba3e52436c86d118204cc09d88829183230409889d89a3b03dc05a4d158d4a1b3262ecd1518ba0b7468e4ab7875e0f0455b53f7897211ca756c191263a3ab47b8503b821e40ea821c4af208520fe046883ea7e7045c0e653f1822e084c0e6453580aa02c2297c57716c22c9c5e6852f127615c429b93f127e62ea422d84f1178e10c434c855f036a06dc54b90db149205b429a53f59f8a10ea9f8c52f27e24fce5e9854911ad4fc60c085ef0aa5428e8519011a0220de29f7d315048634c29f6c61505ee131486253eba52a2f4a9f4c033059a0b4c18b87dea7cf305c6cc844f1b294f960d38824a7c70b1417b5175850245d29f0c6350d953e7e31c8f9ea7bf4a0c1bc53dd86aa053c1bb4ef384fe3eea4edc3551f763bcc1eb4929806200840ac48ed925204cc09b88ec925324a409889daa7b712e424884768a8f151c5be5057812a130c82b53d999d632f40c28c20a7af4f5c46a5233843648ca8bcc35d22f14ae695c93d9191e064c60253d9831a061c5fd53d78a7622fa9eac2a707a94f4e95185530d460e3a61eca01089e30f29e8d1ad0bf14f3e2d785a90bf146be9b191ae98a3021c17e82db1d3d1ea63d48c50a147106420e851f21454f363858140a79714ec84753c9858a18528ebc46b0c2935161098d451cea045c8eb53b58d0619ec1c64895895208443c6489381de4ed2444c88911260eec1e08894a78f077476553c5821a0dfc39e46678626199c1a34fb781e23eda9e1c05918e54f063278657098a1852834c49520d14efe01f844f141d4ef62ef9052a777067c0bc53b985ae0ca23c5c48d09c918c63c58630a76f112450753b586061bfa7b5c4a708823daa12dc25b070e0a7a9d9c5a90b954ec62ef8439109e17e41fa85caa75f04149d6c663097e139a9d5c3e9109d4ea6261936ca74f183465153a5897a163a9d1c37f052111e623c857308e94e861d382d4a73f11ec7104e27840a389a9cec4ab061e1bfa9cdc0e9032a01da94cc30925314e660108084a72f199c2735395a0ce0b529c9c0ed0df54dce0818f34a5131294879c3e308c5422e08f92889c4f12a47134f118cb60ca266bc06b01fe0372669c20306021e3261cc08b060e1bfa56fc5df20292a761f88e1a94c704740bc4a558cb6136a528c0110521283e07680788dab03cc18684490da928362b58e5889b303cc255865b09b23c4419445d98bba1762500ca01187211246fb4a018882111462049ff86e63a0402d815a92db0d4c1cd496186764dca201c4032115256e5078aa1075e29524acca5115be0ebc54e494f929e28341e08a62929f0eec1da89fe9143283c1dd83b51401227644e895112b60f044b6489d929e25641d789609127222444e88a0911322244494c519a6230340c68cd2989b498487942d9989a0b7416c8c50989b313416d8cd6a7232b1c486813b138144268848c1aa71f08540bc4f999f322f629c6c4a7088e136a725c10d1c954e1e0459386a0e30384838530d80aa058283ec05d02c1249e23e930c91d73be426b486d90da249c09b88ea911322244454c7181f6127493e4c59876a0eec4fe49f78246072a412c101258d1ff61dd89f68ff328e454483af1591124e249856126651fce00f803308491fc62d0907c8f8713c43fe47b18f621f0a3f3c53b10491ec63d887f90fe61fc43f387eb856e1faa62ac08f012631623f5c095011e024c048809918e2315422d81b70fd51d0e65e8ca7196232b40798742a717025404980910ade1a0430a5389856e48da9c3c3071c9542568069094a18f025404990c69f473e8c30953859a5206246715383830a32da9c0c0cf0196440241fc4ad107d316e04980911f4d312e62d8c4aa6ff02540498614a6fb1474212529d819e4a72806c093012240328eac27f24e90eae35291d4804b0bdc17c80251e4907262d48031058a0d947f88f91075613140e48472a6f7024c04a8f90a28b10748a25379858a1e7c9bbc2f701f202c29bac3a30d0d4dce13f82f286a3) (q (ReplayFast.packedGroup 6 0x380e25584b70962380a9c1c3e9019210da2b3c56709864a5a88ec10d22393be6252847f09aa3be404f4ed38c5e4f5a3a9c069096a3b4a1e4c20907920e5c3a9871f037d4bde34384fb89f613e401a52df9ba6196c6cd52ab94b22ba41d78aa48b2f1b2c2cb432b879a0caa822c04103b6411252ac4ab14a94476106938691fb16a447e937ca1ab435483e85caa0eb1a8c7464e898a763a22828c49f1fb53f3e9e484c51fe1312e2188c4a8dd71bac3a8874a9f530f343a04f5585a24aac05c4eafa70630626fec2c505e92d8e70b838c9697131496f49ed81264472483c0891ea923c657a8b4b08162d8a477ca1b08622902442c0c501b2139a43fc8f111de241a43dc58313d921e62c18bbe8c0311f430048758a8a25ca384c87b10fe21e46fe8874854323b4437813b110901b602782af1f49006610a817e800b32f400c8e751d5e15a4685806d1d020dec1ba906d06b600146cc8ed720a20a8463f8d7f1ada01040ed825100ce1c241ef924e8e13043c04486d90e423ea46d340059b4e0dd41ad837b1d0232f400c8e751d5e15a4685810f01120d9c180820921261c2463f804103b603940028d7f1c2e413c6b680d7062e019c0bb8dcf030204fc383870b0e3a1e347ef86f3037a12d46e2809d0aae4e7c6de4eaf9d5e0dec13f87089d7b1b2c95d86cc9d5f0dec13f8cbd19d639d47578d9920a20a846bf8d6d1d7a3dce38c8da69dcf1a9c1c84ebd85564f62757ccbd18fe01047578ceb003239d41b3831b1f9e385c8278d6d01ae369c1bf90751a16076c75e83d71dcd3af60868f731d7941d600c8fd106e93f3e63f8cbd1d5e006473a83671afe3f3c0ed8d0b25ee048c1ba4ee783023b9c9ec4fcf85b6039465e804119d6043404d86f30e1604fc0c0936f27b11c2600c80570e1202ba757ccbd19d634bc00c8e7506ce0dec7578c7f00ae1c2413f80ae9d5f08040c1810d00820774071813f1d5e3f3c38586f301360b5ca1583ce9f9f080c086813f1d5e1c1c1e687131b323f3c1508d6c8e13006407b8d2f197a03d4610818f007603e46cc80df1cea0d9c83a8ceb0ad2342c08781d703fe1c2283ac0f71a5e32f407a8c21031e00ec07c8d9901be03141008cbd021a0d9c1ba8fd11a16075c384ceaf079a369a05cc03b01d2063c03a401986f60abc1ba835b06f6075473a8cbd06ce3084031803b0e1233ac9ec810d027e1c1c38686e900ea01ec32880b901c200646cc8c7f20a20a840478d7f1ada41d492747099d0240c41ba835b1d0232f4384818128511c267408e7520da01b465e8d0b021e022401d806306ea0d6c1bd825503aa0d9c09f87070e1203840758c7f1b32015c1509051006a35b46bf907587be41d2384ccbd06ce00ec0ea8d0b021e1c2409f542b821a0394020813f0e0e1c2c38986f301360b6c6bf8e171ada3f3c6d35429831e05dc10a8d2ea7e3022c17e86fea777041c2734bf1a3ee2c92004cdd31a9e372c6df80091add2fb65f68bf0a5174a2c85553b98a46149467953a381060aca99dc1b725294ce610d81ce9d9343bc76488e494f31ff453c4eef80364ce2648c5a70b952ff60db8eee93bb2ff40c68c90921f00c4010816091fb191c7eb48f380be17247ad48f191de23c213bc277050200d2193c0ef064e4cec11748ef91fa243c1e088f2910f221c477813302622772443c8c510e204ec4435295875e3dd247ec3b5075e23f2844c34d2111364e6d38d930cb636b2878c30b060e35825dac24d04e64e8a468cad3126a089446849599c1a0a7c18c92ee929f253c4ac4b538cfe1a149ca45e582460742298c5e9177910ae721884f0d06183c2f2854927722d4c29b842b0a5e13c4347853096a72f2c2b893eb1e6215dc5af4b178d2a1a7452d45318b0614c22f2d3b9176a390c2b8843b109e15242f28b1b163217b42b89295162e43c458a45e5976a390c2b8843b109e15245d48ba71fae15c45d18b530bca43c45d24b53973e42bc2bb8b52976b10dc72184c70ae2213c2a4867f0da24a545da85371ffa14ba94ac6830c1d2ed694a8bb496a72e7c2048b52a77310dc263843b109e42ca6bdc1731af530f60ff8c3c878f08441e3452f8af214ba97ac1ff25e94e8e18593a2a71b03c49c651ef811647ba991c0e326453cae2558f2aa423035c908400584120012664c4ad19914d0623e928884eb041c13a532b834e4b1a333c1070ccd4c9e10a93ba9caf066472b52cd81c24caa919c03926813f0e0ce8fc2a25f131489742d183ae0b4288dc6bb207d435e0f393f09f1b021c99341d38432074a035c06b25993d8e00e8f629e2b12ec79b4e7b8c1e1854264911a9c8303dc7ed4df38ad648ca655c05b1cf530f60718f8c94a315c40ae4771895e11f460a8cab1e151d36018817a871300c40bd838707123f1239fc7170e7229447e744d980ca0834381400989b2002464044d9849a035475d86e300864edc61182730562366a004c24d01aa1cfc3b885d11ed636d439c874d061a099414784d91b8e12540048d9b056603cc32d93b918ad136612680d50e7e1dc42e88f6b1b6a016439c874d0eb60c341f38f15187a308c6cd80f509b130ee02c83eb092a108a004c5d121ae3aec3718c3d00124edc61d4c3d8ba2435c39f87710f2230ee1588c228f1712e43c543c7861e0f1a61bc56b1c8130d618b860d1fd1280661a8a010896) (ReplayFast.packedGroup 6 0x18fe2ba91fb07b647ac119863f15e64234367867b097a43d47f54af38d9a46443654975868225d2577ce2514d12bb607c80b493db026463241658a7617dc0b24809901227b24efc80913bd2ad640492f689f7202427d4ab3901250aa53ac809195529c64048ebc84ef202413b4a6d901235ea535c8091cf529a64049404866b202419a4a239012351a50bc80927bd278640490568cef202433b49c99012428a4e2c8091f3d270e4048ec6937320249e1498b90124bea4bac8091e5925c6404920c92bb2024965491d90124c2231fc8090c7d246e40492ba923320246bc4231901208c248bc80918e5245640492829223202493f4909901247d2480c8091e4923d6404905891d3202479148e390123f72402c8091e5d037640480dc806b202401a47b39012384a0f7c2ad0cd505965808aad03de1ecc29d80ad0d3e271c9af9083143617bc1ae90ab1c622c7c1c7857f09da14dc34c81648f6714ec0568b1d1cea04a47188e470a6e0994402850683df2c8c29d80ad0af62c7447181ef025e1ecc4e1896f04da468470491dd142d1ece20690a7163e190c73741ef8af62c743d981ee8d23186c34847b391c614ec056857b163a0b142ba90270bde38c429b87b31386285c57a84ed22b91ece20687b3161d238e29d80ad1cee48ea453c357203922067a38ff090931ad4592463b8c6a439433d93e0815b02b42b9863a8db749d42a6463b960214ec58e9461211e2bc20f7c1ef215e2c82056c53b0bee02b229dc63b160114ce33f93e08733328c365436d8b5e4ad2056cb010a7602b4299836d0db642ac925925f054e4bfa1b6c53314de21244718399138a25c4453834d026e09b41b64399873202b42998a6f109238c429b857b11024b04489488190e62204435945902765042471c9c920f622aa424c0ad0a7614cc34f89db0db71eb4319c809246914ce05683990af629bc29986db0af613bc48089128a670e64056853b1c6218cc2bd827f212614cc0558fa48c670cdc84981a507b914ee58080ad073223d429d857b0c661b6e4e2916f122118ce29d8b1d09de18cc27789008c6715ec474834d0bde438448b453b90922c3c48a853b156618cc51183af0af633fc48d46339cfa14dc277850702523a0229dc4ef120214ec277857b06a6238c48491d9242618cc707861908aa246415a86128a7713bc48084ef0db614ea48acb2d155e48fc4ba4849961e13bc424490193c242da47aca6d14ea297427788f51372245409d857b12012456a30850691eb13bc424923f12b9212613f94628db739f49128e80815b02b431d86da900b19cc2e046db9616201494586da8c773fcc59246338b3a39b433c8619109114ee2bd88f4815b02b46378b0a815b2c3c1cc86330c7614ec6378b41167a31841328ab5015a245451240ad86a60ebc707929507360ad40db8977123a02b417b4691a5aa197a29dcb2f0a761ad2319c63316321a3c92a86ae8c670e64319863b0d2229a490d8b370c86262a534c63b0d22408c13282e916822ad448ac91513171a9c27786c90af615fc85b891c922b18648ec865f12ee0c6ca1a82f9123a025c77981b71fea2732348c4ef122a262c5348ab50d2249c43574a699c1e0ad48439353166d262e50f94170c8611542ad857f21652456277859b122a0d4c7a749159d12289231dca77289a1ad2319cb1114e218cc594944f036e15ec48a4633965e1a3429d86ae87330e642fb898a87332bec1cc8b1128d62bfa1ccc98b07322c2c1748c6d16090e664c585ed073210343d990a728d10e66534898b16062cbc27786331656116c70a8e190afe18ec594868d0b420e6488c4633965e13bc7448b290c7618cc2bf924c8a7714ec5974a6994e229dc5368a6b081a51343d9498ba796262c5778a6915da17bc579498b96262c745838aff13162c52583cb1d27962c1c22d8ea70c3251c48d34b07963a2c4c9e58b072382429c2f78b32a7974f2c57dcafb1fe62bb2945c8090d4e4a2a9e5cb1327962bfc5838b0308b651bc58286a51d4e186436494718afe382aa37d0a116112c568578b14a7972c4c58e840d215e4f2c59e546d9c9a0f72a35d3cb1631513e40c857f289d51a629d8b36962751a42f79469162629a45768aef15e713bc5798af50b36408c132946313860d3434c8678a8c70dec912940a96272c0458e840d162651a4a318b1ca8d317e435286430d952c4e8538b12a4274764909855aa8cf482c3575465a4161412a31c40d0f66518629b8e30a8bf0b148e993c8a8bb02dc84f80572765516e5858993165d5166440826d1155515e1b2835702b13d1e4048f46a8ab05148aac80922a9514e2068aaaa49f202413c924f0b6a4bdaa28c24501a5513e32190b2a89b14ec535544b8aee0572942c80902a64a12845d08b02f145362d0914ca89307d43d4544787c21042768c3e11da1511614482f8a88736fc6b785d11ba551060d283d8a87f15e42a7543d8aae11caa1dc557037950e605981faa86f18648ec5435815a0be2a19c20504554ba69748ceca8631a141ba53218b36102c2df4cf3a64233caa17c5af0c8645b2a16c68707464cdaa15d1fb280950a60a890fca3070a948c153d78c1e185418b9336a73f4ca489b46018c36180432e538788fe1e3a89fc92d0b0624ea4efc091227d21ee43d89de98eb4e1c63f80f318e94e1e07280e71b31))))) (q (q (q (ReplayFast.packedGroup 6 0x3a6c74049379a22404449b8ac912753b5e9dd916307b934462f78d1097a32f442c18ba49a234044327880722ae51041eb8e7506f6330c76b8163190a076c6884e9b834a3a6a83bd0ff0882306a833c98116f64e2454050118d3e42545344f9f889e34aa73bd0f91b992cf649a89e684930dcc1ba805b04912b4e1898652955b2fb491f493595a624d4a148aad28522c86590853916fd2ab65568b3d172a13b4282850707fa04a473b4b3d955a2f7c5ca914b16792ab6a148aac979336d45e49054979b068c83b4bc9855e32745d1cc23088a36fa556cb210bea2dfc8a58bb8891f138464e848f07f524d65698935230a282629b8ef1281524d65698bcb179224d4a058e310d721a8432782ad07ba2ab47279162926b24d44edc6a313b524d649a86b7174609645044ba3a0ce1eb4534493594120964504893515230d5c7238e75074e3e7c0a48571039924d649a8bcd152231f42b88ba2941328248084289a1d20a24899d13306f540462f785f516fe40440568bb90816485e8538bc0a0232adc8088a7314422cfc7e99356a0232ee464dc40b0a0a19cc2df4a1580b6056c018843b1b7e17d41578425193528267dd89ff9d020d5435189ff022a491a198ca1501620cc24fdc3190d9523de50488f713f628c451c81b7254d39de143901086f30de484b828921d20dcc0a78e76942f152c6b7441b8b7e19cc285437985120de420d8683242d106e144909706f2285c341841a82c73f440b152518812514a912c67f0731456e278915a82df0ee40b783849cef105c48a4b93844a24da5a9c4191229175e21885d6942b031c19f8b5305e528465088a1491db2e4c9128b8a918739dc0ad42a1854223b4461523f8c9e374a91ac33b230148966658b96a43738341595213815a2c32906d3a1075947f60788a78a3f305f48188f45018a0854a1c518185e60be47069310a1c324c48c08acea08b0d5c8704b1781ce411252ac0f314a91a3e3478b16a2d703c48b5515581e24552598c0ad166147d60d281f50a3605728eed3ed0c21466603393c48e7b019c39e483f80d220fa628c0e518a140ee26493b093ff0d544ff41bb81ae06ea3dcc31b0f713ede0c9903a99a703bc6694547840a3eda29ec5470a7945ae2539312a2ab0814116514da3f647f243ac875132d25c68fd8970a28f1a648a64c9b9936308a43ac875130144ce02e8fa4a1033d14840817a84b3229c12c40a7814e44ca89fc40b081228a40b688b684b30cdc849815704b1449617c82f705e30cbc16a425984fe0bcc12c82f09cdb138482a42f1a03a09fc15990d3010a0bc40638b52884f3d5c02e84268cef1a9433b45178d0e3d5c28b92c298b3421c9074a7b8816102453d47f98ff231649314985930a28d24cac995179229145e887e3152519de33b8e6ca2030a6c1c650f582a23a02872c4e709414276142805d06f52b2630e909c9513245487244f78d0a13dc27a915493132e5c5448ac9199e2622872c91d005e45524c2cb93173626143f18a84a1c3515473a50cd897a12fc859505f850a417a4b3c967159142b630e8bdaa147090c10f4f55843a1b326d2cd051b4a30646d58d29196e256e2ac8f5489f7071c27d48a19142256a833c3d907ae4af47904ac58b062e820b1c16306e92986562828504f22982562c37306f6054c48a4a61a50a24541ba496792ce29843f18ac4a0b30d5c7238fdd9fd20e9257ac35915e918fe04c8fdc867b0cf431f42f585ea0bca82bc1b503c53fce14392749fd710641ac8ca29fbb04cc6234f9f81ae494a54cc7e315313d3e06483469e5f4bbc7c8864908e53cb606b908a9e4b0c5c8274f238aea15a278cc35d205d3b1e0ba838a9d7b24cc11288ce9d0b486474242f5a3320bd2744cc23197e063c69844df89be137406e4e7b819203641224e779cd2046a27dc4fb0add21e643c8b9e846708cc1ec426184c2184a736c7b30d0d1ace06286b29c5b04c489f4ca382ae328a709d325039935ee6758189184135e609990ac9a8f045c0e84caba156132c77b4ca3829200d263ec4f10b0642da639c36125652d0608a8390965713b48a34aef850a4f7255bc35706e60a141d38e75022e056a556d2df1b9529e60c190cc92ef2cf43f1897694bb191c5924a0588e2183a424c583161d191e74780ad210e289a322c6450c8e03723fec7fd140a1ff455b8a5c8ffb29e41d787fd144d167e83382d2815b02b42fb859e901b163c366464d88b613c40db855e8b3f2c9405682e90bda2c7a056c0ad0b3e1a7c4068a688c8342ac9c0928a8b3f31bc056881315dd02b60568e3102cb31bc59240ad955a02b43208b1d109205942a4864d164622a411291031cde44dc4b986190b3e2c8491b82b5204e449450d9085138d19360b289128c832ab4056884902ca193459189130a9229bc5a088a9165625cc7798641138d2d069cf88a9143608949284b2ba2d64762424c53710912c56737869f267e035c925464d815a059458a85f91e3202b432686a50d9a085c8804b19818e38b258ac549048508fe06480d9047d08ee11d82331c7a20240e283a896273d1c30b4b07960e2c46588847f08fa31e2588cdb1090631f2583cc7f1b8a12046d94b038ca61b3a57fc6cd23f21b2a0aac1551ce92bee48883908c6703fc042453b82aa3a020b2c579015b02b40b291fb0c6614ea57ad1ab06f1) (ReplayFast.packedGroup 6 0x35b2614c51d174530466f3844f1bb52be66088af9088a113c6ef4c119bb230a42248dd6933311f457846418062109212cd36f1abd07d687e81f504b2052c0a98e4d1d1602120fac25920de1f2412c86410d7219fc1ba940b055a07d41ee464184b215ec12c8c2d166a190484e899909c230ac2bc85c91cc210847dd837b02f60fa40948dd318223a0c4524c1183aa0f2c60888bb188233ec01e8f0103ea34f26e9c64104b215e46168fbb1cc205eca24837a8c83190414390e6985b052c9ac46478976139a320c2590af6266412c84e10af2482c82a8b250c8e19047dd4c2b8af22f262bd841e9333266412c85790af617cc20f499984b241bc2bc854d0be630ac12c8579133222fc7fd85f70bda07d47408bc914b930ae12c837b03ea3fea57ccc2b088230b2199c0ad15f10966199942904b22ffc1a080fd07b909668d682589967427404a83eb160514c686d92a307150966199853104b2147c1bd44f78b1a22ec9338e0484b30ccc12c853119664f3c84e827f050e09e43209095160613dc1f58dd31cea0dd433f93d69ba714c428f8332996714c419985190d7219fc28f8374979b1b5465948bb91a6134c45d453184b20ccc6e98bcd1f764ecc52e85f9126a15dc2708530979b374c1998287050a09e432085f9212a2c0c0188ef1179a15dc1b884e116364612778c3332852154a6e9c3331de20dec28d940a9abb390c91f48a390e6228c8da886a97e3451c60948af830a339a320c5f9054a374a12cc33304b20dec28f82591f760dcc4578bf128161a0c19985cb14ba15dca148641166a41525f8c333126b146c1bd48af866609641bd851f04b224d4a05833328522cd41b9857709c21a0c2e58fbb1ab909668d682588c8319a490c8f5907b9096612c864121fd22ae45588ae84b331bc49a9397164a31bc12c4b35966a2fc249ac3332852154c320c6ad06660f2c3208934960724545814b35a3ee2cd25e6d4310a4109661e5825912690cce1998bcd055e0cca938c09508d22a22932c4e7019e12fc3ef8a88a1ff0a1c2fc4c938b1a43fa57acd6f031a336a2efc41f084a0fac3ef80310b6a185418b85de916b390c82994270c1d0cce19983d68bbf0b340ad8e748a63280472185df1fad0cce649853106860cdc1568fbb15ea44cc1b98e4706f64ecc34192a51f4a008445a83330bf2498e2a6940aa33f4e4c37d80e118fd0cce1998341068617bc2a88a5d115a280245ace43109e185a458c647116522b6442827513863f5a446c8b1115a22d4311888c992746b41eb853120be3bc41b9868306b60d647238337254a49549298fbb212a24546498a5d0bf2498c8cf8a011c86177c30b52638a96324e7788c93281549569d989171f21494e48b861496272e8c4b988491906354416e8d8289cb139425f89c3019e2c4a91fd0530c2d467e27082750fbd46165008a5c95fb2bf442487daa2af381c5e7489788e215f2446c897111a4d5c45a4cb39b7e32cc61151479ad211246b65105a782184287fc8491ba143e618b82cc8c27184430980951e8d357e726837a9abb415452e4c119822357c2248d5ca19b0174212509b883e2e8a298d1ad0a61420624c841e9f3f3e7c69750779a7e31ac16e8d60a02316344248fd39b5633bc1bf8d7099ff414c1fd4b3d972a101c5b7453187960d9c2988b3c976325145518cff17612cf66378b3c9daf00c4010815a9d3717849fc4e6d818e035c1204417882e439a55ad00d06ae2ad2298cc6f0a61374e1aa86a90719371e1bd814f1c8e0de4a2282f30162031c9ca4b1b8bc23f1472293f8909321245934afd815a2c345988afd244e2c6a688c03b0072311a455c8ab1161337e074822e99270f5c156944106f50966298864104b12ffe826808502ae0dea5e6c2b128da0dea5d1cbff20ee44146104259a852096459ac54111a917fe6e78dc50bfe35fa36ac6d51842111c60e46d58896324a12cc6d52852154c55685cd285209646df8ba31846434c15782a9056232046a78d6f1b360a4e126827305250966a1482591c86177c2f08dc71ba617fc6c08093166a13dc34383570b3d2e8e22488651b9528262708a0090cb15dc27046d5a852154c43283d70daa2f346e585771c0d1b56a1485f9200e4c1474990950682055c2bb8feb010a39b2320ca090c821b524edcfd316451b562f78ac90c9e50a44ed8b231fa6420467883d91c9e3cec6ea843d0a5a370a320c64128161ae471886a10c9e0abc6e982a5055a308c5e48d111ade366c36a91c31b7d190632085ef0c9e50a42f783d907ae393c21e85ef055a0ac41bd851d100e426a5a1c68307f52cd634185b10b662c0e65183748c8319048084a159f26414c8d345318a622852541cba31b6922ae45688730a8622aa4c1ca83056e260a564c5f5015928565648b03142a22fc46a8939257e2e0a50ac8bf0a9a1ae4a05867f0d420dd43278a151fa6374a581cac9160623844a38cdf17312c0e45f854d0d72502c33f86a106ea193c50a8dd3166a2d0a564c3d707b2393c081824101ae085c68a8b0290cb38c44708865251642048cf8a58926f0adc4c34531926e2b245928b83216214c25e6d0cd1dad2b265928bc5228e2f3a49bc9370d72502c71893970cfe193c1ba8bcd100e374c61392651d362b245934e9b88a2112c6dc91c31b8534465e48dcb0932138249bc9371f76)) (q (ReplayFast.packedGroup 6 0x379c61784491bc101b60fa806d0182403459d906d04861e9477a87d90fd101b60fa8c6f00da407433f835704de0a8c35c888885471534137c06d203a09fc33f8b4f12ca0d6484981f50486328c1378bf50ae21ae42bb84e1116109be27b806d85462adc151826f06a601b41ba867f03ea1ae4637888880db01b40fa8c6f0b2617dc444d20b1b5249849f7459383ea31bc1218f450f5222242c985ef0c9e22fc69b8def262a234430e88d28b2721f444d889112da237a1a9c54d054707d41378c6f0486164c151835720b221a40638bff111a17dc49a42a38b2607d41378243115617dc1a9837b06ea0a141a4835b0aee22b405b817b166a0a8a49ac7a911a90d4e0a481f50b2622ac2fb826f048624d41a9817b1ba524d62c9826f12690d4e637889b11220d4c4564935825207d46378373069217dc4568571152a2e9c56b8e87127122b6637888910fa226c1cd88de9157164c446c5f70aa51d3653f8b551d0e2afa2c9c26f152222b415788ad04f20a14581826f0b260a1c0fa82430e9a1ea4444934d0bde22ac2b885771119164e4568279050a2c0c01881f5048624d428d8577193e02dc2b88592926b1d3458148ad83ea09bc637824306f60dcc342867f0b3e24d45fa88ad18222cec07f8c5d0d7217e262ed0d303ea17bc59a8c6924da25aa608cf450f512fd63418feb0b9522b635c934c911b138445d858d24ce37a22efcbd11b550cd606d8f4e84df07d4121826f203a09fc8498357169e25942ef8fa522660a24010805505ee0be416083390a9a3d143d4833514ba17bc446433584861ea444488ad08762e8c45f83350ae61382456c5ef115a482c6088c2e92cb09fc2f692348bbf09bc80e83570ae209fc5a781f506b6090c2ef817b0b1a25943d485ef24ce46041538fd3111d2d3e59d90d310ef03fc17c45df84de13de28d909284df09bc1428c5d19ae0dd427b815b022e15cc124854d169e0e9c2f7828502b600c40fa824317ea22fc2ef882510ed335e1ab891527d2415262ecb4f0bee2d3c27b826f050a09e42708c5d0bde335c48a803508760dd408b83a70bbf22fc143828504f2177c0fa8cf51a2f1ff46d44cf5855e280266bc03102b650241ba4c5d89ee1532554caaf155249442e14bf5887e432480a80db04c12d3e137828709ee07d4513920b0aaa090c15787a9055a0a9436a42a386ea19fc3428e75193e2cec15582a3018e49b497493371a862542513cf6302f513de13782af09ee17dc137828504f22c0c2da87b3144e0d5c34385ed0d55289e27b85f704de09e41428b03006207d4121857102f625924b4cf9f1819228e5a28b39234a289a445d2870c1d13de1378279050a2c0c2da80310f660a1c0fa8b4f06ae39d434384f7167603142b8886a89ef15c427b46d5a4da4ba444544f7806205ec121858d10d6035c06c8e99110a22c44b486a124ce195c21e87df0d6e228c36a84f6916300c40bd8b350aa61ea4458857709ed2d3e14281f5055e15c4018817b04862d3c2bb8c9f016e164a5a7c03102f616d412183710ae21a1c2c6868912ca25a444492671a721b0c98a49698d6e1ea24b2cb350aa621de3d48889066921be06b80c5068d21ae0e683a690d34a7c1d345939112090c0e88877189221a4435886f11763842137c26f22664ecc1bd8fa5009e07d472382431e8a153445f87a91112376c69b8cf521c20cd42b9913f11510cd62c692671bd90b661a3935c84df0dcc1bd826f1fd64eca137c37306f604647238359194615c40e881570d0619fc34281f504de4f5c23684691e8a1634851833505b2031c31c8bff0c22385c15942d9816e0b342fb855305b109be1b9837b0232391c1ac857103a2055c0fa867f215a031c06280c9059a05dc2c99055016e09bc93388771112322c6c682dd1ab109be0ab80b71c8e0b340fa824304de1ea466b86b905b3090c52e8b3518d249b44b28997284a25a2137ce47059a055c05b8f8d09c207d41218ca30ae2164c1ef85530a3a17bc14f8657087a439466b90fd1b2621fc44e826f1a2e2d3c505426f848622844a7889d05b209bc98a862317e909be1378c5d06fe05a439e50fd97a23f4c52250e5a1be2e8c42450ad83ea391c2b890ad111216349338daaa15b2ffc1bd81f504863d1428d87a8a13b10f494d8d5ca12b13845d14d5f98c2408c5f448cb91be232c44d88d9117a41cc43e49a39346357c470506b978a419e8118bbca0ab1a0c7ac8914a07b2ef4815cc610b8a40f4811840d171535166308bfc96c32efc5c2940716c106c61ab83a5074e0b248188d4503613fee7fd937e8fcf1f9c4294df9859a44126afcb71173237e44a3453d8a7a357a5d5c58d17553fee2da86131c8a195a7acc4690c29185e2da86169e03186c8564ef197062d7c5de940717893abe81188d89ba70abc3d44baba7d637425c3cb8720d62eaa6afcbaf20d62e3a5fecbfd17cd34f65628bc6967f268c5f98aa514b21f8c5fb4b3ba09a0214027837a96672ccc59d8e95167d338e5878b01163a489c5784a999d5e338a4cdca99133533ee51f8a8d1772263c8158bbe95332a645264b5796f6101c5ab497b8812102c4bd4b7596ea485a5a4c40908162d225bac8072162419a54ccbe515322f723f2cb750fca2492620c08f012a030406790e497fb24fc5d68a9b17fa293a5d8cbb114ad30b66758da706fe) (ReplayFast.packedGroup 6 0x9fc2848573261e029c0fa85f70d0649c47ac92650fbe0b0430c85ef112e4df470683fd1eb603642658f9d115a23dc6d4896da77236aa3f2c7e5150122b60d382b3063623dc4b69011115a429c50f496d92ce197c5e849679862378c2248de891ef253c85388a091630d4c13f8509281607d4036835304fe4c3c8498129203a14242fb88b10bde1f8c20f83590a6e069c0cd88f7087a036c064853505aa0bda48ecc331bba113c6f548f78c9e138457c89db1bca33dc580852b0a0d22c6036905f06a609fc987850918aa2a242f78883883e220a44bc6830d0a18347e586569107407434186850afa11c4407ccff0c1d1f8e4a787f90ffa4c8445045e5a6ee0bca284c3530bca07d4036857304fe4c3c849812914ba1424637866d8a96482c2c693eb1bd914264a787f9073a14222f2c06d06a609fc987901d06b207d482f85e518de0cc4626841f0fc629722f2c35304fe179419d896105f217b4767921a8bcb01b482f835318aa2a2413f930f0bc9058e9be80d90996058c2b745e5a03a1a0c2be84710c1e1a1413f841f20760fea2cfc80f0d15151663085c50b822ccc205859b1715106e54d8be315ba2f9c92c8bd8873b31342a287f886a70e742fb839d0bea0d4c20d899b0bde193c48e88f688370d4c1ce81f50bde193c20d87fd13b6167c13288b08b3f0dcc4b98d5b0d0a19fc2cf8b2323ce363a20dc5e503ea0e7444183530bde106c13285730cd9106e1bd837302520d242b988970816106a48ed2a119f523de1b986850cfe167c67d48ed9092276c6f8466da04622843368b7d21622faa44bc98511ee26244b389ad11d9220e1ce85f506a6220c13292a10bee17bc3278897115522c66308b32912f1704811859d1781220e1ce85f50bca107c1a981f500da0dec1b9814f0d0a19fc05b859f0bee17bc32784f7112e220c455ccfb1335220e2708882912f193c4ed89731ab6363c16e8c8c910726545a48897190e429c6ec90af08fe2da227bc4f70ff90d4e1ce85e500da0d4c27c85f7082d21d633d888a89f30dec1b9814f0d0a19fc34188b086a70e7403685f70bde0d4c4418279050a24740498029019a3fea1a9c39d10ea17bc1a985f50bca107c01985b5213a22ac27c8265073a17dc27085ef0bea179420f81f512da33d4456496d8cda250e2e2902316d922ae1ce88752815225e78f8b49214e2d6243ac353073a17d42f2841f00da07d443a888304f20a148d1891d0052032c0678595086e4e2c2f785f7115521d61ce806d06a617d42f2841f03ea00cc01880210b6a21d405b88970bde427445584f988e213e41fd48ab84ca13840e888ab12ca22b64248b31143a39e455748ab89c219b45938af92046069c0d48c49128519b62e0866d1159225e1a98021073a17d42f288750b6a01b429b837b06e604a4342867f1452225c2f78bb7170e3a545df48978bea17bc45585bf112e2d845b648978b7e20e474a8b7d212223c21a9c5e5073a17d40fa87fd129e17bc1a9488386f60dcc0a2814f0d060d649bf803490eb16d4019889711151a2e5ca908f16dd0e761ce828704ca07d42f28a5d0d16313443a88830ae62ec45fe91391705220e1ce827910ea0b4c34581f5189a17941438a5d083e25b49058ddb1106362a4c1ca2512ef408c4078be890eb1a2c43a839d050a09e4036897724e2222c2da8853123925de34585e510ea0e74142828704f2099403689770b3216d448e85c110b91a2e43a85ed0d161794a334977850a09e4445937f112e2a224b2c2af15f121d60fa839d050e29742f2827904ca31bc6268875167e0b4c4b285731a8a2ec24b2c41f09c2381c6ec8d8911072cf45128a91130521d60fa8c6f189a0e741438a5d0bca01b420b841f0fc713848ab8dd90b2728945de4417850a0a1c13c9271082e1a0c33d85b506ea220c620891c882f185487c860e873b0e741b983590d0619fc1a4868500da0dec0a7812903ea179420b85f314ba25dc6268a7705a6164c55b8573176225942848875241e49bc3f18a94956f107c05b8a911aaa321c6ed8ab71b0d2a46203840b16c929de0fa8c4d14ba053c0a2888b116228a448b8bfd144a482c6ed4a258812102c5a849778bda1a2c62c86ae882f0e741b983590d0619fc1a4868500da0dec0a781450bca07d46378c4d1522234459f82d312ee2ae42b985e9082e2ec45f6864f123a363c3e582b70fd925de5128b4512ee29da548c1f5189a29745488b3f05a6164c55c8573176242c45fe4ab989c202dc7038d571bce32246c48ab785ba21d2548c1f514ba31344588a29083e138405b8bfd22ae355c6f38c891bb221d416f866110710e761b9806d06f6053c09485e50a6e06941ce47db8fc62f7a1cec6830cfe0d2434281f51fde31341ce88b115210e760fa8c4d016e0e743ed8a2915233a0c2c947dba7d6163464587db1a7207644a44a29a7ae02542388a8892db17942a5496595360e6c4ce45938b26261a1cec39d152924be7038b2491a34ecc48b93d6916349c49eb45e583ea01b40a8930f06ea19fc6378e8d189a15dc2b891a30bca4fac2c68d13198e322c0ed894922fe24ba456c6c30b82166c56248ab8ce6166c2838b7c9113089456b47d98d024dfc3d947a598de31323a6c9db1b59164e5ca839b150d13de4a783539142166c2df912b081629ec51483af15710a8e3a6892284df))) (q (q (ReplayFast.packedGroup 6 0x17d4615821f004a01c41fd85090bea138412c81f50af2133480e837305e209941578a010ffa0fe2266c68516850bc60128071043e0fec28485790bea13840fa803305a615d427b81b109f62be20d8c4e113b613346f58ddd1b1e0bc40d891c108fa4d0c4b7450983ea31bc62685f917da15e47f98555241637ba1fdc5ef0b6217a41fd44cd8ffa151212cc4e100e209642f7802507d615e410f81f5099a09fc8ea8b4f117e153450087fd13b637ba266c4e100e209642f785f5004a0fac2bc8455043e00cc0fa82d3099a14242a28af9055e0dec93a85c11e8a058a2a2c9db05e206c47538ddd081a2bda284c0250af207d444e87fd14020ac41578c570b8231a2266c2590bea087c01984e10bde00941f5857903ea15d423b84f709f6036c0648af905b209941fcc545036109661f583f9004a01c410f81f518de3134270825917da37946f58ddd08822c9210fc0710b6a087c30743fb9856096210fc3fb0bde0fac1a98471099a087c157940a843f1384012857903ea28043fe85090b82099410f45c1a4ea22fa284ca010b1a21246f644cd804a15e426684fb804a0abc36d44cd87d60d4c1fd853709c217bc012857908e207d427b8af915f90fee01283eb06a601c42fc83eb0b6a096627085790bd2297412c91830bc649d415485551401096633f83730a9609621fbc27f23aa48d2038c07107ee13242f7843c87ef00942bc81f518de31342ba866c86a70a1c9d940a7812a0fc4530407f95362f9c52787db133901c6038857b004901c603885f700e217d4053802500fe417c80f86850d060d641ad8579083e0fec4ae8e450126033430a865480ff01c42fa8025185601c42fa85ef02ee2cec32784e103ea029c30c80250af201fc3e48373140209943fe81b106a6477c4a14177818e032432b407f8d0a1a0c0bb407183ea0094038807f18de313493a8ff314ba30ac284425989c230ac12c426f8b8a106a0bbc3fb26fe298203fc02500e249d47f98c2b09f501c603f901d04fe0d6403889610c7a48d2038c07f04fe0fdc0128b4f03ea15e4769817709c2345c20f826f0bd201c20bbd0e9099901fe01283f702ee01fa1bcc5b5111505de2bc86630be6482c20f8a5d1402096459d837b06e6031c06281470d0a19fc99b817706f1123e189834680ff07d401283f70af2029c90584e11a2e123c1578b3b06f60dcc06080c700fe4adc0a386850d060d6453082cd24a60fea247c1f50f4a09ba1fbd43f0049029e01280a7203e19fc2e086b90b82029c29b80251fe617dc93a809514c20fac2bc83f70c1217bc157864f08e2177c2478ce28bbf13840fa8ba30ff9170601280a724ea052c7f9809514c20fac26285c104b2138c79b80830365170601285790a951426331896489f7138452e8467855e2e8a053c0a7004a02545308033274e25842339092899b282452e446784fe44bc0fc82f684b333d452e40a7804a02545308021014e47e4019825907d615e40fa88bf1a2e0de60b1866309c1096630682d282c707d450090d304b20ac415482af24da4ba46348950814f1f24012406d97362e445cb402586f2058c012900d00da41140198e47114e0d5c82f84cd01ae4ac427d8467014e4162266c03106ae15cc4354467804a01b473984670d6e152a233c025201a01b482288a702c60de473983571cea3a647ab84a10a9617dc442437982c60094806806d208a00c4453835720be49c4233905901ae21aa10fc2f106f206c65948b2d166228746658aae82c7058c2fb8025201a01b4822835702c617b48e38e7303ea39d47238265055e06c43558fc4836304a410f841f0a9606c4500421f899a228c10f920f163a421c8118b36899b2c1458591a51431087e7fe8b2f132614320d8ce852432034a0b1c06d004a058c10f81b086f30de42e2421f83ea391c8e3900d208a0d5c157821f1f8a1adc21e839d81920364a28421f89c239cc20f8e750252391c132821f14020bc41a986730a162c741bcd023081a23c21a9caa90b822ca45968b3119962872178cb051612484c5558ccb1431087e7398e75025214dc74184e1083e2e8c58041b182c601b401291c71ce6417c7238265201a4114018835703621aac9278c6f207906c6739857c82c717bc012900d00da41148e3905f006200cc7238e7306ae107c270854b14ba0abc58d8a00814f0abc0d8402580da417c1a9901d04fe424c3428683261e04a401285f30bd2425c87485f506f2179454483fd07d60fa470681631ffe4df40538619097e032406c84cb1a8e14d417c8f9d056207d4038896d03ea01c410f850d16163a5c586421f92ce143410f8d0519e633a42ac843116ed087e51885831471058e82f827f06f2179480e83590cfe1a141788dc6814f058c7ff4071989a1ff41ce9208804b01b41a9827f261e07d428485f71162029c44b88ad0c9e00943f1874d03ea424c3f1864f00e22c844038dac80e3193c0fa8def00e2068c0cc82b105524ba49368a1080e3514406c8885087a09ba012c353203a14242fb8897115a193c036905f11623154544909304fe15cc6a3930f014e07d40d281a70336163410f87e311da1f8c32786830d0a00940388c9d123a177c3f284cd1b411f967808bb8899b102c3f24025891e0fac24c849f099a0092247c48f15f122b62f78508912f01b482f8353116231545449093203a) (ReplayFast.packedGroup 6 0x18045e5463f8252250443e89451195185e0fa8c6f02521eac1438bf511aa407456b894510f914f6015853d247607d463789411da623544b092bf12e514f6015853d0bea17dc7188a15015a13841bd82af0b2f14645d1453da12607d41218c6f12821f9480388cb12c2201c1fc809906f6468c62f446d942a119c1bd415b854a5052038c12918de17d44af920b10a100ae236802b06b601c40ad804f06aa05ec63781f5048648ec2a7893488db424c038802b06aa0dec91d846c84b30d4c79783eb1f2101c62b880711c62146c12c4511818a0324406425983ea01c4121802b06b20d5433f85f5015a17dc2708a1506b605ec849859706f60a141578c9f11762e8c65984230c2e186432e88d280e300ac038837104b207d463783551239096603881f518de00ac1aa863e80e331bc01583590cfe424c2cb807106f607be132906a80e3226c797402b80e248ec038825900564074112837303de0a941248ee6844b407463781f50ff608941b9824904863b4c2a788d5100e250c3d483230556349a12cc28706a64b241bb40718ae200ae1ba812900563b5c49b923b18de2ef429e9245204500ae1ba814902ae3a4c28886a7113a225ca0a93e10056024c06080cb04b20aa40568eef00e114461ba81570292236c718869f0a221a1c7a380cb2495236e1ba901d03ea31bc31fc12910fa1b444a288d4844b0894470446da3460a1c13281f518de11b431f8bcf12ca236a31dc3d10c764aaa46dceaf11b518fe31f889e8d171a2c05648519d062de45ca8b5110a22e3a4bdc3f9231625ce51b8e71150d25be5018a4f12ae28f48398a5692db28dc5ca8987199e2a1a45ec8bd211e231246cc8bd11b62314a0388d892cf27ec14f47e58fca255a4a2c2a312c2201c85a466d8c7e0fe44b0880718ca329404c866c87f30fe453f4941921a2afc5338acd0c9a2b9a2a1c8e7128a25042a1893e844b251c11289a28c7f25ac4868abf0c7e2b1a4b2c63b044a258647d8e711209257e5f98b71128e2ecc3268aa48d17029c854912b0b3a2fa21fdc68b0b3a42bc7cc860112462d446bc83fa92bb38f4366495182f63b4c82d47e38fc62b720f2c1e5100e235248ecad7152a4d4452346d1923a25aa355c6d10d55250e4be89a1130e501c4ce46aba0921aac1e84937a5860d4a44dc41906a5224655288e115d239c452c4597859a035c06d864b0b2d1b46448863a8b2f165c3684891900e22423fdc89b15b918ee1e8910312be0ebc4ab426386a6098c961921f07d618ea3d5c7bd0f561fb43fd8e87106924764868abf0f4a42d243ec96b12be21f44738e871319226e5718abf280e2b1a448c89b075e2242355c6ab10f923de046922091e322ec45448b1810a2e8a43ac03d276d19ae48b863b859a192c7ff4613806a11c451145618c26024c7a38a05006911b60f78279004a0de69f0866b0cf60de423688b125d907be01286350c7607bc9768fb10cf6158436441ef8c6a07bc82780c724fa3ce2335c63510ea4f84335867b254a4bb2476c0250c6a07bc0fa8533203e152c9f0867b25da413c06b8f39055e449c06948b1a09e035c2c78f3890eb4f849fb8874915b4e8c06e48ab81964dfc0bc92ac91470a941c6489d8d4e0a641c646159e8e1854343803309f918567a38035217a183c30a864b0599225e3538f470d0e0e3414b87b291170a3c444c59b0ba921fe31191d88bc7009435286430b5e431c43f8a610bc60fc4a0b487f9c2e4d4a435d1f70d690db635286431fae390c1b648698b6a1a943218fc5054a45b2403c22512711ffe54a8a471c1e2b5a3f2c95f1ce221f23f1c8d9149e39c454d47db97be2d945ec8be71aee2eb23a6c3a70e9a4fca3d2c89f111224323a6c0d7059e0e9236dc2b523fd1b5615a860284c716a413192548d5f2e544c38a87146e333c56346ab844a239a336c133130d1956a138d5c8c7b036c14f45df820e1ffc1a345c1a2ae164c6fb45458ae2499a284c311068d13ee94080d289ef10745a944e589ca0f041dd8a5e89cb27e41da8a0687f71abc53f88bd157e0fe67388a2e856f2a6c15b899c87ef39ec8b143f590fe1ff462588a0873705fc0d542d992b2234404082b2814f029c53f42599f8a391491541e78eea1caa0b1c48f05b20c64159407f8b2636d2038c4e517450096038802506ae39d480f8e4702aa07d415682af054a153445f8869074e079c3d486d480e3009403f8a6103ea15e42ba857b18aa024c00d802900e2184c63788530bea033c06084e3084217dc2f784f7087e058a053cabf145e25f46678b6e80ff00942bd8025014e0b4c03882590be617dc52e85ed18de15e403f8a2505e3429c8578be884b3008401880330fbe0de4309846d04b10b4e2f683f684b30b3495280c709c619aa10fd25b1e7906c65ca8937150d01b6036915322b1058e03880250b1a23b42bc8af9055e0dec93a8f450a9a22fc0b140a7804a15ec0128071043e029c2bc825905e214240d891d504fe15e493141b1804a01c410f80a70af20964178803305a606c401280710a1217d42bc940b04ca40ac45541b1804a01c410f80a707d215e412c81f505e214242fa803305a61adc7e28575069213dc0d8857911562dd42058a7b081225ec1cd8b4c85e30fd4307425983ea17bc2f484e12416152c52e8c6f189a455c6f3421f843e01c401283fb0a12)) (q (ReplayFast.packedGroup 6 0x448c12c42638056098c80f86830cfe1a1482f814b24ea06c403f8c6f044a0abc2ba93d70a2239bc04a92010166192c11892a884c706c403f8c6f04b348ec11241b180fe00ac63781f50bea4c147f98ed30aa622442708b251c0e372a0a2c6a31145029e1528fba80ff15e4015c1b10056391c1ab901d014e39d412c802502520a1c1328c6f236240b403f40a783620964012802b1c8e0a1480680a71cea0d5c13186a3249e05144ff4259836200ac723828704b2098e0d88c6f0056391c1438ef0836315c4053c02b06ae39d40538263004a1a8c0d88e47051239f20d8c2630056391c0538e7504f20a141ab901d0e9a06c401286a3054a0922131c02b1cea391c13c828506ae40743a680a703620a1c12cc5f7142a0abc20f9095015906c61ab900d02921ecc7a3868723921a7c01240a78afa31bc0158357203a07d473a81291ce6090c46a80a70056391c1ab901d1cea07d463782871ce62354121851b283e289c6e9407f80fe419c7cc40a78b1a4fac36888071a6501fe1988b65127e0b944ce402b8056009403f826305b215c41a981b080ff00ac63780251de60ddc03f930504de096413283fb2416167c053426f86ee0b640a28c6f00560094779826300fe4c1457781f504b2099413c826f0ac2186431c904f0c26204c430885d207e0e46218938480ff00ac0a8807e86ef31bc1c8920b0aa20ddc20f83fb05b204a476b843b1bea143420dcb8f08622c2a1c8c57104c50dde015930500490926012835504920e42144c19b248d098e015802504c61a8c1aa838d054a0962131c02b083609641438c6f04c61f6c132828906ed106e63782630056009477982d9269204a40fa815104b20a1c46593eb0b1a090c36888071272319c5e989970132446c3619269157d0fee2c9945a86ef25dc3ed435393fe0a9435183550722066c73e426384c615f2137c26f1f32408c20d426398de00ac0128ef306aa0b640a88157029207d44558f4704c61a8c344934902524fac2c6824317a62354368880718ce265c3618939076a026453f42d9805601fa131c38d0d0e0a5c3ec4259805606c67dd802482b70a5c14c8df880ff3a040124071930602b2015c02b00e201fc71881a7142a17d40568151083e17dc84a407f82b600ac038814f00fe09fc80e8359244a179203fc02b00e205440d88c6f2416152c2f980ad083e01fa0d8cc6f02b600ac03881510252482c112828721ce058e1fe850d172a2e3c0d891ff1731056e0158071028a05440a7815b203a0d6462a803502c617d44414163805601c4637815b04fe053c2f282b51de607d43ff415b82b617d40568e310bee00ac2708a1500e2054420f81a71745056e015807102c60964353930506aa05140a8814f18de056c9278fba84b300ac038815104b200ac038814502a2053c6378225050e16a41a98937243e0fb44ac88d10cfe098a0b1c02b00e205446378145029e058c16c83550d4e056c30a43318b8619cc2cd850b171d0b660158071029e05440a281630bf2096629988ed06e5058e1a98259243e19aa038ce8100e1029e5b2893f133a0adc172407180e2058c8038571014e38c4056853706f609948158b571cc62dea151c2a315b90ade15b8bde814f01c40b190070ae231bc84981f515ae029c4b6837b04ca0a8c206897685470cc4527416380e207d48498c6f02c617dc2f982a305b225044b684ed1326519216ccb6517be2a6c49f864d1759058e03881f5212600ac63782a3200e0fec718869f142a480c20f80ad09c2144429b8e6f0c320b643d88467212607d41bb8359099a058c040891487f725044af896d0a86029c4b78331081a429c54f933b175d0cc65ef8a9b199e2672151c07103ea424c0158c6f25d60cc4151868b17790a8e14389c880e33a04038415b9056218440e940710b901c6151815b015a01c420f85f709c211b21fcc4d3123d0b6616c83f91072326c8538b8c87f3326c1c7d1d913010b665dd91d9131d0a8e637807102b62ef41bd82650b8a0a268118f98844b107c056920b0a9613842e0415b80e2424c01581f50bea0a1c2d485f306a6402490f8e610d0a19fc2a582d90a120ac408181b280e30dd4299802b25d617e41a9937b09ee4022015c0710ae248ec0ad802b00e20a241aa86a70ae208942f988c3003a0e3a112c07105120d54353815b0ae2153c76981f518de04a4779934911aa090c5b18225050e1b444038d2318ca346c16e899682b7056c144c07109fa0a8c0158c6f03ea14f4769854f05120fe413f92348513153c7698c6f03ea22441fc828911b20fec3f143f9848604a49a488d50da21f944b083f9100e27b229ec57100e10a8e03882a309fb1efc71842a383ea424c0388c6f048615c4769854f200e1f8c45e866d0ede02dc00e895080e301c41aa82a309fa17d42fb8e31142a505427082a9015a30a42a644fd854604a403886a700560d54637853d23563b5c27e86870b7217cc7698851179d14f603882a306aa05241c7c6a7071e3c0c366433190c61ef43f687cb103a1fac41a42a380e2056e1aa815b200501c6015853d054648ec0948c6f03ea3b4c03882f18fc62b5c4bd88bc80e317cc03842a38a7a00ac0ab82a30bea17dc718869f142a1384056851d0a2222c2151c157025207d463786170fc618fc13f901d06b20cc446a889105460bc46af85bd178a) (q (ReplayFast.packedGroup 6 0x17ec2b886110d064ab49e98f352176037c16183050b63499c716887a860b36746c187411aa10b0e65b8cad192e0e5c3a1424985860922128c251060a33522cfc681228a1eca2c9c92921a113f6637928b0aea13f22c5c70910e515862d48561276515f613293b28ac3487c6fc455584b20f622a1c62317c114f64c3813b11cd096612c84f88a7706dc7764533a452273228ad20b0aaa1452284cef70a123a2c038451587f63332288c35d235d13de8558cab1c7a13dc2c7423384664d8c27c42618cae098423980330b6a37e2284c58b215513f62c693eb09c211b459a85531c0913e692e920689ef4f5492f44eb89c2107c2a583fb241611b46fb44cd8d4e443a247c177091d11b64978bce88cf42bc2e290a713ce09b44cf446580b60a3220bc46504c108de14d86a907aa507411b938e87570d7c14b838c80fb3c4c03e438f80a610921bdc46900690de677e923286ef37f415693e286e703cc0758c2085970b2c48c436d858a4f8c17280ab12e10d6e1a48fec85970b2c4b843538ee63d9a178c36305e105260a491248663155c71043278b36456a170c26d05c10bc62db941285470dfc15142498b660922172c5b51eb108ee265823a84af001412b42d9808e4662169c0f11c4d0ade06d88fc85470c2c39f429d858a4de4010857123a64f247e7847285130c0c7b2428796922d5a142c0e71df1052602a814884ff13b496c42798236435212cc215071506ce2a581b284930d7c14e4235846e3c0c1c5422591e2372a0f2c3d9156607ac8c74145846a08f40a241b1858a47720b1d3711f5d055e18083cd064d05563fe84311141054e9bc805927c500660d98019035d053e126827301a905262f28535018e0b520a3cb510132261a0a2d37b00e104ce25f84bd0d9d01fe1fd8db480e3192c32480dc805713846e5402588aa3e42002c02b000a466c01585ef004a01fc03840a793262e0a03fc02b0d4a00141ab900d114e411480f905f1c8e39d401985b110d22ad43a6407180e204a46378147005600148068357004a01c40ab81490cee14541d540719cea001601585ef0056029c038802b000a31bc2f485ed0ae60892038c571000b00ac0538c6f00e20554740800480e301c487a800580e231bc01581f5000a06c48ea85e31fe649d413282a30d5e412c52e40058af201c40a8813300fe2974637802b18da15dc4af84e11c0e0012099d09306da00aa038c02b00e2029e01283550d524402038c02b029e07d4637802b18da04cc038885314c2054c0538279028e04a41bd8287028a1f8a0a9c02b18de17a432187df02a501c60fa8c6f0266090c0388146826700ac099814f86aa0a6ca0a4133805631b42bc81f518de053c0998ad7212604a480e835904fe31bc892809703ca2584438414f98de00ac0fa836d04fe24720a2d0b1015904ce0998ad6814f2a8c46f8ae71ce2295a03fc5e90057058c03f83571c8e05140b1807f1c8e0d5c80e802524623f740b1807f1cea009471885370bea02b434f85f702520d5c80e900d005607d42bb854d208a16d43ef86870c3213ac05382b70a0e2b0a053c50716f60e3c51a8259171901fe015857b00fe058c3518355014e0e3203fc07f02c600ac01285f70ae62c5203fc07f051200ac0a78ef302c617dc14286a3014e0922144c02b029e3bcc0b185f71c6201fc14442b795a21a641c8414f8056058c0fa80250bee38c434f8a150a6e0adc13f901d18aa15dc849835906b615347378129029e069c4b392710c32415401a82b3099a0ad418d83fd05a6197c56a42d39cde186432f850d146a383c54242b782c6009471885f7005615dc144c54d050b105c27c42598d360e420f7c5731755058e0b1825906ae31bc0f78372828f3b4c0a34259805615ec12c4279958e25cc462425980fe31bc12c815582520552137c4311165098e2188ce684b33a040158573036331bc0fa8a9512722b5c5d381b7252a291a0b1d007025200ac2bb8c6f02ab482c0a3ce83170501c609480711da6153c46a8973100e50844b0413391aa18ec3558b9280ff15dc0154071921a227c0998ac6805701c41ab8e4700fe00ac0a28024805701fc01580711c8e0a1c1ab901f02aa31bc2fb825880ff00ac0388e4718de0a1c0aa8ef080e301c401283551f7605140158c6f028e01c40128ef3260a448c29d8fbb04ca4a840d84071805601c4849901d06b209fc0a381f9224901c60158c6f00e217d42fb857904de01fa0a5c0c1010901fe03885f50056051c61585790aea480c34f8e310a9a2854288901f24ea052c82f80b306b20d6c26682af255239144ae4071805601fc7dd826518de14ec740814706aa1a9c5b19305084e448c1fd920b0aaa364403882b680ff058c143826518de051c0fa807f24160fec2cf82a282c731bc015927706f604a493a81f51da60bc42f981f518de00ac93a889124ee153c1bd8ed3028e04a42708b2502c6455c6fb865d167a186c5e241b1883e482c1fd85511b2225dc15b4153883e02b4270920b0aaa17020a3c02b18de01fc0d880251de60d5498291231d023eec0948153028e099413c88ab1e8e098c2fb8ed31d062e3c8118b8884c7107c270854d213a33d40a28b24836300ac0d88ca10aea298401982630a660de41b942639de60b4a0d8c07f005631bc0d8826323aa0962131c1b100fe00ac637826304df) (ReplayFast.packedGroup 6 0x52e00d814a8b831ac4747868d167116e695789bc8b6f043488545b39a2201da2d8d3011271162e2e884b51d4914ce034808d095a1bfa27ec2ff1a0113ce60f84e9984a1564605446584a6001414642b79f220adc827441b84da00144db43f9890638a47b540e581ca4fc21e1c4a508fa3c2a1d6c44128050e6601f8077259e03a4690438996ce28b41dd8aba8587085c89b42a1a4b605dc7e38656852f33144ee8193030e301a14ac01d0c8108d692d916283a3031c7d540eb887a10ec064939881a3018c0348c1c816f12dc25a8dc080ff21ac015c1ef016e02b403f85ed0bde154c59a802b01a215ec01540d1848634c42bb90e119362e0a03fc0b70d4e0eac056807f099a07bc06880eb03a2154c59a85f91ade196403383611b7e08d48698825009e393404280ff1902372c6988d9b1932129c14a839918a2360211ac6a706c22cd42a980ad150615e466e41d19c62146c2a640eb8d4e0a841378a1500b6013c02e82b3174609d473740d1816e1a9c0f781d11c622cd465f83611b7e03442bc80ea83a3154c03f86a7046a44da05bc0b703a217bc59a8bab0bda17bc2b9802a83a302dc0f781d1052e2cd4150857517550a5e05b8e7c84df24a40ac89111681074673e8b35052d02de2a985ef0f9202dc2a986a300fe07bc0e88e57009e24a457d41d1a1a60744130c2b1055e0be20e8c5530bee154c351910f0a9a15c41c5854d0aee138428c858d0486434c2a992a3080613e406b80d90cae0984161852f24f20fe44908477162102de2a6857903de01fc2a981d10bee1a8c2a682430ae202dc771892904de0e2413b8e5b16810e262a6858d056615dc27083ad174621242d990df1c46036478b426f8d460eac2fb8465056621bc27c40b780fe154c0e8854d0ae202da0e8c43d01b213e205bc1ef0aa617dc2a6857703a101fe637829b03de02dc2fb8553166a09bc35383611b7e03442bc857b00fd0d867c990530d910a8659a855301a224a421d8dbe852f2eac2b88cbf0aea221a137c2a9016e17dc0f78b350aa62eac14d857504dd01fe20f807e81d703ac20d426f8aa62cd412193ef01a234c46df87a5052a3e4c829843b071249ec49483c3079d03ae299843113e1034659a8553048634c43d2880704de3af205bc29b0bf202dc07580ad1c6228542a682a901a203ac14d85f91c6208962bb854c81d707bc14d85f901d6089435187dc844b0a9415382a90536090c112815d125210ec8e78a5109c22e8c2c682c310920a746128d331b6e37346e08d9d1a8e018c074803f00f2129c68786e31b56022466942258486138414b854d117e3a24112429784860a5c21d83890ae2327c1d642978ae2074612184e10b1a0eb40e88849184a330412cc18f1a6503ae15382a5286a512c0f782a7054a50d412182a905ae0a6c2bb854d117e4fbc6988cbf1d12353c6118d9b10da0a8402380eb00ea1bac74a41d18b1a210c2d88e77184902de05b829b0bf238c40e8854c816f0a6c2fc86a3016e48e20e8c29b055217e405b80ad1c6228542bb80d189c2165a05bc0b70af213cc14d85f90d461a149fa84f5054a0a9c1548299052e07bc2bb84fd059a034205bc1d10af215dc14d85f90d460d749fa91c9054a0a9c154829703de090c2c584e90c9e16e49fd82590042327c05b83608b1707bc2bb829b0bf24724351835d27ea0a9415382a90b6a15c427ec24309c216341d684fd174621246128d9d1aa234cc86f8dcd00c603ac01e8079262a4a8c76e86950d7e343c9398dab01124e7227ec3ad04860d748e78c9f25460e9a1d6c58d09c223c49338dcc84b30d7495183ac846712fc32b41d18aee15e414c8297059a0a6c2fc86a3054a0a9c15481ef09fa08cc2b8824309c2163416180d103a2405421e843b23860e2406c892927ce25a412c83cd1b4913f60f78299052e0b3414d82a5055219542b880d086c31384478858b1b321ee463f40d189c2163406889292692473c58940d18b1a090c27080d1174621246128cc11a6637340c788f081a3090c1fe9325213e0744201836101a2244a1b0d0e1214e24ca119c3611cd507be637823309fa15442fa8553166a17cc0f7802a8aa31a9c11a90aa89fb16dc11985f50b821544905815d251617cc27e8c6f053617d45d58aad26d216a40ad402b88da00aa2dbc2330bea17042a8920b197e1ad42fa920b0aa20a6c14c8297110e4a2c2f985b7155a4da42d48df909fb45dc27e45c1846617d42a98b350ae24a2c2decc6f175516de2c68dd124ce21ec09b926b170916ce6b88d511baa37047688db687bb1e541ee4259839e09622aacc6f27d50f0e6768c2306fa4ae465f8651021a3ac2119d28b04650c16017801d051908de6b484b31ae108ce1198553166a08da14ac20103fe33b49518d0c846f4f4414d8d6f0d520eac8cd85cd07960df46d4941d046e0a549518337254a1cec68683c31b01094603382508587163432789db1092375212cc58d193e499c6128d331a1e3d74660423384660ac4154825907a908ce2d985550a2208cc7f28e7d0a9a17dc2f783cb1c2e0a9415382c307aa193c2bb8e4f1e76458c68e843d0ae231d4182884917460ff42338878860b1e1418245b38aaa08cc73e854d054e0f5472782c30aee15c423b42c38bee0a642f78233054e0f54727865722c63cec15285111fca385c73e854d0796)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b2007c0591ad603dc68f80f91ac603d415c8d6d001e177417685c908c9177660988751a7d003e0468069057235b425486150dc5000e07b8d1f040a03e46b18069057235b4254868101be000c26a84db14aa11ec32c8d730bba358417e93f1001e1db430b45dd9696200c2ee90bc801f03e46b1806901be032400783e10dfa359c76a80590ca1185e34082b91ada03e46b18a551ae612a406f84d508f6182426d865901ee347c10280f51826032406287910a5a173466d880302ee358435d91ef0ebe16242ab929708e61a1c01886a702fd000e07b8d1f01ea304c03482b91ada12a434080df0efa000c07c86118da2358a03cc2b91ada35c435886111ad60fc403c8c6b01ea03e46098d6306060bf430b8d731ac21e045a58edd092a1b2203ccd710d6218446b583f100f2304c07f8d6306060bf46b98d61169618342b98e5880f318446b580bd0d02037c3758d630206347c03c8ca9031e077437392cc8dd71a0430b87810d5f3b749194079857235b4254868101be032435786ed0eb601e2357c0730d02031437592cc8c230ae46b684a90d02031435787810efe3b7437886d11ac603e408180ff18d6347c609847f195e184496646eb83023c5ca0746d186023592364d3bf1acd1abe34082b91ada037c26a847f08fa31ac6b380f91ac60c0c35746b1857235b46b88681001a31ac07a80f901ee304c6b186b114aa185c6b98d6b27560f0c6b346b19826018c68f82b91ada12a434080df0efa000e00189070302503c346d2a31a05000e03187810efa3b742a3800300ed185e34082b91ada295430b400d857235b46b884a90d02037c0648087001a336c032820f0f1a1df403cc4d509061a32006c2b91ada35c4254868101be032406380c1001a347c07e93731826358c01c80791eda1bb4241875b1ace2954357d3ab1ae51aae6098039057235b4254868126b5003604382b91ada35c42548681018e1aac3b9854700c600040068c1301fe358c7218d6b08fe0a1423182d705be0b6c2fd8d3f1fd23582355c681057235b406f877d09aa11fc354ce431ad51a0615c8d6d01921a046b7844d088e359c7bc8d688d1732a40138d6a8d031a049de8681019235cc345868d9ef2359a345c2b91ada12ac06f844f182603fc07a8d6318d6196c241906509691a0615c8d6d17e235a422080c31acd19de37e866d83fe0804335cd0321b2336a061c0ff1ac601a415c8d6d094e03f468f80f518d6021c06186150ddd19560d08cda8ca30fac5a58475084635842fd85c9206634fa061c053096a11ec23f8d6b07d6030c210851d195112d687782af1a7d030e2f180c30b9234fa15cc0fb020231ac60984b505723eba326c4651ac11926228844b1ace4eac6b44641879a3592013c1d503b2340c08b80268c2f2b7c6b942b9857235cc0828d1f0c7e4ef430b463f8406359230bcd690dd21cbc25a81011826018c0828d1f01f631ac0838d6301be185c25682371ad637cc6b28d03079a3ee230bc6e3010e18522f2c19b1e2d12d60808c13020a347c06286168573040460980fb18d600e40828d1f01be17943208d710572426425a80770c270604a07818f1e0e32a225ac2b91ad212d43208d71020e358c18181011826018c07d8c6b010e041468f80df0dc6184c3c681ff1a050ae63208d710bca359c0838d6306060404609806301f631ac01c81051a3e18fc7218d6b0962120415c8d030c263eba320c5e5020e358c18181011826018c07d8c6b0072021c0828d1f01be031425b82050e4a3b7431d90991d7e18fe0808105019203140c08f9b281d18ee6098d1f0c734b3430bc181281e18060c786008c271b8c0838d630202304c03180fb18d6021c0828d1f0c2618566698d648c2712c46b5856b1ca517967c08d69096a041c6b183030202304c03180fb18d600e404381051a3e037c06285e50e4a3b7475f80b90c230604a0786019e2e32a22f2c1051a3e031410281ff1ae2340c2b193a48bc7108c627847b195e32a211fcd1f1826503c0c78f691951049e11f88c113be3cd409345bda28227ca2d6cee504ca0f3c9a78f7a804b0ad4012855e8ac3450c301453d8d2a18748f143198c9e0c6470691048a63172420f450991f604ec51b44f78ad64c1a237c3e30902410c8de809c882f069c188c51d23390b1e2878424856f022c7d6427b8af615e488a841e84270ac461385d1054e304a0f0c5570b1906c60a3812e82b73f949bd800503de17d42d4937b028e17cc2f482b702b6084c763827b06be16b490282c7062206c423785730ae207820d8c417046606c42bb920b0a9616f20d8c58d0361105e2c68fff082e16440d8cc6f03610c464ba88ac856f4dec77b84f7028a1422109c5f30bd216a40a38df906220f5a0f0c2b70ac1051e1ec814706ba3504002823903dd051e0a383d683634fac2368dcc828f0d746a0928b0a2246b4109919b26ca436c0a38c6f036207846e48aed190614c423f84e11b9914c65b58b7121f62dca0d8c35d1a824a2c0d890da828f0f64637814683c315cc2f1414786ba436c1108d41251600140da93650a220f2c9f585710ae6242c0f081470a6236144e9453183be026429e894c8427084c1eb906f054e14c2109c3d921b60f5c1ae8d41042625d423785e3a2ca0a9c1c541b18ac616320a9c5a922760b149d981b123ae054a2d9c4490b65) (ReplayFast.packedGroup 6 0x26e220bcd6500e601e468f8f871ad2042407c8d63057235b425385d900c6334c3718416866701cc2ec806300f2347c0018681057235b406f80c5023e05fc6b2835f066632a401d8f8700ee35a437184a7021203e44dc8d630c0335ac0468cd28667000c062811f02fe0d546b28f0300f2347c34080c100ba066c4888d6f0c02075483e84190ae20cca300c20305723e246b645d980f2000c341867f018a095e0c0908b281d01e600186830cfe031407e8c1300f2359c12b81812116336c57a8185195214742a6425780f2359c06080c9018e23d46b180c511c631ac07e8c13000619fc3428681057235b496686e31dc2095c23d847f1ad60fac27b86051a0617ec12a879903b632a408c805d006a29d412f8d3f2066358212ac003018e030416b82df05b634fc6b0825500be242416642578d024b3437286f10072000c33f868501be031c060907121de027416b82db096a34fc0ea8d611a06095402f8257059a076c484841906ae243c65440798182032406388f51ac603144718c6b01fa304c001867f0d0a1a0415c8d6d01be120c2ec8d0300f23ed483881db05ae0b7c6548d3f0232016c53a825707be16ec3e74079818a031c06488e318d603f460980c111ea358c00186830cfe06048458cdb030a32a4729807905be34fc2ba8e5a80f30ae46b6848300f1176606280c70192238c63582b91ada120c06088f51ac603f460984b50f1e1bbc3b985d91ca5159e2ab8566896b000c341867f0d0a031c16b82db096917662ab856b0acf30546b544b5a85a358220bcc1307f31a04787437983aa00140b04353982600e4043868101be1bea072c0050232105a001c00306f231aa001c00307f1030e2528d6a804f009c654400380061a0415c8d6d01be031407a80fd18d6347c0728d670906030c0ea81dd03b232a4681802727e635ac2ab84a506a63052061c0f518d60ae46b680e51ace120c0618d6901fe358c3408f7f0df21d6c795822da77a35ca072c0c3270635a2061c0f518d6021c07e8d1f01fe358c0618d6f00060ae46b680df01ca359c25a847b08fe35ac1f5933309ee155c68181d903fe08b416881bd1952042c0898cdb03323c0a116c4a700d21c9c391871d0eb602fc394938d063e08b225ac2b91ada03f468f80f518d6030c6b780c522d61dfc3788caf1952149c7df8cda88cb4fcc68140e581fa347c07a8c6b0d020ae46b680df090601148b587810efe1d843788527288e4bc404e8cdb09fe32a40ea8ec2818703946b4837918d611940618d6700d20ae46b684a70906359407e8d1f01fe358c0438cd30dde12d2061c46501ca030c6b4446586f231ac1fcc0e51ad2304c1fc82b91ada129c34080df1f1648ca1fcc379182631ac34086af00060de406080c9018e03946b481091a3e23d46b1878108f60de463582b91ada000c23f8d6b0ace03946b484a70d02037c06384db14aa19646b9860907f2176434386c7278104266358c1300720ae4340822105a6042412586f30e421cb43bb831b259a119437145dd9a064cd46b54465810e0ae46b684a700d2037c729855708ca11fc6b5856b1a0607640ff8229037e4b9c3c6446581be0314657809d19921a2a1bcc0030d0203d407b8c131a3e092c78786e301ca03dc68f80f91ac60ae46b68d69094e01a434082fd9aca0f3466983d50fdd0bb607b8d1f01f2358c07a8c13057235b46b484a700d21a0406f80c9018e00fc7ea80770b9a1b8c3768edd0ee61d6c17686590cb635cc3298d650bf6080c61c93411ac218346b542ed857235b407b8d1f01f2358c25380690d02037c4938d6b1be6340c04486148497347c3098c1281cb000c0648e9b1f2501e634083790f1d000e6b880791ad2000c63582ed1a3e03f400786ab1ad5003e07e8c130072003c15c8d6d09521a047b681031ac603f4609808700d20ae46b684a90d02037c06480c508f6120c1fc8d671ac20fac17e84750bf603943a28ed50e8e3b7437e90bf259a082c66d818114c6340a072c2db05fa01a415d9033049634fc4c586af01ca082c1078d03023a336a176c00f010e01a415c8d6d09521a0406f80c9040a0bb42a386ff0dfa1df41698ed509aa304c23d847f090603fc6b58d671ac6014c32842ed85da304c07f861087f311ec2418b4b07d6359a176c205001e186415c8d6d09521a0406f80c905a61e043c484d508f611fc2418d6b1ace0fac8618b4b0aae43c4799858885a701cc1108681018a1192007c2b91ada12a434080df1ae6003c6b1810301fe347c60982d31ad611fc26a82ed0f010b4e6b9800f1ac603fc60981031a3e01a434082b91ada031416983f91dfe1e04232cedd0c710fe60078d630206347c10280ff18260ae46b684a90d02037c06486250c4e0fe46b382ed0f021e2426a858908f6155c86142ed8d02031476e852d259a336c0c0860085a7347c04382b91ada1a0406285470dc618ea007c08700d20ae46b684a90d02037c181865b14aa0b4c3c0877d1a3e3b743c6890701fa083c6818c1319b64b340c092a2800701e46b480691ae21a0415c8d6d01f203dc6b18d1f000635ac046800f1ae60c0c32d82d2801f35ac07a8c13057235b46b8868105da003c6b342ed895200fc8f8400f9ad6023407b8d1f040a03e46b180f5182601a415c8d6d0d020324063800f1ac20bf437082d30b9a19640bb86531f22)) (q (ReplayFast.packedGroup 6 0x8e65480011a06075c82690d31a7e31ac1588d631d963592006c1150302000c609804f000a05642bc931a8007000c0398221032a35bc0c78ca9281e060408a817b071a1a8c28d854e800701cc11081951ade092c6b8818f1952503c08a80e9030219fc341800318d600e4011837d06ba0d7c1aa83111ace009c11b8f2d0d1a00e46b8820501d207642378d6b1aca00e46b88063001a021c16693a705ae35cc04d830f1279009e9518d0303b211bc354402380e608840c78ca91e96503a003c6ed2465000e03982210496063c654940f01d2018c0c080031e8a08646818d6501ae01546b88205022a0df41ae835f06aa05640ea8007001b3584878839701123c241cb8089037e0f243918586800f0bac16640038d0619fc12b400181820314001867f004e347c0008c6b01ea304c00681d5000e06040c7823f19520d5402a826e800f000463580f5182603e46b180071ae2009c68f8205057235b434080df0086358401182d702ae3592021c063040a12a49f88edd1e1d008e0008c6b01ea304c03180f91ac6001c6b880271a3e081415c8d6d0952000c341867f0d0a037c063942d1a06359404483cd1d690036000802318d500060038d71004e347c15c8d6d09521a0406f808700d613543bf877d0f061bc4397800d22aa027400080430072151c69f8c130556358c18e80a0801b01e465480271a3e003406281d503b21192035c2b91ada120c0358d6680f30ae46b680071ae2009c68f84a90d02037c02081dd00f2359c035809fa3c20272035c00d057235b4064847b08fe430c6b54027800e35c400180c9018a031c471810318d6358c0138ca900d61c8404f82d705b612d46b08d030416097c16681db021e3dba04fc06b0de6031406380c911c631ac07e8c130072003415c8d6d01be3f349c3809f1ace35ac23d90c280d7009c65480c5018e03244718c6b01fa304c00186811dba4b340c2819319b6003c6b74027801a001c6b890d71a06082c06280c70192238c635808701fa304c01c81031ac60ae46b680071ae212a434086d1233d00362ab800d004e340c0358c6b03b2076c68f8ca901fa040c05e805b056502f60018557001a009c681806b18d6076c65481190ae20de2035c00700061a142ab80270ae615c42b78d03001a075406080f71a3e075c654811900aa4d24986837106ae24541ac84710291009e00681d5057235b40038d710952000c0628123039635941d1835d042235840138c6b01ea03e407b8c131ac6347c8f783cd0e5e337c0c0823e804f000c00681d51aca048c06281cb074635840038d7104220ae46b684a901be009c6b1810301fe347c609806305a630e2013c003001a075409180c503960e8c6b0808b1aca43c40038d710422037c0358c1301fa347c01383cd03ba08bc6548181009e515a035c2b91ada001c6b884a90d0200e49c9400f823e4c9a006c06b1a3e03f40118c6b000e35c407280bd001a1aac6b4800f1ad5039615c8d6d000e35c4254802318d601ac68f80fd0206358c6b2830106a501ae0358d6480f3120c8f08f7e80d7001c6b88205057235b4110802318d6000c06f80c5004e08ac8aa8181079a358c07f940f023e05e2013c0071ae2081415c8d6d010e12a434080df0e521cc43c3875b0b123bfc26a86bb0d7a196423f8d73256e35ac30690f1001a1e340348d6880470ae46b680071ae2037c07a80f901ee304c6b18d1f00c635941ea83cd0602455439487f51129001e34082b91ada01e468f863f000e359c0358c130bb20e6401f86e50de2008c7bf80e48047394c0138c6b00f2347c0848d0303ae32a402a80030232001c6b3806b0bb20bb434082b918260e643718773004635b40608557182a35ac1f889150ae24c32084c0071ace1a0415c807900d6176460983990dc61dcc01180031ada031409181cd2252159a013c0071ace1a0415c807900d6176460983990dc61dcc0118d1f000635b406281d9004e340c6b58123039a155c60a406b804601e468f8003018a03d4635806b03b207746818ca902463f440e6804f0ae20582011c0071ace01e468f863f057235b406f81d5004607540038d6700f2347c31f8681057235b460985d9007e3ed4072cedf18d603e43208d6280d7001c6b380791a3e18fc15c8d6d01be008e07f80f51ac631ac7bf86f50e5e3d046b24007800601e468f8681057235b406f8109182603fc07a80531ac631ac0038d6f1f0e35a403484a7004601ac0728ca903f6010425a809b05fa1bba035c0791a3e0424609805301ea31ac0038d6f004603fc3408d631a3e35941ea8f1c8047000c06281d503b207746818ca91fa2147489a40078212304c07a8c6b01fe358c00180791a3e18fc34082b91ada037c062806b03aa07640138d031ad612d44fb84a5050a0e541d18001000e008c6b0406b8666042460980f518d601e468f863f057235b498e87310eb6095403583e907d635a46b5847f22d5095615c8d6d066601e468f863f263a1cac3788109182603d463580ff1ac6037c7cb809d04aa11fc1f58d6a80d703d463580030cfe1a140608043008234fc654811900d50cce03c8d1f00061a0c33f80c50302062c8458cda804f0774013410980f2347c1998cdb040201cc2ec806300060ae46b680df1f0e35a4253810901f2358c1fc8edd27e2358412f8417011a02246b58d030246) (ReplayFast.packedGroup 6 0x359a137c007195211ec248825f995e31aa12bc0010972001c65487211e92095c6b189012819095e0ff800301de08aa12ac3eb00a64442129c007195207fc9ff8d6d01d23d347db8d711ace3e1c2c88d690aae112c97a424b8aae164211fccdb0a4e2a746b4423781de3ca2117c52d03fa4a8c66d420b8a5a336a0abc0071952000c00093c7079a055c635822f05ae41a4300872883fb148c29686551add07e62f491c283b311ec23f842100b231aa0e8c0071952000c10e82170436336c68f8d0303ae50020cbd2cf1e260f0a01fc03f273506162619307218a11ec63580e709a9030e23d84950186135207fc0e100064b3407f86e91ae21cbca19415f9ae60c0c6b1414da59a03847d941498cb219a43318d631ae60c0c47241198996037207fc0f1000600e496686e50dd21bc4397809d208e30f423d85dc80fb03c4001807c800f03fc0a680071a3e06942a640078002053499581970232359c0ec81d102be052484c8185000e35b20e8c1191ace000423d853518d6120c0e88d6c82bf04646b381f907c2057a0fcc14d000600049958c130232359c01f80e900ee1b94399853702523a0c20841d9800205349958c130232359c00181d503b235b40fc8fb518d507660a693e5182603a40fc81191ace05349f28c13007e0754001800118d6074404e86f31dba4b3484c857b1ef90746000847b090248640e889c31ad5065e0a680ff0a9506160a681191ace00040a490990c8e35b20a6c0ff029a482c6b7414d9ade04646b380ff000238c40a688bf03b235b40cb81851ad217bc7c941978b1a155c0018c13259e1b8c3b98c151ad6130c79e92810b2905366b88e311ade05340cb8d1e829b42ec0a641978232359c00180010a4635a47218d6b07c612bc0cb8c13007e1144074807710921b8c2ab87730ee211846b6819988f63df20cbc0ff117e06640a6c52519b5046608c8d69029a35bc0cb81cb8a4635c20cbc14d01fe35bc90588bf023235a40c2852719b6065c73e84fa829b072c24c814c83b317dc717414d839611ec07f854d034a347c0cd8cdb040200040a68c13023235a45f8852d1ae2076405681f38ae616320eccd691ada129c074854b000617c459185c90bce1adc69f933d0dc61b9476e87690ee61bc40ec8d6b202637cc63593231a0507661f38533265a118c17d86250bf64cfc6b941cb8002053407f854b0a6e04641fe8129083e072c5f8850d1601072e2f884e0829b069c1c0411b8b8e046a08cc05d01fe3d6c08c814d2386169c08d86a12416285a0a6c00520f9046607f805d07d2437207fc51b1ade03fc6b4814d19b604641f481878a4a3e146b84119830e304c08c8d6d01fe35a40dfcd6700064b3c376875b07861aa20c3c1191ada146c6b780ff1ad2053466d818700ca393468f80f10402202c0e58d67037e0fc42bb89991ad5072e08c8d6d0a3635bc07f8d69029a336c0c38e4d1a3e202c10080f100ca0fa40dfc2b1109e358c6b98a5509560c0c36f414d8a3635bc08c8d6d029a061e226851f1acd053607f8d69037e000c454814d1c86061a0dfc5711ca1061e6b58d710ae22c3c8b292f881ff146c6b781191ada111c09485230a4e03fc6b88cdb02a208747ce89c70ae216342668e5514dd061629380ff0332336a0bcce5f1ae1057e6b483e30d510526000844f2656304a08cc0010aee147c7be84e324fa35a425f8d710ae204249f29099109214b48d38cdb0336154a084cd711ad2148c6b740ff8a4635c478380a18a4e336a006c0030b1a499c6b840078bd63272001c0031a3e0284609800d0142304c0018d1f000206040038241042a336c0c28ca9048607d48fa40f5800a07bc0be4007800e35b40c080f48143001c6b680031a3e060400080a1017b02f407ad43f0bee03962bd84e0817b09044468884814335bc0038d6d0006347c0c08001104a0214654801d030e4e3c66d40799f820212003c0031a3e060400380790142304c767876f0f2e0cdc12140a180f2000c68f81810002090403c80070006347c0c0821519b6090c0c283d703e632a203cc007000601ae0fb8d1e800f001c6b3807901b23de40358cdb0006347c03c821725b5026e2968d6880f3001c6b3806b19b6000c68f818100020e04609818519520bbc0018d1f00d6336c0008181000e359c1c08c13030a32a4814824080d7001c6b380031a3e060485d8ca900d6304c0c98d6f0aa6085427c817c80d70604000838080a30454188404381ce23ac04e400d9ade2bd40c990bb1951001e63580e70302000424180070882113c6b48c13055e02141588d3f0042358c16f90ef109e1bdc6b9875106063c42003cc6b090601141fe84cf00860144003800d012a35ac25083e30822001427f8029003606043e8815f026e32a2006c31b1826018c24180e7010e000c68f8181001a4efc37286ed1dba1bc43ad8f7f09ae075479081fd1aca4e7432f40078086304c6358767000d01460218c131ac631ac35784830de61ddc3c0878f21de3cac16b82db1a7e35cc6b08253186a0c5c1678d6b0bf64a22021cc6b008600840288d3f090601140c082b11ac643bc37986f90ec21d6c7958d73109e35a433294471ade13fc2a6404383020004042400d895612a46b9891b1ae1000e0c080010006304c0068cdb03064b1c654402789064c7a006c1812546000c6098181001a))) (q (q (ReplayFast.packedGroup 6 0x3edc23987070176155c7c14057800e32a42498d670092130c00a8d03021e022403c8c6b1ade000416b806b0042013402b84730c0a304c69f85570bf6018c22892f51a3e278417d82c11ac2093c15d87450db20f84166406b8926359c03c8c6b000202c40ea806b000e32a46b780151a06043c0018f710e1607fc7568d6d0142087411f401580f231ac00081091ae215ac10d801503aa44a40e7801d0062048c0578fed186d005607f8d6d1ade01e463581091ae2130c2b590c51ace11340038ca90a06012410d8001012a0374001818519b604347b887070e223b843b385271ad23884506847b082200540e5933903d247f468f41cb8bf60bec1ca82c9057a35820c2c1091ae2086c03c8c6b25e604740c2912d2526481a0c2c07918d604246b892f303d2347c2b581d3098643146b3809501fe35b46b7804d030a11ec0e582cb186d072e22680071952140c02483df07e210446b487610f0245aa0c2c07918d601340848d710ad6074c08e84c3043602540008c5708ee061444040ff8aca000403c8c6b039635c42488d6f1c4203fa0e5c491012a15ac10d84f727b600c401085b51d2202cc7f8818580e23ba203cc1091ae2072c03c8d1f021235c40038ca903ba009c6b7810f03fe08fc10e80a10e164ff41298d670e56164438f943a81431cb412b40799ade001c654800300f2304c0708e431ad2112c96680a11a06076c7db82eb004e092c6b340a188aa06146b8856b1c7e11540c28d711ade390c6b4802703aa4bcc05041cb9be6340a03cc07907e2386c03c84c11ade001c654802703aa076c6818e3919b614949b68d7080f335a46b780a1000208540ce8078830b35ac084cd6f0a460b3207fc5231ad1027e7c08d68812f34fc16f8d63004e001c6548041000619a415884e1182611ec021c0e118c5009e07f8d63013e304c013809700be001c6548043021e340c0868cdb00061724084879905ae0b6c32641099826017c0488d6d17e2114c1f488f31ade10ec95190310a1e29b207fc2ad012d027e1578097812e34fc0038ca90086043466d802700020ac41c08d63033a347c9e38d64812f025c60980031075025e1778c13000e32a4021810d19b6043c68182190216009c6b680e70082025c001800120ee240403a86e50de2411c6b582fd0982130c6b48d7101fe148c68f93271add010e01380431ada001c6548041000604246b78185063a027c609814d259a11ec3728eab028213fc20f8c6f0bea11b204fc1851c86009c0848d6f030a001c6548041000635a404f847b06660504383871d03960fac0038ca909ee4ccc681855704124302199c09f08f6009c029818507d6438a04fcd6d1ad2129c0848d6f030a0c7407380071952010404f431d888e0b367218d68830b04246b780271ada039c0038ca90082000c6b5847f013a1be43ad818518260b342238d691c760ac49d58d630cb635ca166c007195201046b68d6b08fe039c04e86f90eb6129426a418588a60532084cd6d01ce001c654804100060c7460981091ad63d7c8234109863a304c0138d6d1c8635a45f883331a3e04246b8852d19b6067c1664109800e000c07380971c8635a42d986ed0eb6129c1f581851be60422199cd6d01fe009a18ec537004e0ff46b680e7000e32a4001800100a638dc1c08d1f0342336c09f8d69063a35ac1f58201008201bc53c847b21c50c7623f879b0a56141209fc0271c6e347c00083810342336c1008d6d000e32a40018e431ad611fc0374027808635b40038ca90082025c0018d671f6a3dfc60986f30dde1c2c38b8773004e11042268d691ade0c749de8e43028204fc6b98d6b094214049a085fd117606a40d08d1f19b63c6c3c940279ada359c7bf86f30e16000c7da8c130906001c6548041012e009c6b7831d027e0ccc6b48e4309422bc2199cf7f0de61d843b686ef0906021c03483e11ed6104c369826920450c760038ca9021a043c33540279efe1bcc38580e70a063dc40098026808735b4073800719520104001831d1ade010c6b3844d0a063dfc01386f300264f32021c6591ada039c0038ca900820ccc02185ed202904262ab82eb1a05010e18e8d6f0cb235b40038ca9008235a422384a7008611fc6b5849302110c7632c8d6d01ce001c6548041063a35a472183339ad611fc252906501390c7632c8d6d000e32a402084a7063a359c241844100850c766b6831d000e32a400180011c6e0e0468f81a119b604341998d6b08fe1e6c27f85f70a950cce0038ca9063a00041c081a119b6043471b8d1f00a6010400183eb0be6178c21286f309fe4f3218ec6591ada001c65480410006304c18e92cd029a1bb423f875b1ad6390c6b480e7094e136a18ecd6d0006304c7da8d6717e2470c2f085db0bd60fa42a585530a1e10ac34342fd8002390c5f886690f150bbe6098d3f000648bc6b142ed891a095207fc0071952077407f42eb800e32a40ed810f0dc61c7410481bc85a7001c6548d0303b6304c0018d671f6a35b425c8f36841308246b242cd842a00047a18241001b15442ba800c8573001c654800319b60804155847b00dd0aae66d828580023df493e92da84df12441378c6b0dea1cbc1558d03153a0a12155c00318790a16142821b0ad64e92142cd69045e35c212ac4b90002138a129c0071952075c08780031ade094c7b88c1304aa) (ReplayFast.packedGroup 6 0x3f6411b822905ae358c1e5866680233594101806b1ade35c400a8d6b011a001c65480030c320c3c0088d67018631ac02080e303ba01f404b8f871ad201a41f387531fbe084c39482371ac5025e031818480fb00446b3806b1ade35c404b8c13089601f204bc0c318d6001c65481dd01c600446b38d65061e080c6b880151ad602347c38d6900d21bf437882af012e3f62061c0111ace01ac6b88001018602d409141859d3a4e6a061c0111ace35941878d7100023e1c6b480690186048e6b684bd0936138a061c203002a35ac0468003000203c43828eb30eb607540618fda80233594187820300d635bc00a8d6b011a001c65480030a0600fc609801100ca002c66d814d18d6048c0ab847b1d9e15e44004157802a35ac1f180071952012400184110eba1d8c3b9870d08c205042ab81d503ae4594681412380d635bc22681231ad90536240879a802300546b5808d00d635bc6b28203061e001c6548011089a35b40918c6b01c6120409fd3610df9048e6388d70802300546b5808d00d635bc6b28203061e00fc6098011023b03bc0504011802a35ac0468203061e00fc60983e3000e32a4281804900061bfc37e8fdf0e161d8476a8729082211ec2408c6b009a3b3c62b81d505ae08dc7b88d630022417494c8d60807f018c22880e91d3a00fa05acd6f089a111c6b3807d9f0e35a2035cd71002a35ac0358d6900d212b403e80b51ada2fc4220866d1ace0ac41578d631a7e35940788156821339746698748816b01f46b880151ad601ac6b484ad00d202340038ca9000212f427184e708f602d484c866d0cd2198c6b18d7301de0c0c37e86f1195e03fe24e8c6a816b35c425e8001180101f66b880071952000c000807d016a304c01d80e900ee1b9437880ff097a138c23d849b04bd03fe0018007195235c405a8c13007603a403b86ed0eb61b8c38e87131dba01f400a8d6b00d635a42568069011a35b405e8c6b00b2042466d810d040205c43c680ff0436340c6b283bf1e9104266b8807d017a31ac02c8d6d00d635a40018007195202d4609803b01d201dc37186ed0eb63b7410e863f01ff023c00a8d6b095a0f9c3b4843500d20234000878d05f61b4406e8d63099635cc15b86251ac2042426b40b5816a02f4635807d0002127c13d8fda817b001c65481dd004d02d6000807d0702068425e84e30936047203ec0151ad601ac6b483e7095a359c05a8435017a01f407480ef1ac609d4109407d817a12f400a8d6b00d635a425683e71ace01f439587150dca001c654804900d20234001800100ee304c33686fd05f603fc66d810d02e2048c04780dd0436359468183b71db5048e00080bd097a000c0038ca91ace012400a8d6b00d635a425683e700fa1b9403b8c1300d2023433686fd05f603fc08ec2b918d503fe10e81a11d9902f600a8d6b00d635a425683e71ace01f43bf86e5016a10d40348221011a000c6b6839901e211f44938c130cee19642e680071952012400a8d6b05f618946b984cb0ca6195c2fd80ad0b7633f205ac0151ad601ac6b483e7095a1dac03ec7330eea001c6548049002a35ac00080b51ada12f4271847b00fa118205ac7330eea11f460a807d8826155c2dd80ad0b1901ae1108f930bde01ac26384370042000400380570a96154c2b885791ca2163c05881ab043631ac201813e80d73e4c2bb85ef0a95015e26384e70bda3e4a00ace4300d631ac00a8d1f000e32a40ee802700ae359c024800304aa11ec1378c132132053203cc00300ca018c3ce8cdb0342304a035c497002a347c02b8d67000e32a4001800104aa35b4078807901b2128c26084c3098a35a46b8806b1ae61104102822b03aa075c76780b11a06304c00e92cf1faa01f40e686e31dfe155c3c386230b1101e616680b51826315c16b8ecf03aa013412a8d6d094e01a403c80151a3e03c40038ca91be6340c044810f03fe15d423b8d651d723584306905d1ae6358c187865b065502d612a8d6d00ae359c03c857f002a347c0038ca908aa000c96786e30e3a37cc681810f03fe075c70581bc80f3005468f82551ada03c40038ca9000600046b8820500d608ac0ea81d71d9e02c405a8d031826008423a80791ad214b466d856926ca40c203ccd6d00ae06fa035c2cd0006015c6b3872d1dba4b3c6098d71002a347c011c007045e07f4011401580f231ac00a84b909223cda00acd6d059a000c02b8d67017a304c96786ed0eb61b8c3b48edd01da018c03c8c6b002a3dac07f8cdb264e01ac10a801d1a06022410484a700ae359c04a80010dfe0bec06e84c51ae60adc31283031ac20eb46b1810988f6417207fc4a70006015c6b380bd18264b3c76e80ed00c600042968d711be6278468182fb0112081c37f40bd80f231ac00a8001009a38d203cc057002a001c654800100f2340c0ed8027017602f47219098817b0004003801500ae32a403c8d0303b6009c05d8c131ace0124001814d08f60b4a05dc1a9017902ce60980a18562358a03cc01500d6336c9d48d710a5a0b3202bc015000e32a402b8c6b1c8635a4176802703ba076c68f8d0300d6336c29693a91ae101ae08e932680af0164000849501620fac2bc8420802b00540848d70802b01e463584970986001c65480151a06043c03c8c6b1ade000c00084931ace015c05a80b318ae07540108c131ee2)) (q (ReplayFast.packedGroup 6 0x1ae0058d1f002208546b480151ad6001c6548b1708fe340c9988cc8807f002c68f80151ad6001c6548003007603b40cb80771ace1bb43ad84d508f611fc7208c6a804700340058d1f002208540038001264e067c0148121023e03d4093400d8016347c00882150046067c00640238016347c0088215004608e4006c00d02f9008e6b48d6f0a4635c40ea800b1a3e008c63580270aea38fa011c00b1a3e35a46b78523207235c2008cd690016347c0008cdb002214b42938d711ade06a470e81d521a6002c68f800118d602ec013401180d6304c0088cdb002a35ac6b484ad0016347c2968d71042e008c5f884311ea238fc76086590aae1aec9d7807d199235cc31887788047002c68f8217000e32a401d80151ad635a41f384ad0006008c6b680ed00ee1b8c37687690ee61d6c9968cc908c600fc26b40239ad2002c68f80151ad6000c71f80230aae126c6648c6b0eee3b74966406b800e32a4609803b0022336c00a8d6b1ad2002c68f80031ace42642968d71008235b471f855719921ddc76e807a8083002c68f8217002a35ac2568003259e03b437186ed1faa1dcc3ad9341182a249c01fc61b0aae46446b94023800249f2008ccdb0022027c6b6401188f600546b5800b1a3e11fc23e8c6b1ace07dc720400b800600040058205002235b405e80f118d600fc6b3804108f63f6c0ea822b0e5a01ac6b48023041501ae00880bd18d600fc6b3804108f601641f481f908450106008803f1ace35b4020806300d2304c6b482b12756358c6b9865b109617b48e14041801600446b680f1002a35ac2578205011a000c0208eb303aa004405e8c6b007e359c0009050808300fc6b3804119b601ac01193ab1ae60c0c0378d628047004405e8c6b1ada35a40118bf1088e025c86940239dba00446b680f1000e32a40018023251a304a035c011017a31ac01f8d67001635b4078820500060004396822b03aa4142020c0411ac601bc0358d7280df004405e8c6b007e359c02c83091ac2127c82e4041807e359c00580111ada03c400a8d6b095e08140468289008235ca035c03f1ace002c020d3ab013500fe00880bd18d6002c6b680f1002a35ac2578205011a001c654800307c611f40cb8c1321a600fc22684411ade35a40d082b119b6358c0328289045900fe002804901e213543c087830ec21cbc208822b0276271a008c06b1ace002c10280151ad6001c6548003002201bc6354011802201ac005803f1ad201e40508007195201ac6b380490016081400a8d6b000601042998edd00ee008c609403f800212747be4011802200fc00a8d6b00d6359c1f1800b000e32a4681855905a21c9c3bd904308f612042038c6b25ea304c7b082aa8023001c654806b1ace012400580151ad6000c0088d03021e075c2ac80af028101be240806e8023028400a8d6b00d6359c1f180071952012400584af040a0234000801109c2139c23d84bb1ad201a402086ff0ec2104403cc22f2131010607480ef016500460358d67002a35ac0038ca90006004410c921919b604340a680fe8023024401f80a1000e32a40358d67009200546b5800b095e081404680030082004405a80c300f2304c03186ff1dba01dc84c84bb087a03762f5854a80f301e46358659007e028400a8d6b001612bc102808d1d9e3d843b784df19b60b5c19780651d3e358a061c0ef044e358c1a18ac0816b01040358011124901e601f80a100d6359c00a8d6b001612bc102808d000e32a407181dd090201e409f40119ace00546b580071952000c0008571039a15dc00e810b01620042020c0b50af2010205ac0a1000e32a40358d67009200546b5800b095e08140468003182603a475f4041807e01ac6b380151ad6000c02084dd03e231ac24082b9034222da020c001105900fe6b78007195200546b5800b00d6359c05a8d03011a12bc10280a1007e304c02082190a4640c46b484bb1c3610f41f9903723123c8c8bc40b5821e075c2ac93fd015f209c16840a19aca0c041878d6304ea35ca04fc47b0509008e011800a812f06846b7407d8cd2198c0af406b801601ac00a8d6b001612bc102808d000e32a4001807d182600ec07480971a06086475f809100020bec06e84bf1ae60c3c6b240979826001c65480151ad6256c005407d8016387c0d08d6f0a46027a035ccdb0a5a027a005c0151ad6002c2568d69096208b2020c007195235bc2818221002a35ac0018cdb035a04348698011829a31aa005c06b1ae2002c00880b51ad900460088d7300d635bc0058649182604746b282031ae2088400a8d6b011a001c00080411ace387c0d6821d1f0e20246b48d6121e201a43818751055e0ac469f90ed1ac501060088d7300d635bc0058443277a35a2005c0111ae63594101806b1ade35c400a8d6b011a001c65480010016304c01d80e92736025c37490f10e5e0744404400b9aca0474005804106020282005c06b1ade35c400a8d6b000e32a4032800b00d2336c6b4807d1ada3e1c6b3850308fa055a03ec0691ad235bc0038ca91f0e386c6b390d10a062002020cd71002235cc2658d65040600546b5808d000e32a400086fd0e061e3437887510e520104635808f009a01f40ea81d7015e340c16b821b01ba0c4c3a58d6280fb080c00a8d6b011a1e343948003046e0282020c203000e32a400181dd017a) (q (ReplayFast.packedGroup 6 0x3fe2fa939700ae01bc07f8fe5132104862b8800681ff30245db406f800a01aa02bc6b90cfe04a41ba8057272e01bc4e580570d7219fc0948375272e03fc03789d90a7217d464d89ee80df048407f8057272e41bc0378932824303fc02b9397119e04dc00340ff82521ae433f837500d6015c9cb857901fe24cc09888ce81ff015c9cb8e31178e015c9cb8e3102521ae42b88d3d01fe1a2473e86c307820f5c1588019035e00bc00e8031229a013202bc12100ae048400381291cfa38c49cb86b90cfa03fc09085f5024641bc2b885210b1a470c99283d9003238e40928431109243dc64941259b7e37042928ce68247001c2b8852123864c940bd8123086216346df8dc10a82499a091c58d1152212440b41218d7219fc094837500d638c409d8137024241bc2fa88a922962332090c3cb121503fe73e8121024603fc09d88f881ff03fc003412381fe001c83781211cfa04dc44740ff9cfa15dc07f41218bee048435c867f02520dd434493971c6239f44d989b50c46048c2b8887b0d7d048e73e86b90cfe04a41ba89ab1cfa1ae433f8375134e452c2fa89b0824338c473e8a48823b00144f441119caa0132087c2c31db1042e161931881ff28ac2fa8a1b0bee29142f786b909a6290471291e9149103d6772804c81bb3bb40eb8e54818715dc14a402b8d5a00aa05ec00500fd02ee96e85f5163901f61dd91cb07a20c9403e40b58b0643ea007d37b001d02ce1f682c6815f0a5492940a1807a3afa04fc69d02dd026e2e78382812f2c742fa8b250bd2170203ec34b22e639e47a98e67096e08147c7406b80d601f44f2407b8db60e92035c06b00f6278a035c9c700d644ac4e8406b80d6271a03ecc6f0bde27aa03dcc6f0bea27aa015c5f5005501e6136832305ce0dbc0ee910280ef04949ba400f801e054a037c13b000d01360268a950d6a01bc54a804d8bea0132037c53f14dd0136537804d152a14fc02686b5152901365378a8d000a01343f4806f20ea01fa037d14b000d01362f78a8f009a01469908006809b0144002804d137501462fa8a8d14de2a3c028806ba14e102c02bc577000d01465378a8f0b7629f420485f71526138426991e91b662a5c975841e809b22644fe818102da0134994805700a239ba02bc04d0ae21632026d137152e27f40b6818100ae3d142bc804d0262240a02bccef0b0615c4545405194de4ef467384310bde2a3a026c89913fa05b46479329226e33042b88a970b062a2a024cbf7076a2ba2020c0711101005e00b8956807f14244db40278b56172a011c19b00a1005e20d8a4e802b191497240118506054a007c5a9279209f414581c908e200d2006c03300420a32005d2d7184d001e8bd8007158217bc2fa800316f5001e1e5800d22f6002c5be8005000e275a006c5ef22f5002e2fa8b7a800f001c5c082e90bee2e0a003cac12482429c13689812846001c519800b15020d747f6869116fd002e13882690b3616ec40f88231caa2c0414384010af6249409686d70e6e340434c85d6800f4904138826904da0994853859b103e208c1a5869b02d6420c1f281110db21d140038a81075e3dd41e783d1070a0c940eb8a78800f508c4c083951df647fc5bf8fed0f3e1a0c18d91db1fe1000e5be80031fca2602001c00525ba275a000c00d0002008c6b680070006015c6b84007804635b40068017087a003c6b380111826002c68f800108a235bc78a84e70aee0372001c00719520044609803b000601ec00a8d6b095e009c0078d6707c6001c6548011182600ec37186e50ee61ccc20984610b76155c0568848804f008c6b6800d00020662011c0151ad6003c6b380111826000c0cb4017801e359c0088c13001a00546b580030976065c6b6400f800e32a40088c130076003400a8d6b00060fa47c084371ada128c076800f1ade114c03b803f0dda1d6c26a857903b1003e00683e9086e213c8e1800b1a3e005c007819f1e8629947244017801a3e046b6800d098e35c466d820f0022304c0768d7300c600546b5808d002e3b749ce8d64802f004460980ed000e32a401d800300e9004600b8d6f001a00441f4800b1a3e00040298085033a061c66d4011800e32a46b38049002a35ac0088d6d002e35bc281844d219e155c006800b1a3e000c01188a5033a336c29281788047359c00a8d6b002235b400b8d6f089a11f42bb8af0802f00440058d1f000e32a400081a921a631ac01381db0f42340a008c00b1a3e000405d800d1f02003425d800b1a3e004466d8215033a3e6a008cd6f1ace002c68f82af1a7e0044635804d1d4500460038ca9021a019400a8d6b07c601240058d1f011a008c0088016804700546b583e30902001c65485030092008c20a810d0016347c00182690286004438740238016347c3b280118ea214946b881491ea100360058d1f002208546b48001001a008c6b785231ae209140208d6d1c7e3b042b88e310fce16c4945800b1a3e08540038ca9000205fc818801d1a0615cc0ed80b118d501066b480231ade00440058d1f001a38e4609844b000e32a401d80010a4635c400a8d6b000601040768d6700ee1b94378806b2062340c58b806e80d735a40118d6f0022002c68f800d1c72304c2258003000e32a401d80ed00ee1b8c37286f10ee6148c6b880411ace000410a824102e601ac037d05118d5) (ReplayFast.packedGroup 6 0xdf405a86930b42180c35f86c1060e084404b888918c247a432f80671e7e3aa41144003800602d60ae8b26800702d400181191646188c34980ad000a26f466586c1134e4d942dc40b5823204fc59186230d2602b416b902323d21b0435f82690422222432f8067061606bc114807d1d520a42001c13f023207d42e6806b01762bc405a8b0f0aea15c4489918d000502ee0fa806b02ca015c29b857b0aee244c5958002816b02d459140ad815a2c740ae818501764b744bc40bb963a06ec3e28185017605940e085f71646056c311865f1d2a508c19281d9077a3aa40e441c18d26166c0b590050a5239e20ddcb1d25ba061605d800502ba273c4a581650bee21fc59140bb82ba05940c281f50176273c2fb9303164502ee0b280ad163a17dc59180bb0f8a05744bc81af8c461a4c360865d0d7e0844444865f061607f205dc0bb02c906164b180ad163a001496e89bc82bb2b240b2415b8b36188c34985d3096643ea0a2c3e303fd04fe0568b1c826f17bc0b241198bee0592056c5f502c902a67218a6b0b5e509a03ecccb00f9029617f80608083072c16280a505ee0a046fe833901220102052c08f014a02a40e58041838607040204089815a02247f340ad815a15cc34f8b5f000e488c5924105803e0f6a07bc67f1fd902fe00f83d8815b02b434f92150112001c5af8505080e2c92056c0070af61a7c03786a7148e452449c40898d3e482a00fcab3028a47ec04480ad04724a2c09980050cfe0e941d3813f1fca40c41eb80db059e15c400f91350562152c0d740ad811208f411c92bd026602b433f83a5074e48440e6802f1fca0b3a056d1fb0d9a1b2c0dd8118811302242bc8089257a05141208e4f268a041405f80ad0ae22bca056cc6d0cfe0e9c2f98553087a02b42b88e13140102fe7278133011215c40c28afe811302248f981eb01121b3c88b83171a2a05140998c6f000a393c0ae88870ca617cc28a4089a3f600140f7814518de04cc044812f067a08ec365867f074e07a418a84ea81133d0c63788d50c5e153c8fd92bd072a001435d83cb1e4204dc120808902ba221c06f80f7052e325465a8c0319a2019410683011a220f143aa87571dba1d3c05f8a0f09a20cb20a2c69f1566015c2f791370bee17d42708f93015a05147f281330d3e17bc02b85f702b61eb453883dd0a99056e6558ef7251603343294145a5d606a484d413382661a9432190c714d104ce099869f06c2051405682c300ae17dc0ad84e10a9a165c2bc934482b7051409985f700ae4bac27081a9015a285484d4133828a17e431a91a902663cda0a2cc6f0be6056c2fa8bc5047e0514270846d25de3ffc6e78e0d202a00042e88dbc847f17d463785f30aa613842368b351b9508de36684cb0d9504fe11b92bd07b101c609f8070846f25d41eb422f987e33e40c48d3a845b1a6413f41f9a2e639e425b83bb06960f3c1e88f531cce03bc10281f8845303cc25481c883b31a4c311859b204613f42ea41b3855206ca013c419004d04962cf827d049101860ec8060801f003c092407d801e01f2084c00f021108860078e4a843b003c2c540a1801e028210dc00f2399086600784d88427003c449420b801e0b62104c00f1d7d081e007873c83ff003c75b41fd801e4bf20fcc00f1f1d059e007816683e3003c83141dd801e41820ecc00f0dad02fe00780be83a7003c37e41d1801e1e320e7c00f0dfd07260078702837f003c76241bd801e3a7a07ac0f500d500960db8025074106669aa8bc482a33a340a89018830f152402b4179830e05e400341978bde2e820bcd14b02f1061e5d492eb030e05e42bb88b9225617bc4644187975206040bc8831032e4e7c0c34197830216ec05e4187947617bc0b68a1504c62e820bccc6f02f1061633f83a524221a9432986cf256242320bccba915922e9a0b9d1950cbd05be2fa80bc824319a4270408da05a2b92045c35b20f102267368804810f054c132835b06d1003e63781850112003c3e08173010e022c00287cd222606f2044c089001e1f1a044c08902e6021c045900b22260662044c00502e6402c0df400f832e01bc007808d22920482007c00f10aa022402687e121b6158c855408d83921eda044c1c90112001488f87ae811315c40448087000a05bc035400f830a1fd40bc81870ae6003c40a883d011a021c244840d0241061e0e7804c82f3211c0b9808d01163f8c88c817882e705cc0c341cf876a0224045839e83970b141d441c98af215d4044808d105e3f8400341bf8bee1f520dec5f50fed06662fb85f510b5061e0c38832830b06140cbc82f030f13c4044808d0abd0616044808702e6015c002818500d61e8c2a480070aea3fd43db4185800a15d4044808700d647443db4179908a179c41e4173800a05cc2ba87ba82e71f5c04480870ae23fd4414416f9fea001a0afcc6f07f50446088806a8127024c04a80cd019e3e8a0a6c7a90299055e8c9806a829b2f344544149812a0dea0a1d0d310ee02120a0cd971b460f34696413f868247aa08cc217023104de10b9344824f031c782412580ce4cba07fc43b2386434202bc00500d617dc02b80ff0bea2eea02bc0ff00ae39f409285f71fca30244aa40c381864c9207fc1251c6239f452485f51cfa049451f8a1b01fe188c35c86890721049602b9082824710ec21e80330c79))))) (q (q (q (ReplayFast.packedGroup 6 0x6d415a8fe105c2115418d85e9061247fc11d94371ffd03e6020812f028e01bc0038281245a02d6837934c80e307b402081cd025e095422a80710d0607940cc860e80e303e403880b50af6041205ac041025e095422a815f039a066418480051ffe02d207cc25508aa01040af8309000a04bc7c880b5866e0c6a038c25508aa01042bc84f102be022405a812f039a0afc03885df068e38ac07c857b06d207ec0b98fff084e2c1c1604173856a182c0b943698af213c404481b5072615720b9c1730a2e0da2038c9af1a8215e40448041025e01c4365433785164b7403542558af213c42ad857f038b022436641998c320a1416d91d9051505ce18481cd000a0c6c035915d04aa005c1298e090519057e0208579000a04bc0e685e9282e15ec18d845505fa057c19b85c480830664020817321b6409c0da81c5056a15ec2bc90ab0afe10520b9c041000a01ac0b981ed0636167420bc4f11e360a0220ac81922420b4a19ec59d1fc6116c19e40418332010411d43f984f60fe4164917305a106660f68275082a0a142bd82c11ff208ec1628199221910562bd82c102e60c6c8d682751ff208ec96993650827104403543ed8d1e461a0b9d13b0af617cc0b981ed0af209d411d85e906120bbc2d08d770daa09ec34982d309de46e433c417383da05cc85585f303da44ec002823b00d615ec2f483090b42104c8ad82d083d70fb46e241738af20cac2f9857f227608ec0b9845b214241040f54173a27608ec2f9857b058e186c0b944138fe20a0e30d828482e715ec2f982c70bd20a0c0b98308882309d416d81650501102e7ff823a881307bc7414407a106094a201cdb9077e370a200cbfb077e32ea1ffc1971cc50fee12b813b04810fe6163861d04f50fce63f8d9905be35321f8cceb030634ba1f6cdcd0ab2342a19bc485066d0f96852828a87bb12f47e443db8b0609d2166c005059607042df42cb8596490c16643d5a14e0c22001c42d00050f262178002878b110400143c389a2000a1e0c44700050efe2228002877b112400143ad8896000a1d1c44f00050e7e228800287331004001439787fe000a1c8c44300050e362298002870b10c400143838aae3a42028c56f00a10dee2358050838f071c028437988e201421b8c56500a107160e28050802b3e8400a43698b5247b21afce3306350d6e78c832a86b3055c18e806a86af21fc1844355a3360c221a9c00504ad0d0e7eb8308812f025c1244155800605543fc90eb129d0d068958002839b17dc2f985ed00060c2418d859b225607342bb82c084bb09744b3433da4920b4219bc2cb04da0b320e6c1cd0b7d0cce84d8002865f15c42aa432d8aee15c42aa8051047613c470c82c083f30c8c0b5d2570005026e1dd869722e605ac0fc834b01350cae2f48308863b31bc495431b98de2ef20cccc6f033100fe637803e82af31bc0ab404998de012200bcc6f002d0c566378508862731bc2de430998de2f12180cc6f1dd5029e63780a685fb31bc23642ef98de2fb2176cc6f27210bae637884c85d331bc42942e798de219a172cc6f14cd0b6e6378ad685b331bc57442d398de2d42168cc6f145d0b36637897c859731bc4e942c998de2afa163cc6f16e10b066378b5e857b31bc40d42bb98de248a15ccc6f12710ade6378946855731bc473429798de2702146cc6f14250a2e6378996851331bc4b5428798de2692142cc6f179d0a066378a4684ff31bc575427d98de2fda13dcc6f16e509de6378aa684eb31bc5e9426f98de296a131cc6f1739097e6378a7e84af31bc4fa425598de255a129cc6f14b1092e637890c849331bc482424198de252211fcc6f11f508f60db81e8847731bc5e540b5a6d2014486d81b50d4e1f0c36640ad815a02d211cc35d0d0d08a63438fcf27924a5c9e482c50ad907f6172827683eb101c00141ef8a72000a00fc01f204107b62ba805083d731bc5cc41e98ae20142092cc5b06ba049481a41d99b6e36c42ac8d06839717bc21d41af9402000a0c3c57300a10466378811882632e8c0014051830e072c00180510262399452181ae826304c4204840b0af62d1a0e6c40b000d072e2bc8130830f061c5cf41c3a6d6170a0e0c409000505ce4a982b502e5066630c8623033106f62698002832f102c001417981de06f20b2c1c103f104c60d785f702ca04c4565804d030e2e7c0d78ba502f249640cb41878bea06ba0b2c1af02ca06bc0c38ba502622b2c002806b00fa05e20c3ca3b18de0d745d386a322ce0e9a0b2c5f5173d04c60d7800500d604c40b28511030e24b48b7804c830f061c00341bb8a9a015a098c165037614442fa88c702621ed405e4131800a04c408841bb82ca00143e981ee835f31bc5d3418581122aca0b2cc6f174e05940c3800500d624b451d9149000d0596002806b125a28ec84288c682bb09e46234101820238ba0adc101275904fe2268002826f07b4487411988f632ba05dc103048902b605686290c362f9205acbd51e022f5a056c54317b9025e1da85ac800704dc58f80ad1fca000c0ae85cd02322c8c4ed80bb056a254c04b80b5000628846658ab0817702b40ae80030b9a276c59181650bea2c7481191970cbd025e05a800302322c8c05d8ab124b229cc1ae815d000617344ed81650d4602d4349809711160e3205dc15d0006173408c89db1646) (ReplayFast.packedGroup 6 0x1340e6809b056d01c60e68285009a04b40388005003e073416082db051601ac1758099064613c417183cf28320ad4127830704d60d447d381b1036a088c07b412d80de0a040388005003e073414282c105b60a2c175815720920c8c7a983b909e204e409683b707a6099c0eb80f7844e115c2af4089811200142d4945d02b901c605f804c808306f4852848707fa070422a845b063608ec7c893b31e4a3ffa00fc071009a007c002806b047607340a4804101ee409c15a856123360a0c18440f7800a01ac07b81cd080d03de002806b21060b440f4845b01ee3cc485086190afe42cc1844153a1060a32020c1490476054c0e6828500820b040af81e909e238540eb82b882bf0104002806b05820bac16d82b905020f441e9813906a20edc1dc832503d2105c79885a30b4a16040ff41538476073481382b502a6057c16341538476409c15a90db036a052489081e882930104002823b039a052481382b502a60c4c0afd1ff06a9054e81382b521b606d4020800500d60b041b580070cea44c430384811fea0ae20a4c041028f00141ac40f788b600148db806a80e30134038800500d603dc002936500d60c6c9208265053a0c748418280824b3f2411b81e0820f0ef44578cba815700640bd80a384860532049c1eb011b13cc1de80879b8234242ac8dba80c3138423d93bb020e036c1a382d702c500fe2c18bc6802b100465c4011800a004418d8041002a01ac01f82b9000e46340c382c0807f07a400ac03f002a09d201fc5770119005616d8007002a021c1ae83a5056a004418d8061047600fc0da92370c5a1674303845d0cb20b5c40c85850d7a0bac1e7817907a10236043835d074a0ad401f81b500220c6c030823b00820b5c890827b059248dc315862d000a01ac19682bd057605cc169915f03be078c1b7804b0446089c47f4087800a0044209831a807f018411d80110636441c86d83a900d60ad401f8577067900fe02080110636441c86d806b074e0d241b5803f05da05940af4061802a47ec02082c528be4b447f683a906ca018404380c503fa0cec17a4087a5a218dc8fd89c511d2021c6fe40618c6e0b14179836d27c60cfc0468370802b01040308377058a0e941b1836525a2517c26283a90126021c00a81c7011a02ac0a4408d81620084a1e4015858a0e941b292d128be13141d480152662388c1bd82f4810f0b141d283650752517c06280a326620de4484406184ea0a14008831b047601841ae859d0119018611d828500c2004418d859d000a01ac0a983ed03d10186030800502490186142823b000a004418d80410b3a01ac030826302be065c898406186ba0232008c06f00c2004413a40618082021c11d814700c20d6c12040618be6021c11d8147031a06641ae837d027641e489e842906a20d3c33a867104ca012c1fe808d192209fc173830905de42842ea942307c601820ccc041056e09f489e84291e3209941fe8c91061106360a3808704760d6c131414786ce17cc092c1b3000d021e1b385f326ca021a008c5f306ce004411d808706ba04948178308810f06cc020806b031a051c131826f0696021c11d81991ea609942bb83f903d20fb4278845b0b3238542e581db201d051e0d9806b010e08ec003814703d106ce020806b031a04ec841836b04a6054c045823a8333420c137418d831a0ada03bc23b061201dc0cc82dd20ad0636120823f00fa092a0b9c2d302760aea0afc3fb04c5054e33a834906960234137413d9b420efc6d1412f983204bc1d183bd01b2368421c8da2825f34a460c8ef5031e3da465b411d99d6372c0c6818b18423934697410588ce253c0568de51bd60f046f740f9a0fe0c6a03bc1c30611009e16d800500d616a407a802701f2013414090ab21b6409c353807681f303d407c82b91ea609949d983fd05fa0f941604027906e0d342d4937b01ea4ecc15c9079000e07a4013841d0a2614ec08283af050103e607a811d069a20dc07c82b507420ae483c823d000d047602680f781ee16a411489a902a5041635389110d0d03e69d982f705e60ce47ed40f58af2001c0b581ed0af2026c0828005023a03e40af8089039a20647de90410372116411d82e905b601ac097811101ea0ebc094813d0d9608dc103864b046206cc000416b8136013207cc09b009a09d40f68105023a03e41da82da82bf001c035934d2112013208ec57b058103e6361911b0d8619bc07c4105823a0412097c09b05b601340358285209216b4145411d8afe15e40e2410587b607b207cce190ab61b1430c934b0475029e05390a68137026c2bc80f881370b6c0f68579000e05ac097810509de057c129809b0239057e0af81730bd20d5a0b5c12f00e205cc13f827d064615ec0b5827a828f051c29e915104a5051e29e82d8825f17cc0af410586ba0e9c00281b503da15e4003807102e604bc0a388190b06095c082827e838708ec1778952825f0104097415f8af200140af800683630b6c881828482bf06c418d817305b6057c03541b1808206c4140831b02e6468403741998c5247944a9417380820a2a0afc3cb00e21044082c35d03da01040ea83a7074a06d415a8105063609b40e182e110321034207840506423f84889812f095e02742fd91c4820b07b408285f306ba0e9c0da81ed103201c42c1827c820b0d7419183a7074a)) (q (ReplayFast.packedGroup 6 0x3f9404c409b80ae01bc8b780068133004402b80070bde264404bc197214d02268378088811702fc12c8c248113004402b81ba80f72fec1de8cba80af004402b851900f5021e998809280fb17d4008407b80f60ac41eb407b802217dc43280110bde015c2bc8549026210f472783d880f336e46e783c51b85009e01381d880ab38bc7c9813080a7160c46b40498fe604c2019c88507ee0e6a013c4f3077e021a00fc1250d99006600880190bea007a00cc01100661ae433e80270a3e41d42bc85770bea4c9402a8018806700440a8805720ea07a42bb85f70bde4bac2fa86b90cfe19ec344807900a60cc407f843b087a4ef430781290066036c02482cf03820e9403d8b5b09ca406c5ae407b93aa30244bf40798022015c1af806b159e28fc03e8bba80e3292c5ed89ef17ae01f456d405380221ae433d867f0cfa4bac2fb857709c217d42f781510af241d40f480710b8a16fc853804900a619cc01f87350c3206d488690b7074e2a82038c0110bde054402b83fd038214840d781a30562016c4df8a07064e2af202dc141072249b2029c5bf214e19cc01f855c809307a423385bf214e183c339803f2499007e00885790aee007c35c867d0cfe1a842908129000a17dc2c984e1087606bc0278159022e0e9c08840218bde004200fc011003e1ae435091c30bee00442bb8f770a3e1ae433f83750af2015c35186a10cf638c499283fd03d2138401080530702245c06380c502ee183c998920d0209008600880570aee138435c86a302f615e4051401f803e0044013867d0d71007e00880570af2090c2bb85131dde4c947bb8021006a007c1f4805b055e012202dc0110aee4c94777851300423ddc01a83e90af2007c02b8243028601262fb84e10299009e2bc85210aee012400880050d7217bc351802700ab3b3c1304049802217dc27040278022015c0d7843b087a0e744944021802215dc01080490a42013c0e58026809315dc02c804922ea1382024c01100a6147c2bc801d00921ae2025cdfb1c0a0eb462140498022015c35086a3238602aa013c05d00b601540d7812105f1007e0088577264a39f40bd4017870a160c1174011802217cc0458089004e07a400b853d221a029c8b04017803e004413e82c709e2160c34a86bf0ab6386430c84550815004600b831b000a026c008806b004e429c18485ed050a15e40244011802e026403d801101360224025831b038209eca0d825e802f0014044809901360f6c0f0804b06360b2c0e083410b8a0c2404b8e79002e17b414d84e105fa0c046ba848b05261982025c07b0132012c00882e5016a092c07b827e80970c6c03d80f50511012604c807b002203e416b80dd00f201c427880490ab642dc22a82770a7a012c886404984220c6c04c924104d213c42c0858305ce09dc0db9171076201242af845f19a9037603d8099002203e403c80dd22fe09da07cc09900f6092c13f8c7d05c903de0138c7d03d1037606e83d080f301ec008807881eb00149218296812f0264143831b04da0d4a024c3b10766026418d807b00924904134827100e20d440ff407b804e025c03d40bf99823c5c86f40b58af2009a053c4550097012c11d407b80f6022417e802703d201ec04484e107b607846e6407b8bda073404c807a813707a4013407b804e0cbc13a807b05de46ec1844099804e025e2bb801e8117009c2bb801f04e901ee03d80898aee009a03dc08905fa138403d843b06120e146de40898be60c6c184859b229e0b3203dc07b0b6a009c27a880f004e106418d83fd07a901ee1bc846908aa007c1ed8e0a80ef035c73f404b8c32188c1a1402780de009c7f2828b00f60ae4044808b04ca09b418d804b012e001c04c8659027609d42f4807681334ecc1fe920b1cc5022e0458006812f0614013408b80f644f415c4089809a0d341b5831d00f7026c013404b804e46b41424027839a0a14013807b051201bc07a824b000e012c21491b3227a0ff42be831a80f701bc1b380f5004e0bb40258e5505ca4d940a94079812e0902013c02701ea0ae2013c04b00de001c07a8367027610a41fe836f04ca4ecc18d80790516022c013404b800a01ac11d804b0b3a0c6c2d0832a8097001c27680f5009604ec78d831500f6092411683090bd207bc18d81970a0901ee1ae823b233601ec184404b81ea141c2d8800501ea142c01380f504760b6c002835905d60d7489e8351069e01c402590db074a06d415a8d850c06181c111861f0c420512038c325044e0f4a020c13b0811009e18e8110804b04940c3401f803e0734142401f8582007c11d81cd004a07048574025863617a4184861b0111007e020802505b6007c013831b0132190c9aa82b51c1e01c204cc30903d2029a013c025039a009a020c01f000a01ac1a68025039a0104184869909e24094013831a81130bf432e4041803e0b6c321941726aa0cc415a942f1c1e0a6c1404025804a04cc8104025803e01bc14580f900de00940f681e905160b0415c8099063a0222012c04100de007c2788025057215e404dc00720f602d2020c04100dd01c69a38280808303d400f839505820a2c15c8e5501320c7402081e8803f073400f804d013602fc160828505160ae416d80991fee0ad48138071009a026c0f4814680e303dc038801f009a05ac15582bb017e07e412540f780e2) (q (ReplayFast.packedGroup 6 0x1344374117942a004208ac04d1cf5044e9cf80108223013458c4109809a253a082c04d1141040e02687f881ff013498c40fd9c62004207cc04d24b503de8d3801081eb44dc00840e99cfa004206fce6f0021037635b801081ab1a8c00840c98d3e0042063c04d15a102fe0268ace815b013412340a9809a090a047c04d15c1021e35c8010810b01345054083809a2b6202bc5490021010e0268334807b013410f4035809a2b54567804114162b4434b8056804700d41578011008600f401a8085010615240118005184217bc2fa843d026214c43f9930b08f60b5c0b1849f18fd010e1568034807b128c6cc8da7008600f400082ff00ce020c0428023010e07440e786e3054633ac0d0819b033e308465e80b91a5d021e0418085041a080c675819f1a5d010e041808506e603bc0d48d2e807b0a9401ac0110bee004404280830a92010c2f785f5006a4ef421e91c31b9e033c06480a8806b004401a828f015a17d42f780831a9a308401e82b3011e371412680850a9236f409883e7083e0a540438d2f033e06946758cbd0416369a056c2b1015902a606c8db3015201b2056c011010602140d08ceb034e32f40868d4d008e06a46978201011e371401a824d00ce366417f80ef0bde20fc6de90531f2610ec6e78e0307be07fa021c011011e37146a68035049a0214041869f0bde0d846de80430342069c0d482b119d632f46978d990402011c08680ef05fe20fa021c011009a1a7c04280830bde0d842fa808f1a9a00d4126828f0a9230841598131007a107c14a80871a5e040c16180430489021e23d8c211b8a36f41f384ad004603a403a86e31d761dcc06a8cc908c6373c2fd8ad301b2132c2bd8086811f00446a68035049a0a3c04280830a92008c04a8e43011e1a7c2fa80ad18420acc0988a7118760fac6978c7f189e029c65e40ad802217bc04280831c8636f401181a1034e06a41588ceb197a34bc6cc820101de08746e788031ee635fa047c0850106390c6de8d4d006a09341478021011e366415981a1035233ac697820101de08746e7864f100617ec6d38fa91afd023e008804d010a020c7218dbd0a92008c2fa82b1184204c461d841f18fe11ec0b18faf05ae1b8c2478ebb01aa373a01ac001055200446a68085010615240118c2100c61adc15385ef0bea36641b98f0d0dc61b943b986f1015a36f40988295083e1fcc23d90ef18fe023c02c8c3b006a02cc6e283df07de12b423180bf04ba0c6470685fe817f17ec14c823905aa4cfc2ff40ada0a6390c09193f51b9e371414c825b06063f7c675820d1b4d020e00885ef1b96031c04180bf1841020e06382a900020abc6a6808306fa10f421d80d90062037a041c011018e006471885f7015a03746e7830d1a0210f406c91c31b6617d4158806d1b32020c1398c7e81bb132432b4083811e021404180a8815b036c21e406d815a065c03640c78022372c6de83ad072230846d980c70bea0aa41578c3b1a9a03746e240df82fe30b206ecdcb075a308404280df01ba067461640dd9b960eb461082b11b3200040428d2f01de12b412682ff00d2369c06e810901aa197206fcdcb075a30841588d990002021427e8da707ce0bfc06e80ef1a5e06740d18ceb041632f206ecea90e7212b42998219040633ac0ce8d2e818f00446e583ad184238c42fb82b118ea31fc6cc8069010a0abc6a683f30552000417f824d052609cc68080d50866373c32785fb018e0c5c6bf8da704a20ee43a040c780020bfc80b8dcd1b4e30b4108819d0e020f346974085802202147188dcb0042031c6de83ad072230846d990d307020ac463f85f705520abc0bb8d99000235340a78dce818f008406380eb1841031e01080851b9602fe1cf91c31b65010e0088e371842075401185f5083e11ec0fb804318fd029e00880e9007617d403a841f02321b92042c54d004202146de8023070a233a042c01100463e4c50a85451b99013e1888ee300221adc08d4023800a008c6978085009e4f648fa811c810b01340118d2f009e30840c090bb197a064c6e588590af2090a011c005009e30840c08195031e35ec6e58cbd004604540988f031c864a8c2f281eb01b207a48be8436809f00440c08085017e0fc465e804f0c6636648698c7f258e037c67580a70a9a14746d980450bde0aa415780eb000235346de824d05260bfc13983e10866059c14840bf802206040a5816f262d029e00280851a5e06046e5818b032233ac65e811500324c6a042c18101fa029c01b8084814f029c05ac2a90001029e02681812632085c6e68fc319d6029c2928dca814f01347e18ceb0302369c92d80fd2522277c68581131c6e36cc053904d1a99029e1bf820707be0f8421b8dbc814734b460683bf1a55010600280410af201f40038bbf032e00442f790a7178d0106035893b0146010400340a39276028c026824300d6029c05a8bc70022215c8428a490bce01fa05ac0110bde2372053c04d262a17340538e43087a470c21d9427019e032406c859314d614ba055c011142a029e1c28d2c814700442a4801880af188c9c2404d80ae001c0268408811335241fe8c0f01460e8c64e8d4c809b0134044806f00ae0f2c003813b1215028e6a58d49077e303a04dc5c704f1026629b83fe809b00442fa85ef00de015c0c2804d0112026c499893125ba) (ReplayFast.packedGroup 6 0x15c0e68124807f000c35d81e903c200fc2c18d32807f000c35d81e903c200fc2c18cee807f000c35d800900ae013c02293e503d2078401080eb03063304154815b00ee054401f4045804600840048057009e03ac86980030d76073415482b1055e000463a804500ba01e40328d251a56317c68c8381029e05dc69a40798012015c8698ce518a6338466c8381029e05dc67840658046129c004805701d6434c0c180651b2a31e465c8d49029e4cac0bb807880cb0804004805701d614741c08cb1194e01dc0bb92e1043501760048ce71b5e34b428e81831975011603383c519ce34b463d8d971a960804241804505fe0b7c76483c311fd013e002800900ae000c0108c9f1dc64424027802302620e8c7c99053184a309c35e812e809f07340048021193a001402b8c9f1dc6000c35d8885024e08cc760804b0dba1af404540478a9a0022001c1cd008e2214001804187ba025a001c041000600840438117070a011c0e684e1000a020c02e81ab0252307423d804f01ee12fc27380fb18f601ac1a292dd02c501760e6810102b603da023c003070a0104010811719ce002404380ab0402020c02b8065039a001401180f100ba020415482b1055e069c0008d971a9632ec12682ff008e043404f8daf014a0e5c00340a585fe09340f881ff0e920f0c0358bbb24860ca204fc7f3052a0e3c48b83df11ee36ea02ec00900ae00140d5805d0261021e004808300ae01040108117039a06a4043809989c20cca043c0090106015c0d480410042045c0018385183a046c02780c9039a001423d857b025a044408a80bb0262238c3f98c7b12ce058c15982d72615020e004854d00de013e0208021022e000c1c28009000a06042a68ce700ca05a40b680830156060c0c48cbb00d628fc60e804f20460aa41588daf04e209a40008d9707320292041c1810012042c0878c1d004604c428e810680df073404340038042000c0e68087176e004607f80090a6e398c00340038082020c010806f000600845db4003822e07344208bc3148205b41a58ce706d649040088003079204ac09a8269063e0c9404f81fe8107020c0e68099010f15dc0434099800e021604280be812f07340c384e0810b02640044083810a00840b68083022e339c1c280c6811f0ffc51f40878012015c27088f1004501de8698c47055e0ac41548ca719622ed4000400f878a339c63d8dc1041a039c7bf84a905521bbc007800080b736841e28da2809704f460c400981d2002201ac3ff176d00260048021018e0734004802100fa03f41c280348033370c0368dae80130024011804b0042327403b805b011e006470f8da11b2a0f346954019811e0204004802300423274025807700b601f40e680fd000a0064043867f210236840a183a701ca40c489a81ac811f0024011804b039a023c44280d2811f012c03b926d003222fa03bc07700124b1203bc077011e00640a381cd01fa01f40108da907762f945cd809717dd023e00c81cd00fa00845268a53012e28d203bc009004600840e6808f193a0e146df81ef0032001a034c041000e01a404b80be80d30eec04b8a3e80a701dc80b400981d2012c03e8021039a03f406d91c300120f041c68c1d0562050401a40098096008406d91c3029203c407484cf00fa073407e8dbf00d2129c02982b1055e0aa46cd8d4f0012030c079921d1b5249b46c082031d4103ce06c84cb02fe4b8c6e840db804203f406d8db5078a36fc21e8f9309924a3c02040db804203f409f83c11b5e03cc21e404b81d2012c08a81cd01ca012c08a80230af6006406d8109027e03f403e80ff023a36a2084c1f5000d03fe0cb800681b700640a380da81e70f046d784c9098e31dc02040db9b6a012c06d802100fa00643f9829f052a03648e1817f1b7e4ba4477405387820ef4611404b839a458c02581810042008c029819d03460ac415782a901fe366c65f80f3087a33b40118021039a03f40048dbf243a129c6d492e9223a360207fc0230782008402982a90002012c0d1819d0302073407e80ff243a04240a28d7d19ce1c6465d4109804210f207fc3c1027e008402982a900020abc158804b03460674040818100fa03fc00c8f5b087e32e46d08ce51a920f7c10540ff828a0c2c0a28ce71b8632ec6cb837f041a12ac0a6405380a6308c1d183bd1b6a10e46df4053827e0e341e08c1b08723072025c021039a03f4002843d02a6006409081331e7a22fc02580cb042a00ac084829f25d2510c520404b815201f407e8005015a03fc06081af009600ac66e8f432572014c0f64153839a458a0a8d2e1000105360798220828b368c1e08da8821304240d782af00fa0aa40a682f1028905360d7802305520734327814d00120f046d7414d8c9e0f1409f806d1c01052669883c11a59051e0f78006828b050c0a28de11bce0f146ed4145828a377c1c88dd8828b04fc1e08dd6821301f43f94105820a429c0844103981a0ef4696404b8096040c61f83c11889040e1c683bd1bfd026e487809b2199017602e829517920582026c103032e0422019c04d006501c6026807080c301340304143809a055209cc04d07e902ee02680ba802348f40084133809a4a42087c04d021e0042085c04d02160042015c02b002104b602683f6824b013411a4121809a0a8208ec04d0711046e16180108233)))) (q (q (ReplayFast.packedGroup 5 0x4c460f80f1083e01ac00383e708f604ec23181e7045500a6829882080230684008400b80520abc014800d184a309c03e82a5055a305c017800300020bfc03380d518e6309c61284b700120df40ba819f181a03bc10281d3037e1dd40058e43238610ec9fa8c9d183e306c1ef835d004611f4230838309d100a600181cd001200341be80310562303c6128c27054e12dc0008067049a0c3414887390052067c6068205039e03c4071802317f21274270403180060024006818106fa00c46138d9f1baa354c0d081a719e2330c2db871b1d5213f405a403180fa0024006800301aa0df400b8c250566305c25b8303005e067c1c38c0d27ea3064077820501a20f340e48759078d00be0e68009001a015c6028031183601b445a802e8063470c017c52d183900a61c58002802f003400481a100060046154838a801f00f42bd8568801b073400b8023002216ec00180d5000a0eac006807f001e024400d8029005a02540a590cb011900760018005029601fa00bc00910ca1532008c07d00221e9c05e80028023000c002801110be01fa008cbb70006035400283ab001a003c03f801b005200b406080cb019a033c0a590cb1d9a02b400b400f801207a42a6400d8006001494e807e8007073400480dd000600740108035001e015c0cd903100fa0034018857b0022221401990b9023e0a543438e69200200bc025804d020900be00f80968023000c004801d00fa008401a800f00ae00140988295225a03d4017801100e100be001807d0012007402b8021006a003c098829502fe036406b912d01ea195c017800100d24b82018c00300120074010803500ae003c04c400d80fa00fc03e8003001200740108035005e015c007800500620acc0bf800d110a46fc098403f8012000c00e8021006a003c02b8119008605fc9dd8295026100be0108003001200740918057001e01f4017817f01ae2214024829e805f01f4004801d0246015c007802f052a0a7c09381308063001403e83050565007600487c9000605f4442800302f600c40be80d9086e047c004916901ba1a1c9949031001e008c00e85af08f200f60498050803b000c0bd803102fa036421b803d003a00bc089914d1e863d14818813900fa030c02d403d8012000c0bd817d003a031411280b0801f000c0078008806b10ec21e803101b205fa007c1a1262d000e03e8003039a003c01080090a6e021401a83ff011e332c5dd400f800e01bc004805700060084002803f01f210f4022800f1dc63934098400f8046002402b80f9087a02a40ea86bb007a041c0e68121009e434c71b805b001e31da027c81115321af461340458012) (ReplayFast.packedGroup 4 0x3b41de818100060e2c6d182a5061e02846a5400f804603b41d1800300e606040988ce5087a4ef47c984a31b7236dc107838b1b420a9418780a10111002e000800d000e01f40e68181193a138409388851d8208cc0058403002a12740074015816e138423d806300e6018401c80e11f5e1b9476e86f1013a075409680a3002a339c6e08d97041e084a00ac3bf1e4e36da007cc79077e31ea005c00900ae4202000c009001a01f402b80012102000400181cd00120034093823309c211ec0ba8ec1193a067c0cd800700e601f402b80a3002a02e437186e50ee61bc4657800b001e00646d78c7b0bf64d9c8798dba801f0efc24e8c788017128c05b84e701f63212000c009001a067c0cd800700e6000c06a8023074603b40058131197234ac21e93f51f2602e425183871b6e3b7400081dd1b41002e0038009001a008c1de819f0336000c039807d00ae060406a91c3083e040c03d847b0172029c3718c7b0ee6016424a842501663e546dd83df06ba129423081e1001d001e0e68009001a015c00381e10d66005c02a807d030e107a003c003039a00240068057001605dc32790530bf6005c612807d0052066c0cf8bfb000e139c32b921d1c4604c414c82b30fe64ed402f80ae800f30946068205183a12cc00480570302001425f84c50046)) (q (ReplayFast.packedGroup 3 0x24400d802d012a030406784e700fa02cc21280572702007421b803c800f002400380010006037c9de800b002204c2005c00101ea07344428040800f001c0238091005a02540679381029607a421b8026800f000c002802a80030084001837d001200340c08057039a001c03e80010016008c1de80ed001e470c20f8ce708f600546e180530c9e370400b85fb0952083c03a82090dc60bec38987730cae05c4262801308c636ea00ac009001a001c03e80570002002c007841f238607cc01183bd19ce37041078014802f0a543f98023077a01cc0048005006e00ec01c84250166245c03d8c7b026e00f200ac0230956) (q (ReplayFast.packedGroup 1 0x107c06a8009000a0e2c154854d001a06ac2bd809a801b001c005841f000203d400180d502360092005c00b00060024002805700fd002e00381cd0012) (ReplayFast.packedGroup 0 0x3e8001000603540028f55000e002c20f801f030d001600180070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31472 : (runProg 6 (evenMask 217) (s31472,get4 s31472 0) p31472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h48 h54 h58 h61 h64 h84 h92 h94 h95 h100 h107 h110 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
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
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s31472 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4473 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z710 7),Z5426,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1715,Z6741,Z1715,Z1715⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7829,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4787 u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z902 84),(R (R Z5544 u48 48) u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1931,(R (R Z6997 u28 28) u92 92),Z1931,Z1931⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z367 71),(R Z4967 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5665 u48 48) u100 100) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,Z7300,Z2145,Z2145⟩,Z3386⟩,⟨⟨Z546,(R (R Z5270 u48 48) u112 112),Z546,Z546⟩,⟨Z1361,(R (R Z5771 u48 48) u112 112),Z1361,Z1361⟩,⟨(R u43 Z2412 43),(R (R Z7648 u28 28) u92 92),(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4562 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,(R Z5450 u100 100),Z758,Z758⟩,⟨(R Z1760 u100 100),(R (R Z6843 u28 28) u92 92),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2829⟩,⟨⟨Z271,Z4837,Z271,Z271⟩,⟨(R u84 Z997 84),Z5580,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1973 u118 118),(R Z7073 u95 95),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z428 65),Z5009,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1196,(R (R (R Z5689 u48 48) u100 100) u112 112),Z1196,Z1196⟩,⟨(R Z2186 u122 122),Z7418,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3445⟩,⟨⟨Z581,Z5305,Z581,Z581⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5818 u48 48) u112 112),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2518 57),(R (R (R Z7733 u28 28) u92 92) u95 95),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4022 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4653 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z806 u112 112),(R (R Z5489 u48 48) u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1819,Z6874,Z1819,Z1819⟩,Z2860⟩,⟨⟨(R u71 Z318 71),Z4863,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1053,(R (R Z5610 u48 48) u112 112),Z1053,Z1053⟩,⟨(R u71 Z2016 71),(R (R Z7134 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z462,Z5049,Z462,Z462⟩,⟨(R u84 Z1225 84),(R Z5705 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u43 Z2251 43),(R (R Z7502 u28 28) u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3517⟩,⟨⟨Z628,Z5350,Z628,Z628⟩,⟨Z1566,(R (R Z5843 u48 48) u112 112),Z1566,Z1566⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z7751 u28 28) u92 92),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4203⟩⟩,⟨⟨⟨Z88,Z4704,Z88,Z88⟩,⟨(R u65 Z856 65),Z5511,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z6937 u95 95),Z1893,Z1893⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z335 7),Z4901,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5644,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2077 u100 100) u112 112),(R (R Z7238 u28 28) u92 92),(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,Z3328⟩,⟨⟨Z491,Z5234,Z491,Z491⟩,⟨(R u121 Z1277 121),(R (R Z5737 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u110 Z2323 110),(R (R Z7568 u28 28) u92 92),(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3635⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5395,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1663 1),Z5859,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2647 116),(R Z7778 u95 95),(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R (R Z4343 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4486 u48 48) u100 100) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z719 7),Z5433,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,Z6760,Z1724,Z1724⟩,Z2757⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4799,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z908,Z5550,Z908,Z908⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7004 u95 95),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3018⟩,⟨⟨Z386,(R Z4979 u100 100),Z386,Z386⟩,⟨(R u7 Z1145 7),(R Z5669 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2160 u58 58) u170 170),(R (R Z7355 u28 28) u92 92),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3413⟩,⟨⟨Z551,Z5276,Z551,Z551⟩,⟨Z1387,Z5777,Z1387,Z1387⟩,⟨(R Z2425 u48 48),(R Z7655 u95 95),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4583,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z779,Z5454,Z779,Z779⟩,⟨(R Z1764 u100 100),(R Z6848 u95 95),(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2836⟩,⟨⟨Z290,(R (R (R Z4842 u48 48) u100 100) u112 112),Z290,Z290⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5587 u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1986 7),(R (R Z7097 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3059 121)⟩,⟨⟨Z440,Z5018,Z440,Z440⟩,⟨(R Z1205 u20 20),(R Z5693 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 Z2202 43),(R (R (R Z7444 u28 28) u92 92) u95 95),(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3469⟩,⟨⟨Z590,Z5316,Z590,Z590⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z5822 u48 48) u112 112),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u121 Z2538 121),(R (R (R Z7737 u28 28) u92 92) u95 95),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4660 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z810 u112 112),(R (R Z5493 u48 48) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1825,(R Z6892 u95 95),Z1825,Z1825⟩,Z2865⟩,⟨⟨(R u71 Z322 71),Z4878,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1064,Z5616,Z1064,Z1064⟩,⟨(R u71 Z2022 71),Z7145,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z476,Z5056,Z476,Z476⟩,⟨Z1235,(R (R Z5710 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2284,(R (R Z7523 u28 28) u92 92),Z2284,Z2284⟩,Z3545⟩,⟨⟨Z644,(R Z5357 u100 100),Z644,Z644⟩,⟨Z1579,(R (R Z5847 u48 48) u112 112),Z1579,Z1579⟩,⟨(R u116 Z2602 116),(R (R Z7756 u28 28) u92 92),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z4228 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4738,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z873,(R Z5521 u100 100),Z873,Z873⟩,⟨Z1903,Z6955,Z1903,Z1903⟩,(R u116 Z2923 116)⟩,⟨⟨(R u7 Z339 7),(R Z4940 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1103,Z5650,Z1103,Z1103⟩,⟨(R (R Z2082 u100 100) u112 112),(R (R Z7251 u28 28) u92 92),(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,Z3355⟩,⟨⟨(R u43 Z497 43),Z5241,(R u43 Z497 43),(R u43 Z497 43)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5743,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2334,(R (R Z7590 u28 28) u92 92),Z2334,Z2334⟩,Z3642⟩,⟨⟨Z680,(R (R Z5400 u48 48) u112 112),Z680,Z680⟩,⟨(R u65 Z1689 65),Z5864,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7788 u95 95),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R (R Z4396 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4494 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z725 7),Z5439,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1734,Z6802,Z1734,Z1734⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4811,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z938 u20 20),(R (R Z5568 u48 48) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1954,(R Z7044 u95 95),Z1954,Z1954⟩,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z396 1),(R Z4994 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1158 71),(R Z5681 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2166,(R (R Z7361 u28 28) u92 92),Z2166,Z2166⟩,Z3420⟩,⟨⟨Z559,(R (R Z5293 u48 48) u112 112),Z559,Z559⟩,⟨(R Z1391 u92 92),Z5782,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2450 u107 107) u112 112),Z7663,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4624 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z785,Z5465,Z785,Z785⟩,⟨(R u43 Z1773 43),(R Z6853 u95 95),(R u43 Z1773 43),(R u43 Z1773 43)⟩,Z2850⟩,⟨⟨Z295,(R Z4846 u100 100),Z295,Z295⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5594 u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1993 7),(R (R Z7118 u28 28) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z452,(R (R Z5036 u48 48) u112 112),Z452,Z452⟩,⟨Z1212,(R Z5697 u100 100),Z1212,Z1212⟩,⟨(R (R u43 Z2210 43) u171 171),(R (R Z7449 u28 28) u92 92),(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,Z3475⟩,⟨⟨(R Z597 u92 92),Z5321,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1555,Z5833,Z1555,Z1555⟩,⟨(R u121 Z2547 121),(R (R Z7742 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4667 u48 48) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z823 1),Z5498,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,Z6906,Z1833,Z1833⟩,Z2873⟩,⟨⟨(R u71 Z327 71),(R (R Z4885 u48 48) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1073,(R (R Z5633 u48 48) u112 112),Z1073,Z1073⟩,⟨Z2036,Z7163,Z2036,Z2036⟩,(R (R Z3263 u95 95) u125 125)⟩,⟨⟨Z482,Z5209,Z482,Z482⟩,⟨(R u57 Z1245 57),Z5715,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2292 u100 100) u107 107),(R (R Z7528 u28 28) u92 92),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3550⟩,⟨⟨Z650,(R (R Z5366 u48 48) u112 112),Z650,Z650⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5851 u48 48) u112 112),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2632,(R (R Z7763 u28 28) u92 92),Z2632,Z2632⟩,Z4272⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4749,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z884,(R Z5526 u100 100),Z884,Z884⟩,⟨Z1914,Z6976,Z1914,Z1914⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z343 7),Z4952,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5656 u48 48) u100 100) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z7256 u28 28) u92 92),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3373⟩,⟨⟨Z514,(R Z5250 u100 100),Z514,Z514⟩,⟨Z1322,Z5750,Z1322,Z1322⟩,⟨(R u126 (R u110 Z2380 110) 126),(R (R Z7594 u28 28) u92 92),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3651⟩,⟨⟨(R u110 Z687 110),Z5410,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u65 Z1698 65),Z5868,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2703 116),(R Z7795 u95 95),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4530,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z742 71),(R Z5444 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,(R (R (R Z6839 u28 28) u92 92) u95 95),Z1746,Z1746⟩,Z2825⟩,⟨⟨Z267,(R (R Z4819 u48 48) u112 112),Z267,Z267⟩,⟨(R u84 Z948 84),Z5574,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u110 Z1961 110),(R Z7059 u95 95),(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u57 (R u43 Z3032 43) 57)⟩,⟨⟨(R u65 Z421 65),(R Z4998 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),(R Z5685 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u110 Z2173 110),(R (R Z7401 u28 28) u92 92),(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3427⟩,⟨⟨Z574,(R (R Z5297 u48 48) u112 112),Z574,Z574⟩,⟨Z1464,Z5786,Z1464,Z1464⟩,⟨Z2507,(R (R Z7692 u28 28) u92 92),Z2507,Z2507⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4649 u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z796,Z5472,Z796,Z796⟩,⟨(R Z1814 u100 100),Z6859,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2855⟩,⟨⟨(R u7 Z302 7),Z4851,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1044,Z5598,Z1044,Z1044⟩,⟨(R u71 Z2007 71),(R (R Z7129 u28 28) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z457,(R (R Z5040 u48 48) u112 112),Z457,Z457⟩,⟨(R u84 Z1220 84),(R Z5701 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u43 Z2244 43),(R Z7458 u95 95),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3501⟩,⟨⟨Z618,(R Z5328 u100 100),Z618,Z618⟩,⟨Z1559,(R (R Z5839 u48 48) u112 112),Z1559,Z1559⟩,⟨Z2556,(R (R Z7747 u28 28) u92 92),Z2556,Z2556⟩,(R (R Z4096 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4674,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z849 65),Z5506,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,(R Z6923 u95 95),Z1876,Z1876⟩,Z2878⟩,⟨⟨(R u71 Z331 71),Z4892,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1077,(R (R Z5637 u48 48) u112 112),Z1077,Z1077⟩,⟨(R Z2054 u48 48),(R (R Z7205 u28 28) u92 92),(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3321⟩,⟨⟨Z487,Z5221,Z487,Z487⟩,⟨(R u121 Z1270 121),(R (R Z5733 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2310,(R Z7536 u95 95),Z2310,Z2310⟩,Z3611⟩,⟨⟨Z654,Z5377,Z654,Z654⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z5855,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u116 Z2640 116),(R Z7771 u95 95),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4320⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4779,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z892 84),(R Z5531 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1923,(R (R Z6993 u28 28) u92 92),Z1923,Z1923⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z363 71),(R (R Z4959 u48 48) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5660 u100 100),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),Z7275,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3380⟩,⟨⟨(R Z541 u107 107),(R Z5257 u100 100),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5766,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7639,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3668⟩,⟨⟨(R u110 Z696 110),Z5420,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u65 Z1704 65),(R (R Z6721 u28 28) u92 92),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7823,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z4456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4474 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z713 7),Z5429,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1718,Z6744,Z1718,Z1718⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7834,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u84 Z184 84),Z4794,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z903 84),Z5545,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1937,(R (R Z6998 u28 28) u92 92),Z1937,Z1937⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z4972 u48 48) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),(R Z5666 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,(R (R Z7322 u28 28) u92 92),Z2151,Z2151⟩,Z3388⟩,⟨⟨Z547,Z5271,Z547,Z547⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5772 u48 48) u112 112),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u43 Z2413 43),(R (R Z7649 u28 28) u92 92),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4563 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z761,(R Z5451 u100 100),Z761,Z761⟩,⟨(R Z1761 u100 100),(R (R Z6844 u28 28) u92 92),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2830⟩,⟨⟨Z285,(R Z4838 u100 100),Z285,Z285⟩,⟨(R u84 Z999 84),Z5582,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1977,Z7075,Z1977,Z1977⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z430 65),Z5010,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1197,(R (R (R Z5690 u48 48) u100 100) u112 112),Z1197,Z1197⟩,⟨(R u43 Z2194 43),Z7430,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3446⟩,⟨⟨Z583,Z5310,Z583,Z583⟩,⟨Z1490,(R (R Z5819 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u57 Z2524 57),(R (R (R Z7734 u28 28) u92 92) u95 95),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R Z4023 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4654 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z807 u112 112),(R (R Z5490 u48 48) u112 112),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1820,Z6875,Z1820,Z1820⟩,Z2862⟩,⟨⟨(R u71 Z319 71),Z4865,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1054,Z5611,Z1054,Z1054⟩,⟨(R u71 Z2018 71),(R (R Z7136 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z464,Z5050,Z464,Z464⟩,⟨(R u84 Z1226 84),(R Z5706 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2252 43),Z7508,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3519⟩,⟨⟨Z631,(R Z5352 u100 100),Z631,Z631⟩,⟨Z1574,(R (R Z5844 u48 48) u112 112),Z1574,Z1574⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7753 u28 28) u92 92),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4204⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4716,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z859,Z5515,Z859,Z859⟩,⟨Z1894,Z6939,Z1894,Z1894⟩,(R u116 Z2910 116)⟩,⟨⟨(R u7 Z336 7),(R Z4925 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5645,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R (R Z7248 u28 28) u92 92) u95 95),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3351⟩,⟨⟨Z492,(R Z5235 u100 100),Z492,Z492⟩,⟨(R u121 Z1279 121),Z5738,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z2325 110),(R (R Z7578 u28 28) u92 92),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3637⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5397 u48 48) u112 112),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1666 1),Z5860,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,(R Z7779 u95 95),Z2665,Z2665⟩,(R (R Z4344 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4487 u48 48) u100 100) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z720 7),(R (R Z5436 u48 48) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,(R (R Z6769 u28 28) u92 92),Z1726,Z1726⟩,Z2758⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4800,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z909,(R (R Z5559 u48 48) u112 112),Z909,Z909⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7006 u95 95),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u57 Z3019 57)⟩,⟨⟨Z387,(R (R Z4984 u48 48) u112 112),Z387,Z387⟩,⟨(R u7 Z1146 7),(R Z5670 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z7357 u28 28) u92 92),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3415⟩,⟨⟨Z553,(R (R Z5285 u48 48) u112 112),Z553,Z553⟩,⟨(R (R Z1388 u92 92) u95 95),Z5779,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2443,(R Z7656 u95 95),Z2443,Z2443⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4584,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z780 u48 48),(R (R Z5457 u48 48) u112 112),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1765,(R Z6849 u95 95),Z1765,Z1765⟩,Z2839⟩,⟨⟨Z292,(R Z4843 u100 100),Z292,Z292⟩,⟨(R u84 Z1008 84),(R Z5588 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1987 7),Z7099,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3069 u107 107)⟩,⟨⟨Z443,Z5019,Z443,Z443⟩,⟨Z1206,(R Z5694 u100 100),Z1206,Z1206⟩,⟨(R u43 Z2204 43),(R (R Z7445 u28 28) u92 92),(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3470⟩,⟨⟨(R Z593 u92 92),Z5317,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5825,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),(R (R (R Z7738 u28 28) u92 92) u95 95),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4661 u48 48) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z811,Z5494,Z811,Z811⟩,⟨Z1827,Z6894,Z1827,Z1827⟩,Z2866⟩,⟨⟨(R u71 Z324 71),Z4881,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1067,(R (R Z5625 u48 48) u112 112),Z1067,Z1067⟩,⟨(R u71 Z2023 71),Z7146,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,⟨⟨Z478,(R Z5196 u100 100),Z478,Z478⟩,⟨(R u57 Z1239 57),Z5712,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R Z7524 u28 28) u92 92),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3546⟩,⟨⟨Z646,(R Z5358 u100 100),Z646,Z646⟩,⟨Z1606,(R (R Z5848 u48 48) u112 112),Z1606,Z1606⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z7759 u28 28) u92 92),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4739 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z881,(R Z5522 u100 100),Z881,Z881⟩,⟨Z1905,(R (R Z6961 u28 28) u92 92),Z1905,Z1905⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u7 Z340 7),Z4947,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1105,Z5652,Z1105,Z1105⟩,⟨Z2083,(R (R Z7252 u28 28) u92 92),Z2083,Z2083⟩,Z3357⟩,⟨⟨Z499,Z5245,Z499,Z499⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5745,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2336,(R (R Z7591 u28 28) u92 92),Z2336,Z2336⟩,Z3644⟩,⟨⟨(R u110 Z682 110),(R (R Z5401 u48 48) u112 112),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u65 Z1692 65),Z5865,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2697 116),(R Z7790 u95 95),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4508 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z733 71),Z5441,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1735,(R (R Z6808 u28 28) u92 92),Z1735,Z1735⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4812,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z940 u20 20),(R (R Z5569 u48 48) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u110 Z1955 110),Z7045,(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4995 u48 48) u100 100) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),(R Z5682 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u110 Z2167 110),(R Z7367 u95 95),(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3422⟩,⟨⟨Z561,(R (R Z5294 u48 48) u112 112),Z561,Z561⟩,⟨(R (R Z1392 u92 92) u95 95),Z5783,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R Z2451 u112 112),(R (R (R Z7688 u28 28) u92 92) u95 95),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4643,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z787,(R (R Z5466 u48 48) u112 112),Z787,Z787⟩,⟨(R u43 Z1782 43),(R Z6855 u95 95),(R u43 Z1782 43),(R u43 Z1782 43)⟩,Z2852⟩,⟨⟨Z296,(R Z4847 u100 100),Z296,Z296⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5595 u100 100),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1995 7),Z7120,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z453,(R (R Z5037 u48 48) u112 112),Z453,Z453⟩,⟨(R u84 Z1213 84),(R Z5698 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R u43 Z2212 43) u171 171),(R (R Z7450 u28 28) u92 92),(R (R u43 Z2212 43) u171 171),(R (R u43 Z2212 43) u171 171)⟩,Z3489⟩,⟨⟨(R Z598 u92 92),Z5322,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1556,Z5835,Z1556,Z1556⟩,⟨(R u121 Z2548 121),(R (R Z7743 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4668 u48 48) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z843 65),Z5500,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,(R (R Z6907 u28 28) u92 92),Z1836,Z1836⟩,Z2874⟩,⟨⟨(R u71 Z328 71),(R (R Z4886 u48 48) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1074,(R (R Z5634 u48 48) u112 112),Z1074,Z1074⟩,⟨Z2042,(R (R Z7192 u28 28) u92 92),Z2042,Z2042⟩,Z3317⟩,⟨⟨Z483,(R (R Z5215 u48 48) u112 112),Z483,Z483⟩,⟨(R u57 Z1248 57),(R (R Z5725 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2293 u100 100) u107 107) u112 112),(R (R Z7530 u28 28) u92 92),(R (R (R Z2293 u100 100) u107 107) u112 112),(R (R (R Z2293 u100 100) u107 107) u112 112)⟩,Z3608⟩,⟨⟨Z651,Z5371,Z651,Z651⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5852 u48 48) u112 112),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2634 u52 52) u179 179),(R (R Z7765 u28 28) u92 92),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,Z4284⟩⟩,⟨⟨⟨Z141,(R Z4772 u100 100),Z141,Z141⟩,⟨(R Z885 u20 20),(R Z5528 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1919,Z6978,Z1919,Z1919⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z344 7),Z4953,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5657 u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),(R Z7258 u95 95),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3375⟩,⟨⟨Z522,(R (R (R Z5251 u48 48) u100 100) u112 112),Z522,Z522⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5752,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R (R Z7596 u28 28) u92 92),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3661⟩,⟨⟨Z689,Z5415,Z689,Z689⟩,⟨(R u65 Z1700 65),Z5869,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7798,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4545,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z746 71),(R (R (R Z5447 u48 48) u100 100) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,(R (R Z6840 u28 28) u92 92),Z1757,Z1757⟩,Z2826⟩,⟨⟨Z268,Z4824,Z268,Z268⟩,⟨(R u84 Z952 84),Z5575,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1963,Z7060,Z1963,Z1963⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z422 65),(R Z4999 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,(R Z5686 u100 100),Z1182,Z1182⟩,⟨(R u110 Z2175 110),Z7407,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3428⟩,⟨⟨Z576,Z5300,Z576,Z576⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5787,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2509 57),(R (R Z7693 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z3947 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4650 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z798,(R (R Z5481 u48 48) u112 112),Z798,Z798⟩,⟨(R (R Z1815 u100 100) u107 107),Z6864,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z2856⟩,⟨⟨(R u7 Z304 7),(R (R Z4852 u48 48) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1046,Z5602,Z1046,Z1046⟩,⟨(R u71 Z2010 71),(R (R Z7130 u28 28) u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3211⟩,⟨⟨Z459,(R (R Z5041 u48 48) u112 112),Z459,Z459⟩,⟨(R u84 Z1221 84),(R Z5702 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u43 Z2245 43),Z7471,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3503⟩,⟨⟨Z620,(R (R Z5333 u48 48) u112 112),Z620,Z620⟩,⟨Z1560,(R (R Z5840 u48 48) u112 112),Z1560,Z1560⟩,⟨Z2560,(R (R Z7748 u28 28) u92 92),Z2560,Z2560⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4683,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z851 65),Z5508,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z6925,Z1879,Z1879⟩,Z2888⟩,⟨⟨(R u71 Z332 71),Z4896,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1079,Z5638,Z1079,Z1079⟩,⟨(R Z2055 u48 48),(R (R Z7217 u28 28) u92 92),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3323⟩,⟨⟨Z488,Z5222,Z488,Z488⟩,⟨(R u121 Z1271 121),(R (R Z5734 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7538 u95 95),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3613⟩,⟨⟨Z657,Z5379,Z657,Z657⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5856,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u116 Z2642 116),(R Z7772 u95 95),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4781,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z894 84),Z5532,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1924,(R (R Z6994 u28 28) u92 92),Z1924,Z1924⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z364 71),Z4964,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,(R Z5661 u100 100),Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z7283,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382⟩,⟨⟨(R Z543 u107 107),Z5258,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5768 u48 48) u112 112),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R (R Z7644 u28 28) u92 92),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3670⟩,⟨⟨(R Z699 u94 94),Z5421,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1706,(R (R Z6738 u28 28) u92 92),Z1706,Z1706⟩,⟨Z2719,Z7824,Z2719,Z2719⟩,Z4464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4476 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z714 7),(R Z5431 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1720,(R (R Z6754 u28 28) u92 92),Z1720,Z1720⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7843,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z189 u100 100),Z4796,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z904 84),Z5548,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z7000 u28 28) u92 92),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z369 71),Z4977,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),(R Z5667 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z7353 u28 28) u92 92) u95 95),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3390⟩,⟨⟨Z548,Z5274,Z548,Z548⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5773 u48 48) u112 112),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2417,(R (R Z7651 u28 28) u92 92),Z2417,Z2417⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4564 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z770,(R Z5452 u100 100),Z770,Z770⟩,⟨(R Z1762 u100 100),(R (R Z6845 u28 28) u92 92),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2832⟩,⟨⟨Z287,(R Z4839 u100 100),Z287,Z287⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5584,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1981 7),Z7078,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z5014 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1202,(R (R (R Z5691 u48 48) u100 100) u112 112),Z1202,Z1202⟩,⟨(R u43 Z2196 43),(R (R Z7434 u28 28) u92 92),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3447⟩,⟨⟨Z585,Z5312,Z585,Z585⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z5820 u48 48) u112 112),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u57 Z2525 57),(R (R (R Z7735 u28 28) u92 92) u95 95),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R (R Z4024 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4655 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z808 u112 112),(R (R Z5491 u48 48) u112 112),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1822,Z6878,Z1822,Z1822⟩,Z2863⟩,⟨⟨(R u71 Z320 71),Z4866,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1058,Z5613,Z1058,Z1058⟩,⟨(R u71 Z2019 71),(R Z7141 u95 95),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨Z469,Z5052,Z469,Z469⟩,⟨(R u84 Z1227 84),(R Z5707 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2256,Z7518,Z2256,Z2256⟩,Z3521⟩,⟨⟨Z635,(R Z5355 u100 100),Z635,Z635⟩,⟨Z1577,(R (R Z5845 u48 48) u112 112),Z1577,Z1577⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z7754 u28 28) u92 92),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4205 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4724,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z864,Z5516,Z864,Z864⟩,⟨Z1900,Z6942,Z1900,Z1900⟩,(R u116 Z2911 116)⟩,⟨⟨(R u7 Z337 7),Z4932,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5646,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z2079 u100 100),(R (R Z7249 u28 28) u92 92),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3352⟩,⟨⟨Z493,Z5236,Z493,Z493⟩,⟨(R u121 Z1280 121),Z5741,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 Z2330 110),(R (R (R Z7588 u28 28) u92 92) u95 95),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3639⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5398 u48 48) u112 112),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1668 1),Z5861,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2693 116),(R Z7781 u95 95),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4488 u48 48) u100 100) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z722 7),Z5437,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,(R (R Z6783 u28 28) u92 92),Z1729,Z1729⟩,Z2761⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4801 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z915,(R (R Z5566 u48 48) u112 112),Z915,Z915⟩,⟨Z1951,(R Z7008 u95 95),Z1951,Z1951⟩,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z389 1),Z4989,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),(R Z5671 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z7358 u28 28) u92 92),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3417⟩,⟨⟨Z555,Z5290,Z555,Z555⟩,⟨(R (R Z1389 u92 92) u95 95),Z5780,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z7657 u95 95),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4622 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z782 u48 48),Z5458,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u43 Z1767 43),(R Z6851 u95 95),(R u43 Z1767 43),(R u43 Z1767 43)⟩,Z2840⟩,⟨⟨Z293,(R Z4844 u100 100),Z293,Z293⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z5591 u48 48) u100 100) u112 112),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1990 7),(R (R Z7108 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3071⟩,⟨⟨Z446,(R (R Z5029 u48 48) u112 112),Z446,Z446⟩,⟨(R Z1207 u20 20),(R Z5695 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u43 Z2207 43),(R (R Z7446 u28 28) u92 92),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3471⟩,⟨⟨(R Z595 u92 92),Z5319,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5826,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u121 Z2542 121),(R (R (R Z7740 u28 28) u92 92) u95 95),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4665 u48 48) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z814 1),Z5496,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,Z6903,Z1829,Z1829⟩,Z2868⟩,⟨⟨(R u71 Z325 71),(R (R Z4883 u48 48) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1070,Z5630,Z1070,Z1070⟩,⟨Z2024,Z7148,Z2024,Z2024⟩,(R (R (R Z3260 u95 95) u125 125) u128 128)⟩,⟨⟨Z479,Z5206,Z479,Z479⟩,⟨(R u57 Z1242 57),Z5713,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2290 u100 100) u107 107) u112 112),(R (R Z7526 u28 28) u92 92),(R (R (R Z2290 u100 100) u107 107) u112 112),(R (R (R Z2290 u100 100) u107 107) u112 112)⟩,Z3547⟩,⟨⟨Z647,(R Z5361 u100 100),Z647,Z647⟩,⟨Z1614,(R (R Z5849 u48 48) u112 112),Z1614,Z1614⟩,⟨Z2613,(R (R Z7760 u28 28) u92 92),Z2613,Z2613⟩,Z4263⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4746,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z882,(R Z5524 u100 100),Z882,Z882⟩,⟨Z1909,(R (R Z6972 u28 28) u92 92),Z1909,Z1909⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z341 7),Z4949,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1108,(R Z5653 u100 100),Z1108,Z1108⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z7253 u28 28) u92 92),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3359⟩,⟨⟨(R u43 Z503 43),Z5246,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5746,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2339,(R (R Z7592 u28 28) u92 92),Z2339,Z2339⟩,Z3645⟩,⟨⟨Z683,(R (R Z5402 u48 48) u112 112),Z683,Z683⟩,⟨(R u65 Z1694 65),Z5866,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7791 u95 95),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4527 u48 48) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z736 71),Z5442,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1737,(R (R Z6819 u28 28) u92 92),Z1737,Z1737⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4813,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z942 u20 20),(R (R Z5570 u48 48) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1957,Z7049,Z1957,Z1957⟩,(R u57 (R u43 Z3030 43) 57)⟩,⟨⟨(R u65 Z415 65),(R Z4996 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),(R Z5683 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u110 Z2169 110),Z7398,(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3424⟩,⟨⟨Z564,(R (R Z5295 u48 48) u112 112),Z564,Z564⟩,⟨Z1447,Z5784,Z1447,Z1447⟩,⟨(R (R Z2452 u107 107) u112 112),(R (R Z7689 u28 28) u92 92),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4644,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z790,Z5470,Z790,Z790⟩,⟨Z1788,Z6856,Z1788,Z1788⟩,Z2853⟩,⟨⟨Z297,(R Z4848 u100 100),Z297,Z297⟩,⟨Z1023,(R Z5596 u100 100),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z7124,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z454,(R (R Z5038 u48 48) u112 112),Z454,Z454⟩,⟨(R u84 Z1215 84),(R Z5699 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R u43 Z2213 43) u171 171),(R (R Z7452 u28 28) u92 92),(R (R u43 Z2213 43) u171 171),(R (R u43 Z2213 43) u171 171)⟩,Z3498⟩,⟨⟨Z599,Z5324,Z599,Z599⟩,⟨Z1557,Z5837,Z1557,Z1557⟩,⟨(R u121 Z2550 121),(R (R Z7744 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4671 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z845 65),Z5502,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z6920,Z1871,Z1871⟩,Z2875⟩,⟨⟨(R u71 Z329 71),(R (R Z4887 u48 48) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1075,(R (R Z5635 u48 48) u112 112),Z1075,Z1075⟩,⟨(R Z2052 u48 48),Z7203,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3318⟩,⟨⟨Z485,Z5219,Z485,Z485⟩,⟨(R u121 Z1265 121),Z5730,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2294 u100 100) u112 112),(R Z7531 u95 95),(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,Z3609⟩,⟨⟨Z652,Z5372,Z652,Z652⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),Z5853,(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R (R Z2635 u52 52) u179 179),(R (R Z7767 u28 28) u92 92),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,Z4303⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4773,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z887 u20 20),(R Z5529 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1920,(R (R Z6982 u28 28) u92 92),Z1920,Z1920⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z361 71),(R Z4954 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5658 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),(R Z7261 u95 95),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3376⟩,⟨⟨Z525,(R Z5252 u100 100),Z525,Z525⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5761 u48 48) u112 112),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7624,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3663⟩,⟨⟨(R u110 Z691 110),Z5417,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u65 Z1701 65),Z5871,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7799,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R (R Z4443 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4548,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z749 71),(R Z5448 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,(R (R Z6841 u28 28) u92 92),Z1758,Z1758⟩,Z2827⟩,⟨⟨Z269,Z4825,Z269,Z269⟩,⟨Z958,Z5576,Z958,Z958⟩,⟨(R u110 Z1965 110),Z7061,(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R u57 (R u43 Z3034 43) 57)⟩,⟨⟨(R u65 Z424 65),(R Z5000 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1184,(R (R (R Z5687 u48 48) u100 100) u112 112),Z1184,Z1184⟩,⟨Z2177,Z7411,Z2177,Z2177⟩,Z3441⟩,⟨⟨Z577,Z5301,Z577,Z577⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5788,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2512 57),(R (R Z7694 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3973⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4651 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z801,Z5486,Z801,Z801⟩,⟨(R (R Z1816 u100 100) u107 107),Z6865,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z2858⟩,⟨⟨(R u7 Z314 7),Z4857,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1049,Z5603,Z1049,Z1049⟩,⟨(R u71 Z2012 71),(R (R Z7132 u28 28) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3231⟩,⟨⟨Z460,Z5042,Z460,Z460⟩,⟨Z1223,(R Z5703 u100 100),Z1223,Z1223⟩,⟨(R u43 Z2246 43),Z7479,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3505⟩,⟨⟨Z621,(R Z5340 u100 100),Z621,Z621⟩,⟨Z1563,(R (R Z5841 u48 48) u112 112),Z1563,Z1563⟩,⟨Z2570,(R (R Z7749 u28 28) u92 92),Z2570,Z2570⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4688,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z853 65),(R Z5509 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,Z6933,Z1885,Z1885⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z333 71),Z4897,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1082,Z5641,Z1082,Z1082⟩,⟨Z2059,Z7227,Z2059,Z2059⟩,Z3325⟩,⟨⟨Z489,(R Z5223 u100 100),Z489,Z489⟩,⟨(R u121 Z1274 121),(R (R Z5735 u48 48) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7548,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3632⟩,⟨⟨Z663,Z5380,Z663,Z663⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5857,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u116 Z2644 116),(R Z7775 u95 95),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4340⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4782,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z897,(R (R Z5535 u48 48) u112 112),Z897,Z897⟩,⟨Z1925,(R (R Z6995 u28 28) u92 92),Z1925,Z1925⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z365 71),Z4965,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),(R Z5662 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2131 u107 107),(R (R Z7297 u28 28) u92 92),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3384⟩,⟨⟨(R Z544 u107 107),Z5266,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1341,(R (R Z5769 u48 48) u112 112),Z1341,Z1341⟩,⟨(R (R u110 Z2396 110) u112 112),(R (R Z7645 u28 28) u92 92),(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩,Z3689⟩,⟨⟨Z705,(R (R Z5424 u48 48) u112 112),Z705,Z705⟩,⟨Z1712,(R Z6739 u95 95),Z1712,Z1712⟩,⟨Z2731,Z7826,Z2731,Z2731⟩,Z4468⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4485 u48 48) u100 100) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z716 7),Z5432,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R Z6755 u95 95),Z1723,Z1723⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4797,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z905 84),Z5549,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7001 u95 95),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z370 71),Z4978,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),(R Z5668 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z7354 u28 28) u92 92),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3412⟩,⟨⟨Z550,Z5275,Z550,Z550⟩,⟨Z1381,Z5776,Z1381,Z1381⟩,⟨(R u43 Z2418 43),(R Z7652 u95 95),(R u43 Z2418 43),(R u43 Z2418 43)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z772,(R Z5453 u100 100),Z772,Z772⟩,⟨Z1763,(R (R Z6847 u28 28) u92 92),Z1763,Z1763⟩,Z2834⟩,⟨⟨Z289,(R Z4841 u100 100),Z289,Z289⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5586,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1984 7),(R (R Z7085 u28 28) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3057 121)⟩,⟨⟨Z436,Z5016,Z436,Z436⟩,⟨(R Z1203 u20 20),(R (R (R Z5692 u48 48) u100 100) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2198 43),Z7440,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3449⟩,⟨⟨Z587,(R Z5315 u100 100),Z587,Z587⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z5821 u48 48) u112 112),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u121 Z2535 121),(R (R (R Z7736 u28 28) u92 92) u95 95),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4659 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z809 u112 112),(R (R Z5492 u48 48) u112 112),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1823,(R (R Z6891 u28 28) u92 92),Z1823,Z1823⟩,Z2864⟩,⟨⟨(R u71 Z321 71),(R (R Z4876 u48 48) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1062,Z5615,Z1062,Z1062⟩,⟨(R u71 Z2021 71),(R Z7142 u95 95),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3254⟩,⟨⟨Z472,Z5054,Z472,Z472⟩,⟨Z1232,Z5709,Z1232,Z1232⟩,⟨Z2258,(R (R (R Z7522 u28 28) u92 92) u95 95),Z2258,Z2258⟩,Z3524⟩,⟨⟨Z641,(R (R (R Z5356 u48 48) u100 100) u112 112),Z641,Z641⟩,⟨Z1578,(R (R Z5846 u48 48) u112 112),Z1578,Z1578⟩,⟨(R u116 Z2589 116),(R (R Z7755 u28 28) u92 92),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R (R Z4227 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4729,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z869,Z5519,Z869,Z869⟩,⟨Z1902,Z6943,Z1902,Z1902⟩,Z2914⟩,⟨⟨(R u7 Z338 7),Z4935,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5648,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z7250 u28 28) u92 92),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3353⟩,⟨⟨Z496,Z5237,Z496,Z496⟩,⟨Z1288,Z5742,Z1288,Z1288⟩,⟨Z2332,(R (R Z7589 u28 28) u92 92),Z2332,Z2332⟩,Z3641⟩,⟨⟨Z679,(R (R Z5399 u48 48) u112 112),Z679,Z679⟩,⟨(R u1 Z1672 1),Z5862,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2694 116),(R Z7787 u95 95),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4490 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z723 7),Z5438,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1732,(R (R Z6796 u28 28) u92 92),Z1732,Z1732⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4806 u48 48) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z917,(R (R Z5567 u48 48) u112 112),Z917,Z917⟩,⟨(R u110 Z1952 110),(R (R Z7043 u28 28) u92 92),(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u57 (R u43 Z3021 43) 57)⟩,⟨⟨(R u1 Z392 1),Z4990,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),(R (R (R Z5680 u48 48) u100 100) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,(R (R Z7359 u28 28) u92 92),Z2164,Z2164⟩,Z3418⟩,⟨⟨Z557,(R (R Z5292 u48 48) u112 112),Z557,Z557⟩,⟨(R (R Z1390 u92 92) u95 95),Z5781,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7659 u95 95),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4623 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z783 u48 48),Z5462,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u43 Z1770 43),(R Z6852 u95 95),(R u43 Z1770 43),(R u43 Z1770 43)⟩,Z2848⟩,⟨⟨Z294,(R Z4845 u100 100),Z294,Z294⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5592 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1992 7),Z7110,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z450,Z5034,Z450,Z450⟩,⟨(R u84 Z1209 84),(R Z5696 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u43 Z2209 43),(R (R Z7448 u28 28) u92 92),(R u43 Z2209 43),(R u43 Z2209 43)⟩,Z3472⟩,⟨⟨(R Z596 u92 92),(R (R Z5320 u48 48) u112 112),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1554,Z5830,Z1554,Z1554⟩,⟨(R u121 Z2544 121),(R (R Z7741 u28 28) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4059⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4666 u48 48) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z817 1),Z5497,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,Z6905,Z1831,Z1831⟩,Z2872⟩,⟨⟨(R u71 Z326 71),(R (R Z4884 u48 48) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1072,(R (R Z5632 u48 48) u112 112),Z1072,Z1072⟩,⟨Z2030,Z7151,Z2030,Z2030⟩,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨⟨Z480,Z5208,Z480,Z480⟩,⟨(R u57 Z1244 57),Z5714,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2291 u107 107) u112 112),(R (R Z7527 u28 28) u92 92),(R (R Z2291 u107 107) u112 112),(R (R Z2291 u107 107) u112 112)⟩,Z3548⟩,⟨⟨Z649,(R Z5362 u100 100),Z649,Z649⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5850 u48 48) u112 112),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2626,(R (R Z7762 u28 28) u92 92),Z2626,Z2626⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4748,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z883,(R (R (R Z5525 u48 48) u100 100) u112 112),Z883,Z883⟩,⟨Z1911,Z6974,Z1911,Z1911⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z342 7),Z4950,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1114,(R Z5655 u100 100),Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R (R Z7254 u28 28) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3372⟩,⟨⟨(R u43 Z512 43),(R Z5247 u100 100),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5748,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2347 u125 125),(R (R Z7593 u28 28) u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3649⟩,⟨⟨(R u110 Z685 110),Z5403,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u65 Z1695 65),Z5867,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7793 u95 95),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R Z4423 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4528 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z740 71),(R Z5443 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,(R (R Z6829 u28 28) u92 92),Z1744,Z1744⟩,(R Z2771 u125 125)⟩,⟨⟨Z247,(R Z4814 u100 100),Z247,Z247⟩,⟨(R u84 Z945 84),(R (R Z5571 u48 48) u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u110 Z1959 110),(R (R Z7058 u28 28) u92 92),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z418 65),(R Z4997 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R Z5684 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,Z7400,Z2171,Z2171⟩,Z3425⟩,⟨⟨Z573,(R (R Z5296 u48 48) u112 112),Z573,Z573⟩,⟨Z1461,Z5785,Z1461,Z1461⟩,⟨(R Z2453 u107 107),(R (R Z7690 u28 28) u92 92),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3866⟩⟩,⟨⟨⟨Z35,Z4648,Z35,Z35⟩,⟨Z795,Z5471,Z795,Z795⟩,⟨(R (R Z1813 u100 100) u107 107),Z6858,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z2854⟩,⟨⟨Z298,Z4849,Z298,Z298⟩,⟨Z1032,(R Z5597 u100 100),Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R (R (R Z7128 u28 28) u92 92) u95 95),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u116 Z3105 116)⟩,⟨⟨Z456,(R (R Z5039 u48 48) u112 112),Z456,Z456⟩,⟨(R u84 Z1219 84),(R Z5700 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2242,(R Z7457 u95 95),Z2242,Z2242⟩,Z3500⟩,⟨⟨Z609,Z5325,Z609,Z609⟩,⟨Z1558,(R (R Z5838 u48 48) u112 112),Z1558,Z1558⟩,⟨(R u121 Z2551 121),(R (R Z7745 u28 28) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z4095 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4672 u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z847 65),Z5504,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1873,(R (R Z6922 u28 28) u92 92),Z1873,Z1873⟩,Z2876⟩,⟨⟨(R u71 Z330 71),(R (R Z4888 u48 48) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1076,(R (R Z5636 u48 48) u112 112),Z1076,Z1076⟩,⟨Z2053,Z7204,Z2053,Z2053⟩,Z3319⟩,⟨⟨Z486,Z5220,Z486,Z486⟩,⟨(R u121 Z1268 121),(R (R Z5732 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,(R Z7534 u95 95),Z2295,Z2295⟩,Z3610⟩,⟨⟨Z653,(R (R Z5375 u48 48) u112 112),Z653,Z653⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z5854,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R (R Z2637 u52 52) u179 179),(R Z7769 u95 95),(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩,Z4307⟩⟩,⟨⟨⟨Z163,(R (R Z4777 u48 48) u112 112),Z163,Z163⟩,⟨(R u84 Z891 84),(R Z5530 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1921,Z6988,Z1921,Z1921⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z362 71),Z4956,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5659 u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),(R Z7264 u95 95),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3378⟩,⟨⟨Z540,(R Z5256 u100 100),Z540,Z540⟩,⟨(R (R Z1338 u92 92) u122 122),Z5763,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R (R Z7633 u28 28) u92 92),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3665⟩,⟨⟨(R u110 Z693 110),(R Z5419 u100 100),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u65 Z1703 65),Z5872,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7808,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4561 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z754 u95 95),(R Z5449 u100 100),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R Z1759 u100 100),(R (R Z6842 u28 28) u92 92),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2828⟩,⟨⟨Z270,Z4836,Z270,Z270⟩,⟨Z969,Z5579,Z969,Z969⟩,⟨(R u110 Z1968 110),(R (R Z7072 u28 28) u92 92),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z5005 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1191,(R (R (R Z5688 u48 48) u100 100) u112 112),Z1191,Z1191⟩,⟨(R u110 Z2180 110),(R (R Z7413 u28 28) u92 92),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3443⟩,⟨⟨Z579,Z5303,Z579,Z579⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5817 u48 48) u112 112),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2515 57),(R (R Z7696 u28 28) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4652 u48 48) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z805,(R (R Z5488 u48 48) u112 112),Z805,Z805⟩,⟨(R Z1817 u107 107),Z6866,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2859⟩,⟨⟨(R u7 Z317 7),(R (R Z4861 u48 48) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1051,Z5606,Z1051,Z1051⟩,⟨(R u71 Z2013 71),(R (R Z7133 u28 28) u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z461,Z5045,Z461,Z461⟩,⟨Z1224,(R Z5704 u100 100),Z1224,Z1224⟩,⟨(R u43 Z2250 43),(R (R Z7491 u28 28) u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3506⟩,⟨⟨Z623,Z5341,Z623,Z623⟩,⟨Z1564,(R (R Z5842 u48 48) u112 112),Z1564,Z1564⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z7750 u28 28) u92 92),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4692,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z854 65),Z5510,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,(R (R Z6936 u28 28) u92 92),Z1888,Z1888⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z334,Z4899,Z334,Z334⟩,⟨Z1088,Z5642,Z1088,Z1088⟩,⟨Z2072,Z7235,Z2072,Z2072⟩,Z3326⟩,⟨⟨Z490,Z5233,Z490,Z490⟩,⟨(R u121 Z1276 121),(R (R Z5736 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7557,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3633⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5390 u48 48) u112 112),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1659,Z5858,Z1659,Z1659⟩,⟨(R u116 Z2645 116),(R Z7777 u95 95),(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R (R Z4342 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4783,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z901 84),Z5540,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1928,(R (R Z6996 u28 28) u92 92),Z1928,Z1928⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z366 71),Z4966,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),(R Z5664 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R Z7298 u95 95),Z2136,Z2136⟩,Z3385⟩,⟨⟨(R Z545 u107 107),Z5267,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1358,(R (R Z5770 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2401,(R (R Z7647 u28 28) u92 92),Z2401,Z2401⟩,Z3690⟩,⟨⟨(R u7 Z707 7),Z5425,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1714,Z6740,Z1714,Z1714⟩,⟨Z2735,Z7827,Z2735,Z2735⟩,(R Z4470 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31472 ok31472)
