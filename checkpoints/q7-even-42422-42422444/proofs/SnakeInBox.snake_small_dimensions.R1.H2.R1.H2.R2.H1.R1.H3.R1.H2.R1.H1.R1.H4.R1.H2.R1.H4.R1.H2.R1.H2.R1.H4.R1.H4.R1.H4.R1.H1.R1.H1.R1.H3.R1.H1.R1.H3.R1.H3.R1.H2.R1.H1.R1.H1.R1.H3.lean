import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s38466 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 57349) (lf 57349)) (node (lf 10671579287) (lf 8412634115505134338072) (lf 10671579287) (lf 10671579287)) (node (lf 106115288703129) (lf 1103496267310956556) (lf 106115288703129) (lf 106115288703129)) (node (lf 5906251844) (lf 8781541968785162420236) (lf 5906251844) (lf 5906251844))) (node (node (lf 13490069641) (lf 3244383) (lf 13490069641) (lf 13490069641)) (node (lf 15369412773) (lf 8043645201829859950636) (lf 15369412773) (lf 15369412773)) (node (lf 141300197695665) (lf 1103486373450989606) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181459523) (lf 7453178242589612261398) (lf 7181459523) (lf 7181459523))) (node (node (lf 5435957261) (lf 981883684142137396) (lf 5435957261) (lf 5435957261)) (node (lf 26391299309604) (lf 9150449851752004452406) (lf 26391299309604) (lf 26391299309604)) (node (lf 40136939708425) (lf 8190984947447971807240) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962059) (lf 7674638252865355120666) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 48930482233353) (lf 1053962168901124186) (lf 48930482233353) (lf 48930482233353)) (node (lf 16174686353) (lf 8855355999663247949896) (lf 16174686353) (lf 16174686353)) (node (lf 1062963875027697860) (lf 675616911396077580) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 974931) (lf 936842186887659562) (lf 974931) (lf 974931)))) (node (node (node (lf 1335429) (lf 3277083) (lf 1335429) (lf 1335429)) (node (lf 88521357631641) (lf 9150359765465805717532) (lf 88521357631641) (lf 88521357631641)) (node (lf 32438948806682) (lf 16442392596) (lf 32438948806682) (lf 32438948806682)) (node (lf 729113) (lf 792718200033984532) (lf 729113) (lf 729113))) (node (node (lf 81000833945388945089052676) (lf 702645114081869848) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8486322024707295297670) (lf 9150620983040286703660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161584323) (lf 134702523875376) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 7453232285785140805654) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14027202705) (lf 981884783653765174) (lf 14027202705) (lf 14027202705)) (node (lf 1062946280693858444) (lf 9150611981338590085174) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912455598217) (lf 6272568599774962565128) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676941) (lf 747685504979615776) (lf 15906676941) (lf 15906676941))) (node (node (lf 50031738707987) (lf 1080992560946429963) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282388643) (lf 9150566957436944203852) (lf 12282388643) (lf 12282388643)) (node (lf 7449862223) (lf 5682272791614206427148) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 111063023157322) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 4630585349) (lf 4630585349)) (node (lf 3422855203) (lf 8855301932278463594524) (lf 3422855203) (lf 3422855203)) (node (lf 34638576148511) (lf 1103489671180615706) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245001371) (lf 999887084514967572) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 7527046280383705464964) (lf 1116976279800709144) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450121) (lf 8412580087702768582708) (lf 1450121) (lf 1450121)) (node (lf 6778626117) (lf 1103490773108179006) (lf 6778626117) (lf 6778626117)) (node (lf 131407143297191) (lf 101165136805910) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 29139004497941) (lf 918839882200645643) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 9150503897146556252218) (lf 11745452199) (lf 11745452199)) (node (lf 113813212455107) (lf 8781343808202534502408) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192090855) (lf 891802892078989348) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 8043618171440365453450) (lf 8412490000317058220056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1499191) (lf 9150666049822886068324) (lf 1499191) (lf 1499191)) (node (lf 7583965261) (lf 7674539165976971395084) (lf 7583965261) (lf 7583965261)) (lf 16040845503))) (node (node (node (lf 319495) (lf 3162439) (lf 319495) (lf 319495)) (node (lf 29140078338053) (lf 9150611967044938924060) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819325087) (lf 1103512761327796256) (lf 12819325087) (lf 12819325087)) (node (lf 1826975) (lf 936845484885409812) (lf 1826975) (lf 1826975))) (node (node (lf 1433745) (lf 810742500255236140) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 8855419039062914973748) (lf 102815948431523) (lf 102815948431523)) (node (lf 12027628456416746422278) (lf 134703731114058) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16712081609) (lf 6272640667264605274138) (lf 16712081609) (lf 16712081609))) (node (node (lf 100615985504407) (lf 1080973871060746312) (lf 100615985504407) (lf 100615985504407)) (node (lf 11216124835161333678096) (lf 8855355995265201438784) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 44535388921925) (lf 8781442887394336833544) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584202832) (lf 999900283486847014) (lf 7584202832) (lf 7584202832))) (node (node (lf 10738704524) (lf 7379535382582227583000) (lf 10738704524) (lf 10738704524)) (node (lf 855785096552530086) (lf 1103496267042521096) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1080978823360086160) (lf 7674611223571009454092) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3252619)))) (node (node (node (node (lf 548869) (lf 3260687) (lf 548869) (lf 548869)) (node (lf 14966579351) (lf 8855419023669752184856) (lf 14966579351) (lf 14966579351)) (node (lf 136901614280857) (lf 134700240912404) (lf 136901614280857) (lf 136901614280857)) (node (lf 5906137108) (lf 720658405899026452) (lf 5906137108) (lf 5906137108))) (node (node (lf 106507) (lf 3162479) (lf 106507) (lf 106507)) (node (lf 125905692565637) (lf 9150449846254446313516) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620231119008) (lf 1103496269055787046) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15369789603) (lf 6493974572352735019030) (lf 15369789603) (lf 15369789603))) (node (node (lf 3288604689) (lf 1035926877187244043) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292645) (lf 8486403093894271664182) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933703852101) (lf 720650709317615624) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071986469458690250) (lf 936849887898239002) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 101715094462601) (lf 1117012563684425818) (lf 101715094462601) (lf 101715094462601)) (node (lf 3691421747) (lf 8634058121173113978952) (lf 3691421747) (lf 3691421747)) (node (lf 1062962225558880396) (lf 747674506507747340) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 679987) (lf 909823887658270768) (lf 679987) (lf 679987)))) (node (node (node (lf 1597575) (lf 3178789) (lf 1597575) (lf 1597575)) (node (lf 106113677893785) (lf 8633886960198017777692) (lf 106113677893785) (lf 106113677893785)) (node (lf 102816351084699) (lf 1103472078725873686) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901705) (lf 909811792090447892) (lf 8120901705) (lf 8120901705))) (node (node (lf 86321394720901) (lf 810731505138958360) (lf 86321394720901) (lf 86321394720901)) (node (lf 1368229) (lf 7527091336166825705524) (lf 1368229) (lf 1368229)) (node (lf 15235342531) (lf 1103496269726875696) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 6494019608349008805910) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1812111379) (lf 1116992772206690358) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 9150666024534118629430) (lf 4228259887) (lf 4228259887)) (node (lf 1663051) (lf 7674521149379438624776) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 882793493800976416) (lf 1957999) (lf 1957999))) (node (node (lf 102815008792731) (lf 1117021359777448042) (lf 102815008792731) (lf 102815008792731)) (node (lf 6863008549520194945170) (lf 8855491109851092566092) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16040730831) (lf 7305586270103599759372) (lf 16040730831) (lf 16040730831)) (node (lf 8121139288) (lf 891817185730150462) (lf 8121139288) (lf 8121139288)))) (node (node (node (lf 2483200005) (lf 3178801) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 8412616103305648078876) (lf 12013838499) (lf 12013838499)) (node (lf 11732412989545260630046) (lf 134700509888538) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122060489179290) (lf 891802890870751252) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 385041) (lf 837755301926486044) (lf 385041) (lf 385041)) (node (lf 25841543503907) (lf 8043681235024925491252) (lf 25841543503907) (lf 25841543503907)) (node (lf 125907840311491) (lf 1103512763341062206) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892581) (lf 7674755344256643710998) (lf 1892581) (lf 1892581))) (node (node (lf 3556941829) (lf 1035933474257109003) (lf 3556941829) (lf 3556941829)) (node (lf 16040452263) (lf 8855464078357723643962) (lf 16040452263) (lf 16040452263)) (node (lf 129206375243971) (lf 7674566185375712411656) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175194343) (lf 8781415882289246978086) (lf 16175194343) (lf 16175194343))) (node (node (lf 18143888236557) (lf 7084360455804573614104) (lf 18143888236557) (lf 18143888236557)) (node (lf 65425170161703) (lf 1103458883646619656) (lf 65425170161703) (lf 65425170161703)) (node (lf 101553901283135817486237712) (lf 828750301761896460) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140753462083774))) (node (node (node (lf 1368199) (lf 3293511) (lf 1368199) (lf 1368199)) (node (lf 10773132750418740527108) (lf 9150666010240467468316) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1581121) (lf 134702523777060) (lf 1581121) (lf 1581121)) (node (lf 5973352481) (lf 114361557975060) (lf 5973352481) (lf 5973352481))) (node (node (lf 1695883) (lf 1026915279751708683) (lf 1695883) (lf 1695883)) (node (lf 129205167055019) (lf 8855464075059188760628) (lf 129205167055019) (lf 129205167055019)) (node (lf 12027736546106338197510) (lf 1103503968455868496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117024664420122824) (lf 7453232287984164061210) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 12282224791) (lf 1117002668079775816) (lf 12282224791) (lf 12282224791)) (node (lf 132503030849709) (lf 8855419045659984740416) (lf 132503030849709) (lf 132503030849709)) (node (lf 43985633099844) (lf 101164197281800) (lf 43985633099844) (lf 43985633099844)) (node (lf 16175194349) (lf 891803991590617126) (lf 16175194349) (lf 16175194349))) (node (node (lf 4228128799) (lf 8043645190834743672856) (lf 4228128799) (lf 4228128799)) (node (lf 855784546461073558) (lf 134699569807372) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 680003) (lf 7453277316283856453644) (lf 680003) (lf 680003)) (lf 3326211)))) (node (node (node (node (lf 548875) (lf 3162391) (lf 548875) (lf 548875)) (node (lf 4362346527) (lf 9150611964845915668504) (lf 4362346527) (lf 4362346527)) (node (lf 16711622809) (lf 134701583253524) (lf 16711622809) (lf 16711622809)) (node (lf 14966907031) (lf 792716001010696212) (lf 14966907031) (lf 14966907031))) (node (node (lf 1155211) (lf 3342703) (lf 1155211) (lf 1155211)) (node (lf 10846928735012479320070) (lf 8486403088396713525292) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4765294659) (lf 1103478677137915946) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 6272631657866327261206) (lf 15772442787) (lf 15772442787))) (node (node (lf 10805715085) (lf 1116991671687872519) (lf 10805715085) (lf 10805715085)) (node (lf 130303739125901) (lf 8486421108292781178934) (lf 130303739125901) (lf 130303739125901)) (node (lf 396360752573218824) (lf 101164196724744) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 1071985919098699946) (lf 8781532969282489057306) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 101165808427158) (lf 1117018059967332359) (lf 101165808427158) (lf 101165808427158)) (node (lf 3959873587) (lf 8634103157169387765832) (lf 3959873587) (lf 3959873587)) (node (lf 5436465223) (lf 855760899175251980) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 104465953390654) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 725166411895472272) (lf 8633895967397272535068) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 102816283967642) (lf 134700241453078) (lf 102816283967642) (lf 102816283967642)) (node (lf 52232909840411) (lf 738678302235164692) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 112710479126669) (lf 981868290979348504) (lf 112710479126669) (lf 112710479126669)) (node (lf 1368201) (lf 9150404814656219037748) (lf 1368201) (lf 1368201)) (node (lf 1613893) (lf 134703329247300) (lf 1613893) (lf 1613893)) (node (lf 16040911075) (lf 765694405930991638) (lf 16040911075) (lf 16040911075))) (node (node (lf 12013723795) (lf 918836583665713163) (lf 12013723795) (lf 12013723795)) (node (lf 7449468971) (lf 9150449853951027707962) (lf 7449468971) (lf 7449468971)) (node (lf 58829979623499) (lf 6051225685288554807304) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856897103) (lf 936836689329520672) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 120409073885339) (lf 6641530511643681980440) (lf 120409073885339) (lf 120409073885339)) (node (lf 3557179412) (lf 8855464095949909688410) (lf 3557179412) (lf 3557179412)) (node (lf 14966972615) (lf 5903651734897633214476) (lf 14966972615) (lf 14966972615)) (node (lf 140754200461496) (lf 936857580050448454) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 13221568645) (lf 3309873) (lf 13221568645) (lf 13221568645)) (node (lf 15235080355) (lf 9150503880653881835548) (lf 15235080355) (lf 15235080355)) (node (lf 12953575611) (lf 1103475377931894816) (lf 12953575611) (lf 12953575611)) (node (lf 6376087631) (lf 101166210138132) (lf 6376087631) (lf 6376087631))) (node (node (lf 385031) (lf 1026906486276390940) (lf 385031) (lf 385031)) (node (lf 58827831894059) (lf 8855337974269622157364) (lf 58827831894059) (lf 58827831894059)) (node (lf 1026932878649893058) (lf 134703328460868) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16711999689) (lf 6493974574551758274586) (lf 16711999689) (lf 16711999689))) (node (node (lf 30238650327059) (lf 1116998268757737483) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737416622125) (lf 9150666026733141884986) (lf 35737416622125) (lf 35737416622125)) (node (lf 129207314800843) (lf 8781388844198808289288) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411994831) (lf 792724799788285990) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 17594132414476) (lf 8412526029114077249560) (lf 17594132414476) (lf 17594132414476)) (node (lf 531454995955236886) (lf 1103472077786349576) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 132505178579145) (lf 738667310608580620) (lf 132505178579145) (lf 132505178579145)) (lf 2105537))) (node (node (node (lf 79791760533807327459983364) (lf 3244363) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611185315) (lf 9150395803058917769260) (lf 11611185315) (lf 11611185315)) (node (lf 35738289045536) (lf 1103492970386636836) (lf 35738289045536) (lf 35738289045536)) (node (lf 5906235424) (lf 108857557303316) (lf 5906235424) (lf 5906235424))) (node (node (lf 1433759) (lf 1116987274648551468) (lf 1433759) (lf 1433759)) (node (lf 8633913991695816810634) (lf 8855491096656953032756) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15503794375) (lf 630578715964833800) (lf 15503794375) (lf 15503794375)) (node (lf 61030076604459) (lf 6494019610548032061466) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 13745439023113) (lf 1053954470104891403) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953460909) (lf 8855473088855513284672) (lf 12953460909) (lf 12953460909)) (node (lf 114912724082885) (lf 7674728314962298044424) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507191877809) (lf 7674638261661448142890) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6375596059) (lf 9150449835259330035736) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297269) (lf 1103473177566429196) (lf 136901614297269) (lf 136901614297269)) (node (lf 1728707) (lf 882806691430170636) (lf 1728707) (lf 1728707)) (lf 3260681)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293463) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 9150666008041444212760) (lf 4362346525) (lf 4362346525)) (node (lf 32439015923739) (lf 134703328296980) (lf 32439015923739) (lf 32439015923739)) (node (lf 14899789974) (lf 82469277843476) (lf 14899789974) (lf 14899789974))) (node (node (lf 1155085) (lf 83571943604235) (lf 1155085) (lf 1155085)) (node (lf 12282290339) (lf 9150503889449974857772) (lf 12282290339) (lf 12282290339)) (node (lf 5570650179) (lf 1103496269324222506) (lf 5570650179) (lf 5570650179)) (node (lf 6778798116) (lf 738672808166719510) (lf 6778798116) (lf 6778798116))) (node (node (lf 11879456905) (lf 837769595577647158) (lf 11879456905) (lf 11879456905)) (node (lf 792728653582860428) (lf 9150566945342316298294) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027399367) (lf 1071931485487005704) (lf 14027399367) (lf 14027399367)) (node (lf 15906726061) (lf 8781559990880253329434) (lf 15906726061) (lf 15906726061))) (node (node (lf 1269787) (lf 1053968763756265483) (lf 1269787) (lf 1269787)) (node (lf 12550840499) (lf 8855473093253559795784) (lf 12550840499) (lf 12550840499)) (node (lf 6375989323) (lf 936825693675880460) (lf 6375989323) (lf 6375989323)) (node (lf 134155586912434) (lf 107764488273988) (lf 134155586912434) (lf 134155586912434)))) (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (node (lf 864779649611399312) (lf 9150422815860589019164) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 35738356244511) (lf 1103472078994309146) (lf 35738356244511) (lf 35738356244511)) (node (lf 51683154018330) (lf 101165807435796) (lf 51683154018330) (lf 51683154018330))) (node (node (lf 112711552835717) (lf 1053925885017407512) (lf 112711552835717) (lf 112711552835717)) (node (lf 1515685) (lf 8855274923874838855732) (lf 1515685) (lf 1515685)) (node (lf 6778560579) (lf 16443179096) (lf 6778560579) (lf 6778560579)) (node (lf 16040911015) (lf 7674638250666331865110) (lf 16040911015) (lf 16040911015))) (node (node (lf 945853788618670227) (lf 1116994970222805003) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11879702699) (lf 8486403096093294919738) (lf 11879702699) (lf 11879702699)) (node (lf 99740291179273090748661770) (lf 7231817306008113594376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110620845065368920025317422) (lf 792723700276658212) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 120409073868947) (lf 8855139800492854706200) (lf 120409073868947) (lf 120409073868947)) (node (lf 1098979476296319140) (lf 9150666044325327929434) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 44535523156041) (lf 6493947545257412608012) (lf 44535523156041) (lf 44535523156041)) (lf 17181868268))) (node (node (node (lf 882795696314450053) (lf 3309887) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1351717) (lf 9150566931048665137180) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 1103492970118201376) (lf 12953575599) (lf 12953575599)) (node (lf 1827035) (lf 936842186350477332) (lf 1827035) (lf 1827035))) (node (node (lf 81605370723245044590002182) (lf 1116978477548142599) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267570048622602) (lf 9150503893848021368884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1026932878448541828) (lf 1103496271203270726) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175112393) (lf 6272631660065350516762) (lf 16175112393) (lf 16175112393))) (node (node (lf 10256632915856673923078) (lf 1026930672914726919) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 62125695672337) (lf 8855337980866691924032) (lf 62125695672337) (lf 62125695672337)) (node (lf 8634058124478226456714) (lf 6494019600652427411464) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040911023) (lf 891813892429758502) (lf 16040911023) (lf 16040911023))) (node (node (lf 87971467575436) (lf 9150395792063801491480) (lf 87971467575436) (lf 87971467575436)) (node (lf 101717107859607) (lf 1103486371437723656) (lf 101717107859607) (lf 101717107859607)) (node (lf 1080978823360118984) (lf 7674593209172499939340) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3162371))) (node (node (node (lf 10268778629) (lf 3211601) (lf 10268778629) (lf 10268778629)) (node (lf 12148121765) (lf 9150404810258172526636) (lf 12148121765) (lf 12148121765)) (node (lf 106115691389089) (lf 1103512761596231716) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778806339) (lf 1071971067906097172) (lf 6778806339) (lf 6778806339))) (node (node (lf 1187857) (lf 837768496066019380) (lf 1187857) (lf 1187857)) (node (lf 26941055131685) (lf 9150422830154240180278) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486430125394151096454) (lf 6272523563778688778248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 58830449360938) (lf 765696604954247194) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 48929945346057) (lf 1117004865827602443) (lf 48929945346057) (lf 48929945346057)) (node (lf 132504104607917) (lf 8043699260418551283784) (lf 132504104607917) (lf 132504104607917)) (node (lf 130305886871693) (lf 7674755336560062316552) (lf 130305886871693) (lf 130305886871693)) (node (lf 16174948529) (lf 7305793452179133595690) (lf 16174948529) (lf 16174948529))) (node (node (lf 10805829787) (lf 8486403077401597247512) (lf 10805829787) (lf 10805829787)) (node (lf 12416639129) (lf 1103486371706159116) (lf 12416639129) (lf 12416639129)) (node (lf 5973368901) (lf 101164465717260) (lf 5973368901) (lf 5973368901)) (lf 3195149))))) (node (node (node (node (node (lf 90117) (lf 3162383) (lf 90117) (lf 90117)) (node (lf 12819095707) (lf 8855355973274968883224) (lf 12819095707) (lf 12819095707)) (node (lf 136902151184565) (lf 134699570364428) (lf 136902151184565) (lf 136902151184565)) (node (lf 5906251796) (lf 8781559983183671934988) (lf 5906251796) (lf 5906251796))) (node (node (lf 13490135177) (lf 3277151) (lf 13490135177) (lf 13490135177)) (node (lf 15369281669) (lf 8412580083304722071596) (lf 15369281669) (lf 15369281669)) (node (lf 141300197630113) (lf 1103489671985922086) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504023779) (lf 7674539171474529533974) (lf 15504023779) (lf 15504023779))) (node (node (lf 2214731785) (lf 1026919680147488820) (lf 2214731785) (lf 2214731785)) (node (lf 26391299309580) (lf 7527172402059630149686) (lf 26391299309580) (lf 26391299309580)) (node (lf 48933703852103) (lf 8781280757807751200776) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411962027) (lf 792718202718519322) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 396334361072549908) (lf 1117012562409111559) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 132504104607889) (lf 9150503904843137646664) (lf 132504104607889) (lf 132504104607889)) (node (lf 936861435992506508) (lf 693631310173995020) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974899) (lf 101166881636400) (lf 974899) (lf 974899)))) (node (node (node (lf 1597573) (lf 3178785) (lf 1597573) (lf 1597573)) (node (lf 106113677910173) (lf 7379508363183486566428) (lf 106113677910173) (lf 106113677910173)) (node (lf 105015911276715) (lf 134705073340436) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901705) (lf 101165404733460) (lf 8120901705) (lf 8120901705))) (node (node (lf 81000834017446539126980612) (lf 774702707851493400) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879637157) (lf 9150638997438796218412) (lf 11879637157) (lf 11879637157)) (node (lf 15235326147) (lf 1103489672657010736) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 7674593214670058078230) (lf 1892455) (lf 1892455))) (node (node (lf 7674638256168252833928) (lf 1026920779659116598) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433647) (lf 9150620988537844842550) (lf 1433647) (lf 1433647)) (node (lf 13490495625) (lf 6493929528659879837704) (lf 13490495625) (lf 13490495625)) (node (lf 15906676909) (lf 765699903489130528) (lf 15906676909) (lf 15906676909))) (node (node (lf 85231410240267290920763402) (lf 1117021358502264839) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12282388627) (lf 8855464088253328293964) (lf 12282388627) (lf 12282388627)) (node (lf 14027448523) (lf 6124994649384040972300) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 114361558040656) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 9150449837458353291292) (lf 2886000675) (lf 2886000675)) (node (lf 96111964126363120197550110) (lf 1103490770692259866) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 120410684874907) (lf 747687700647411732) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 7527046286980976582794) (lf 810733703893778460) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1515657) (lf 8633941016587685855284) (lf 1515657) (lf 1515657)) (node (lf 5167947781) (lf 1103492972131467326) (lf 5167947781) (lf 5167947781)) (node (lf 1071983720075411622) (lf 7674728322658879438870) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1946361877) (lf 981890281211904064) (lf 1946361877) (lf 1946361877)) (node (lf 12819226795) (lf 8634058113476532584506) (lf 12819226795) (lf 12819226795)) (node (lf 120410416455883) (lf 6051252706886319079432) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194347) (lf 936838888352776228) (lf 16175194347) (lf 16175194347))) (node (node (lf 8043618172539877081226) (lf 8633850929201975492632) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638307680295) (lf 9150639029324633423974) (lf 34638307680295) (lf 34638307680295)) (node (lf 7583965257) (lf 693631314334793740) (lf 7583965257) (lf 7583965257)) (lf 17181819102))) (node (node (node (lf 581639) (lf 3211591) (lf 581639) (lf 581639)) (node (lf 55528894341157) (lf 8855473069064303984668) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819292335) (lf 1103473179177041956) (lf 12819292335) (lf 12819292335)) (node (lf 6376071249) (lf 96762929217556) (lf 6376071249) (lf 6376071249))) (node (node (lf 1695889) (lf 819749699241558060) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 9150566944242804670516) (lf 129204227498147) (lf 129204227498147)) (node (lf 98531217785703672605851654) (lf 1103503968053215306) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040049) (lf 6494001596149522546714) (lf 2040049) (lf 2040049))) (node (node (lf 10671562903) (lf 1117002666804314119) (lf 10671562903) (lf 10671562903)) (node (lf 11216124835161333661712) (lf 9150503900445091135552) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 44535388921869) (lf 882806691161735176) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584202800) (lf 1071957877524906022) (lf 7584202800) (lf 7584202800))) (node (node (lf 1302559) (lf 8855274908481676066840) (lf 1302559) (lf 1302559)) (node (lf 855785096552530070) (lf 134699301928968) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1080978823225868432) (lf 765688908372852748) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3260675)))) (node (node (node (node (lf 548871) (lf 3293455) (lf 548871) (lf 548871)) (node (lf 14966841503) (lf 9150566928849641881624) (lf 14966841503) (lf 14966841503)) (node (lf 12953526425) (lf 134700912082964) (lf 12953526425) (lf 12953526425)) (node (lf 14967005383) (lf 738672804676943892) (lf 14967005383) (lf 14967005383))) (node (node (lf 221195) (lf 3211631) (lf 221195) (lf 221195)) (node (lf 8412526040113556504708) (lf 7527172396562072010796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231053472) (lf 134701315194918) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15772475619) (lf 828750302432985110) (lf 15772475619) (lf 15772475619))) (node (node (lf 5436088337) (lf 1053941277911760948) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292621) (lf 8633977046484216512566) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 738665108095533064) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458690218) (lf 101165405241370) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 101715631349897) (lf 1035953265466703883) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959857203) (lf 8855419050058031251528) (lf 3959857203) (lf 3959857203)) (node (lf 1062963875027648652) (lf 765688905285664780) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 64877763379250) (lf 936845485422542896) (lf 64877763379250) (lf 64877763379250)))) (node (node (node (lf 1204363) (lf 3195173) (lf 1204363) (lf 1204363)) (node (lf 106113677893777) (lf 8855247889082935050268) (lf 106113677893777) (lf 106113677893777)) (node (lf 104466155454634) (lf 134702523662358) (lf 104466155454634) (lf 104466155454634)) (node (lf 5973286937) (lf 936833390257324052) (lf 5973286937) (lf 5973286937))) (node (node (lf 95117487743109) (lf 819738704125280280) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416589991) (lf 8043600170231632674868) (lf 12416589991) (lf 12416589991)) (node (lf 14161633475) (lf 134701986283568) (lf 14161633475) (lf 14161633475)) (node (lf 531485236082262086) (lf 828755799991205910) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 5570207763) (lf 1116992771199516683) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 7379562422871689527354) (lf 7449485359) (lf 7449485359)) (node (lf 50033081294923) (lf 675614716802023432) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856929895) (lf 7674737335355692335136) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 120407194837147) (lf 1117024658043895920) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 9150639015030982262860) (lf 1482805) (lf 1482805)) (node (lf 13893198023) (lf 7453160222693544607756) (lf 13893198023) (lf 13893198023)) (node (lf 991350) (lf 7674737355146901635140) (lf 991350) (lf 991350)))) (node (node (node (lf 4630683653) (lf 3211569) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 8486403079600620503068) (lf 15235063971) (lf 15235063971)) (node (lf 106115691405495) (lf 1103512760925143066) (lf 106115691405495) (lf 106115691405495)) (node (lf 120410617757850) (lf 909817289648668692) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 647185) (lf 864776899690758172) (lf 647185) (lf 647185)) (node (lf 32438747504683) (lf 8412616116499787612212) (lf 32438747504683) (lf 32438747504683)) (node (lf 125907840344261) (lf 1103490773510832196) (lf 125907840344261) (lf 125907840344261)) (node (lf 16712081639) (lf 936831191771381782) (lf 16712081639) (lf 16712081639))) (node (node (lf 83417800140907063963435012) (lf 1053947874981527616) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040583343) (lf 9150611983537613340730) (lf 16040583343) (lf 16040583343)) (node (lf 129207314784459) (lf 720650713075810312) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194319) (lf 828759099599880230) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944730714125) (lf 7379508360984463310872) (lf 15944730714125) (lf 15944730714125)) (node (lf 65424633159703) (lf 134699301371912) (lf 65424633159703) (lf 65424633159703)) (node (lf 114912858317001) (lf 7010483400919983849484) (lf 114912858317001) (lf 114912858317001)) (lf 15973728446))) (node (node (node (lf 1630343) (lf 3342663) (lf 1630343) (lf 1630343)) (node (lf 10773348927599370608674) (lf 7379508371979579588652) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 35738356162593) (lf 1103486373316771876) (lf 35738356162593) (lf 35738356162593)) (node (lf 6308954192) (lf 12348751892) (lf 6308954192) (lf 6308954192))) (node (node (lf 1302663) (lf 1053936877918584843) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 9150611980239078457396) (lf 129205167022243) (lf 129205167022243)) (node (lf 113812943986883) (lf 1103512764549021776) (lf 113812943986883) (lf 113812943986883)) (node (lf 1925227) (lf 7674593216869081333786) (lf 1925227) (lf 1925227))) (node (node (lf 6715326495144419672198) (lf 1026932874287022156) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953460911) (lf 9150566950839874437184) (lf 12953460911) (lf 12953460911)) (node (lf 43985633099788) (lf 1071957875511640072) (lf 43985633099788) (lf 43985633099788)) (node (lf 17248952559) (lf 936839987864404006) (lf 17248952559) (lf 17248952559))) (node (node (lf 6375612447) (lf 8412580072309605793816) (lf 6375612447) (lf 6375612447)) (node (lf 106115288719541) (lf 1103466580496564236) (lf 106115288719541) (lf 106115288719541)) (node (lf 679955) (lf 7674638245168773726220) (lf 679955) (lf 679955)) (lf 3178761)))) (node (node (node (node (lf 286739) (lf 3211543) (lf 286739) (lf 286739)) (node (lf 35736342732825) (lf 9150620972045170425880) (lf 35736342732825) (lf 35736342732825)) (node (lf 9150449853405433594008) (lf 134701985955860) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 14899888326) (lf 101165136265236) (lf 14899888326) (lf 14899888326))) (node (node (lf 1269899) (lf 3252619) (lf 1269899) (lf 1269899)) (node (lf 10847144907794593103878) (lf 8855337969871575646252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5033730115) (lf 134702523826218) (lf 5033730115) (lf 5033730115)) (node (lf 8634112179769926238370) (lf 6493992586751244533782) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 11879456909) (lf 1116991672695062580) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 8855355989767643299894) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614661) (lf 909801896485748744) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175177963) (lf 891797394520850458) (lf 16175177963) (lf 16175177963))) (node (node (lf 101165338640520) (lf 1117018060974129252) (lf 101165338640520) (lf 101165338640520)) (node (lf 3691405347) (lf 8855464086054305038408) (lf 3691405347) (lf 3691405347)) (node (lf 6376005711) (lf 882782497342128140) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 891820490707484740) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597587) (lf 3211559) (lf 1597587) (lf 1597587)) (node (lf 864779649745649816) (lf 9150404801462079504412) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1564735) (lf 1103503964563554326) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 747685501624123412) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 112711552868493) (lf 1026904286984699928) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416589989) (lf 7379535397975390371892) (lf 12416589989) (lf 12416589989)) (node (lf 4899512387) (lf 134703463465030) (lf 4899512387) (lf 4899512387)) (node (lf 15504007367) (lf 7231916392896497319958) (lf 15504007367) (lf 15504007367))) (node (node (lf 14161207443) (lf 1026922976333217803) (lf 14161207443) (lf 14161207443)) (node (lf 4228243495) (lf 7527172404258653405242) (lf 4228243495) (lf 4228243495)) (node (lf 58829979639883) (lf 6125012661583527231496) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856897071) (lf 828753601907441700) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 102815008776339) (lf 7379400274593406222360) (lf 102815008776339) (lf 102815008776339)) (node (lf 29140413874196) (lf 9150612001129799385178) (lf 29140413874196) (lf 29140413874196)) (node (lf 16040714439) (lf 6051225687487578062860) (lf 16040714439) (lf 16040714439)) (node (lf 2105589) (lf 8781587038866296668234) (lf 2105589) (lf 2105589)))) (node (node (node (lf 11074117765) (lf 3162431) (lf 11074117765) (lf 11074117765)) (node (lf 12013887651) (lf 8412697168098940895260) (lf 12013887651) (lf 12013887651)) (node (lf 106115691372719) (lf 134702523744288) (lf 106115691372719) (lf 106115691372719)) (node (lf 6376087583) (lf 91265370996756) (lf 6376087583) (lf 6376087583))) (node (node (lf 385055) (lf 1035913683047514123) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 9150485879449511854132) (lf 58827831861283) (lf 58827831861283)) (node (lf 918844288368394372) (lf 1103503967650562116) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2040039) (lf 828750302701420570) (lf 2040039) (lf 2040039))) (node (node (lf 84022336846697872777953286) (lf 1116998270033264704) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446959) (lf 7527172407557188288576) (lf 62126769446959) (lf 62126769446959)) (node (lf 129207314768067) (lf 6494001586253917896712) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943823) (lf 8781442903887011250214) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944663597068) (lf 8486313005409049673752) (lf 15944663597068) (lf 15944663597068)) (node (lf 101717107957911) (lf 1103473177297993736) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912724066449) (lf 6272640659568023879692) (lf 114912724066449) (lf 114912724066449)) (lf 17249018097))) (node (node (node (lf 9740205138888510980100) (lf 3293515) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148056227) (lf 7379517379178834346028) (lf 12148056227) (lf 12148056227)) (node (lf 35738289045536) (lf 1103496268921569316) (lf 35738289045536) (lf 35738289045536)) (node (lf 1859683) (lf 936859778536783892) (lf 1859683) (lf 1859683))) (node (node (lf 1695903) (lf 1116987273641295883) (lf 1695903) (lf 1695903)) (node (lf 8633913990596238000266) (lf 9150639001836842729524) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893165251) (lf 5534653800828964536328) (lf 13893165251) (lf 13893165251)) (node (lf 60480320979018) (lf 7231889373497756303386) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 48929945346069) (lf 1080976068271767563) (lf 48929945346069) (lf 48929945346069)) (node (lf 11879686289) (lf 9150620994035402981440) (lf 11879686289) (lf 11879686289)) (node (lf 130306155323595) (lf 882780299661443080) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177937) (lf 792726998811541546) (lf 16175177937) (lf 16175177937))) (node (node (lf 4228112407) (lf 7527172385566955733016) (lf 4228112407) (lf 4228112407)) (node (lf 12953526455) (lf 1103475376589717516) (lf 12953526455) (lf 12953526455)) (node (lf 1728659) (lf 891813890684928012) (lf 1728659) (lf 1728659)) (lf 3293449)))) (node (node (node (node (lf 1106053) (lf 3162395) (lf 1106053) (lf 1106053)) (node (lf 4362346521) (lf 7379472334386467536924) (lf 4362346521) (lf 4362346521)) (node (lf 34088820293674) (lf 134703462531092) (lf 34088820293674) (lf 34088820293674)) (node (lf 122059885166742) (lf 738675003700232212) (lf 122059885166742) (lf 122059885166742))) (node (node (lf 42333143965709) (lf 109960223064075) (lf 42333143965709) (lf 42333143965709)) (node (lf 12282355879) (lf 8855419034664868462636) (lf 12282355879) (lf 12282355879)) (node (lf 3615931174303144902723) (lf 134701583630378) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 55531914428452) (lf 6494001593950499291158) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 14026940553) (lf 900819985864507399) (lf 14026940553) (lf 14026940553)) (node (lf 1062946280693907620) (lf 8486529194683838267446) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912455614601) (lf 5682272789415183171592) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175177957) (lf 8781587012478017601562) (lf 16175177957) (lf 16175177957))) (node (node (lf 50029859676187) (lf 1080990361923141643) (lf 50029859676187) (lf 50029859676187)) (node (lf 12148170915) (lf 9150620998433449492552) (lf 12148170915) (lf 12148170915)) (node (lf 7449731147) (lf 76971719688204) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 936857586492899398) (lf 2040053) (lf 2040053)))) (node (node (node (lf 872488965) (lf 3326247) (lf 872488965) (lf 872488965)) (node (lf 1335331) (lf 7379562406379015110684) (lf 1335331) (lf 1335331)) (node (lf 35738356211759) (lf 1103473178505953306) (lf 35738356211759) (lf 35738356211759)) (node (lf 50033282596890) (lf 855771894291628052) (lf 50033282596890) (lf 50033282596890))) (node (node (lf 112711552966797) (lf 1080947482513244184) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351817) (lf 9150422829054728552500) (lf 1351817) (lf 1351817)) (node (lf 5167980613) (lf 134705074077790) (lf 5167980613) (lf 5167980613)) (node (lf 15503777959) (lf 792716003695263766) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004465171) (lf 1116994971498381370) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702695) (lf 8633977048683239768122) (lf 11879702695) (lf 11879702695)) (node (lf 99740291233317385855918090) (lf 7453178234893030866952) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503521126143666798638) (lf 882806693040783396) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 6862900449933387776138) (lf 9150287705672744402968) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 134152768102578) (lf 8855473108646722584676) (lf 134152768102578) (lf 134152768102578)) (node (lf 7583965263) (lf 828747003226963980) (lf 7583965263) (lf 7583965263)) (lf 17248936159))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 29140078338083) (lf 8486529180390187106332) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953575583) (lf 1103496268653133856) (lf 12953575583) (lf 12953575583)) (node (lf 14967070879) (lf 93464394285076) (lf 14967070879) (lf 14967070879))) (node (node (lf 1187979) (lf 1116978478555529244) (lf 1187979) (lf 1187979)) (node (lf 90068884532267569981440010) (lf 8412697181293080428596) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1026932878649892996) (lf 134703462678598) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1974501) (lf 6493992588950267789338) (lf 1974501) (lf 1974501))) (node (node (lf 10256632915856606773254) (lf 1026930675263766600) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 62126769446929) (lf 9150485886046581620800) (lf 62126769446929) (lf 62126769446929)) (node (lf 8634058123378647646346) (lf 7674611221371986198536) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8855513644349823500462) (lf 909828290939273254) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10738704538) (lf 7379517368183718068248) (lf 10738704538) (lf 10738704538)) (node (lf 105015642841239) (lf 1103489669972656136) (lf 105015642841239) (lf 105015642841239)) (node (lf 941365585509941392) (lf 747674509863337996) (lf 941365585509941392) (lf 941365585509941392)) (lf 3187075))) (node (node (node (lf 110511187370117) (lf 3244369) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611185285) (lf 7379535393577343860780) (lf 11611185285) (lf 11611185285)) (node (lf 106115691323553) (lf 1103475378334548006) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 6051225692985136201750) (lf 7181492323) (lf 7181492323))) (node (node (lf 1140957193) (lf 900818890580885556) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 7379562420672666271798) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646665) (lf 6493884492663606050824) (lf 1646665) (lf 1646665)) (node (lf 131407546245323) (lf 8781415875692177211418) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 18143619751945) (lf 1117004867103031372) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030833297) (lf 8412634141893413404744) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912724033677) (lf 909801897425715208) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419117745) (lf 882798991359115306) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805829783) (lf 8633977029991542095896) (lf 10805829783) (lf 10805829783)) (node (lf 16711622839) (lf 1103489670241091596) (lf 16711622839) (lf 16711622839)) (node (lf 5973368853) (lf 1071957875780075532) (lf 5973368853) (lf 5973368853)) (lf 3244301))))) (node (node (node (node (node (lf 155653) (lf 3211535) (lf 155653) (lf 155653)) (node (lf 14966579355) (lf 9150503878454858579992) (lf 14966579355) (lf 14966579355)) (node (lf 12416622745) (lf 1103503963892465676) (lf 12416622745) (lf 12416622745)) (node (lf 48384015106068) (lf 936825694213242892) (lf 48384015106068) (lf 48384015106068))) (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 99517413499013) (lf 8633941012189639344172) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194036617376) (lf 1103490771497566246) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772459235) (lf 8781343815899115896854) (lf 15772459235) (lf 15772459235))) (node (node (lf 3288473609) (lf 1026919677798285323) (lf 3288473609) (lf 3288473609)) (node (lf 24741830492172) (lf 8043681236124437119030) (lf 24741830492172) (lf 24741830492172)) (node (lf 44535120453641) (lf 675614712372822024) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411765419) (lf 8781442897289941483546) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 88520954929289) (lf 1117012563415990362) (lf 88520954929289) (lf 88520954929289)) (node (lf 8855301943827497320592) (lf 8412697192288196706376) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8707800064226900869260) (lf 720652908340871180) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811091) (lf 7674728336952530599984) (lf 811091) (lf 811091)))) (node (node (node (lf 1204359) (lf 3244321) (lf 1204359) (lf 1204359)) (node (lf 106113677910169) (lf 8412526031313100505116) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015911276699) (lf 134706147213332) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973286937) (lf 855768595756695572) (lf 5973286937) (lf 5973286937))) (node (node (lf 81000834017453136398098442) (lf 774702708119928856) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416508069) (lf 9150666019036560490540) (lf 12416508069) (lf 12416508069)) (node (lf 13624729795) (lf 1103490772168654896) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365607) (lf 747680007421476886) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1204243) (lf 1035927978913873974) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 8855491097756464660534) (lf 3288719403) (lf 3288719403)) (node (lf 14027399305) (lf 828744803935240200) (lf 14027399305) (lf 14027399305)) (node (lf 15906480301) (lf 792721501253402656) (lf 15906480301) (lf 15906480301))) (node (node (lf 85232590831888008332066826) (lf 1117021359509012586) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12550824099) (lf 9150611993433217990732) (lf 12550824099) (lf 12550824099)) (node (lf 14027448519) (lf 6272568601973985820684) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 999913478834339920) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 7527172387765978988572) (lf 11208532131) (lf 11208532131)) (node (lf 11732417495893935505438) (lf 1103492969715548186) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122060489244874) (lf 765702099425329172) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 7527046286980775231620) (lf 810733704162213916) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 828759099600830600) (lf 9150449850652492824628) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 97926681079912863791333380) (lf 1103496270666399806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175128805) (lf 882787996242837526) (lf 16175128805) (lf 16175128805))) (node (node (lf 3556974613) (lf 1026926277217255488) (lf 3556974613) (lf 3556974613)) (node (lf 16040452267) (lf 9150566947541339553850) (lf 16040452267) (lf 16040452267)) (node (lf 129206509478091) (lf 6493974564656153624584) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192090831) (lf 828755801064947750) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1286173) (lf 8855211858086892765208) (lf 1286173) (lf 1286173)) (node (lf 30239992635415) (lf 9150666050922397696102) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436416017) (lf 8781343810401557757964) (lf 5436416017) (lf 5436416017)) (lf 17181819070))) (node (node (node (lf 1122439) (lf 3227975) (lf 1122439) (lf 1122439)) (node (lf 55528357404677) (lf 9150620974244193681436) (lf 55528357404677) (lf 55528357404677)) (node (lf 12819292319) (lf 1103475378200330276) (lf 12819292319) (lf 12819292319)) (node (lf 6376071201) (lf 1071953475719790612) (lf 6376071201) (lf 6376071201))) (node (node (lf 1302667) (lf 819749699509993516) (lf 1302667) (lf 1302667)) (node (lf 129205167038635) (lf 8486529193584326639668) (lf 129205167038635) (lf 129205167038635)) (node (lf 12027736542807803314182) (lf 1103512764146368586) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1974473) (lf 828753601236353050) (lf 1974473) (lf 1974473))) (node (node (lf 12282175639) (lf 1117002667811340360) (lf 12282175639) (lf 12282175639)) (node (lf 11879702701) (lf 8412697187890150195264) (lf 11879702701) (lf 11879702701)) (node (lf 42336231399437) (lf 891813890416492552) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129789599792) (lf 882796792335859750) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 2214846491) (lf 9150422813661565763608) (lf 2214846491) (lf 2214846491)) (node (lf 828762948696850582) (lf 1103503963624030216) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1728595) (lf 8781415867995595816972) (lf 1728595) (lf 1728595)) (lf 3293443)))) (node (node (node (node (lf 155659) (lf 3326223) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 8486529178191163850776) (lf 1318945) (lf 1318945)) (node (lf 16711688377) (lf 134701180551188) (lf 16711688377) (lf 16711688377)) (node (lf 14967005335) (lf 747680004065902612) (lf 14967005335) (lf 14967005335))) (node (node (lf 352267) (lf 3285391) (lf 352267) (lf 352267)) (node (lf 1368103) (lf 8043681230626878980140) (lf 1368103) (lf 1368103)) (node (lf 1153027619828400288) (lf 1103503965637296166) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504007363) (lf 720658409657204758) (lf 15504007363) (lf 15504007363))) (node (node (lf 5436219409) (lf 1053941275965161483) (lf 5436219409) (lf 5436219409)) (node (lf 95119232770189) (lf 8855337975369133785142) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166948361) (lf 765686706262409224) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071986469458493610) (lf 7674701303260138422298) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 828750302635278472) (lf 1053967664244621323) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3557187619) (lf 9150566955237920948296) (lf 3557187619) (lf 3557187619)) (node (lf 1695823) (lf 792710503452540940) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 8781587024572645507120) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1335435) (lf 3227941) (lf 1335435) (lf 1335435)) (node (lf 106113677861009) (lf 9150395794262824747036) (lf 106113677861009) (lf 106113677861009)) (node (lf 104466155454618) (lf 1103489670912180246) (lf 104466155454618) (lf 104466155454618)) (node (lf 8120901657) (lf 84668301131796) (lf 8120901657) (lf 8120901657))) (node (node (lf 112709673787525) (lf 837753102903230488) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450151) (lf 8633895980591412068404) (lf 1450151) (lf 1450151)) (node (lf 15235375299) (lf 1103512762401538096) (lf 15235375299) (lf 15235375299)) (node (lf 531485236082262054) (lf 7231889371298733047830) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 1812127763) (lf 1116992772475125814) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 8412580091001303466042) (lf 3154468903) (lf 3154468903)) (node (lf 58829174317131) (lf 8781325793804024987656) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856929871) (lf 891800693055733792) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 102814874558611) (lf 1117024657037197323) (lf 102814874558611) (lf 102814874558611)) (node (lf 29140480991253) (lf 9150666036628746534988) (lf 29140480991253) (lf 29140480991253)) (node (lf 14966972619) (lf 7674521151578461880332) (lf 14966972619) (lf 14966972619)) (node (lf 8121139288) (lf 891820484265033796) (lf 8121139288) (lf 8121139288)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 4630814725) (lf 4630814725)) (node (lf 11476983971) (lf 8855337961075482624028) (lf 11476983971) (lf 11476983971)) (node (lf 106115691405487) (lf 1103472079396962336) (lf 106115691405487) (lf 106115691405487)) (node (lf 999919527894007962) (lf 90165859352596) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 253963) (lf 981870490002604060) (lf 253963) (lf 253963)) (node (lf 58826892337187) (lf 8486403092794760036404) (lf 58826892337187) (lf 58826892337187)) (node (lf 112713432342661) (lf 1103492972534120516) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175128777) (lf 6051252716781923729434) (lf 16175128777) (lf 16175128777))) (node (node (lf 1237015) (lf 1053947875249963072) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 9150620990736868098106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 120410416439491) (lf 7674584199774221926408) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175194287) (lf 7231916401692590342182) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143888187405) (lf 7527082313574408159256) (lf 18143888187405) (lf 18143888187405)) (node (lf 531458844581576742) (lf 1103466580228128776) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 132505178595533) (lf 720652912099065868) (lf 132505178595533) (lf 132505178595533)) (lf 2105593))) (node (node (node (lf 1122313) (lf 3162443) (lf 1122313) (lf 1122313)) (node (lf 10773348923200854310916) (lf 8412526040109193527340) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362584112) (lf 1103489671851704356) (lf 4362584112) (lf 4362584112)) (node (lf 6308954144) (lf 104459510726676) (lf 6308954144) (lf 6308954144))) (node (node (lf 1433735) (lf 1080958476085461003) (lf 1433735) (lf 1433735)) (node (lf 6862972516324592599178) (lf 8634112153373526245428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512067) (lf 134705073340504) (lf 13490512067) (lf 13490512067)) (node (lf 61030076801099) (lf 747682206444732442) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1253401) (lf 1026932871938015243) (lf 1253401) (lf 1253401)) (node (lf 16174686383) (lf 8855464081656258527296) (lf 16174686383) (lf 16174686383)) (node (lf 42336164282380) (lf 7305793433487435923464) (lf 42336164282380) (lf 42336164282380)) (node (lf 16175194321) (lf 1071947978161979430) (lf 16175194321) (lf 16175194321))) (node (node (lf 2080595991) (lf 8486367048604578218008) (lf 2080595991) (lf 2080595991)) (node (lf 12416639157) (lf 1103469879031496716) (lf 12416639157) (lf 12416639157)) (node (lf 6107586627) (lf 792710506137124876) (lf 6107586627) (lf 6107586627)) (lf 3211529)))) (node (node (node (node (lf 548883) (lf 3227927) (lf 548883) (lf 548883)) (node (lf 2214830105) (lf 8855491081263790243864) (lf 2214830105) (lf 2214830105)) (node (lf 1531963) (lf 16443179028) (lf 1531963) (lf 1531963)) (node (lf 14899888278) (lf 882787994900283412) (lf 14899888278) (lf 14899888278))) (node (node (lf 1400971) (lf 3187075) (lf 1400971) (lf 1400971)) (node (lf 10847144912193109417990) (lf 9150485875051465343020) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5033746499) (lf 1103486373719425066) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 7453223278585886048278) (lf 1876069) (lf 1876069))) (node (node (lf 14026940557) (lf 1116991671687872523) (lf 14026940557) (lf 14026940557)) (node (lf 130304007577741) (lf 9150503894947532996662) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512069) (lf 936823494652624904) (lf 13490512069) (lf 13490512069)) (node (lf 15906726117) (lf 7674755346455666966554) (lf 15906726117) (lf 15906726117))) (node (node (lf 828750302635278472) (lf 1117018059967332363) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3691405331) (lf 9150611991234194735176) (lf 3691405331) (lf 3691405331)) (node (lf 7449747535) (lf 891789696731086860) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 909834889216999492) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597603) (lf 3227943) (lf 1597603) (lf 1597603)) (node (lf 864779649745649808) (lf 8412553052910864777244) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 35738356244535) (lf 1103512760656707606) (lf 35738356244535) (lf 35738356244535)) (node (lf 51683154083914) (lf 765699900402040852) (lf 51683154083914) (lf 51683154083914))) (node (node (lf 95118293049477) (lf 1026904287253135384) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450149) (lf 8412553066105004310580) (lf 1450149) (lf 1450149)) (node (lf 5167947843) (lf 134703731900490) (lf 5167947843) (lf 5167947843)) (node (lf 15504007335) (lf 7305703369191469744150) (lf 15504007335) (lf 15504007335))) (node (node (lf 12013756563) (lf 1035930175722176523) (lf 12013756563) (lf 12013756563)) (node (lf 7449468967) (lf 8043681238323460374586) (lf 7449468967) (lf 7449468967)) (node (lf 58829979607107) (lf 6272586614173472079880) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076833871) (lf 828755800930730020) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 120407194820755) (lf 8412417942723020161048) (lf 120407194820755) (lf 120407194820755)) (node (lf 3557064724) (lf 9150621008329054142554) (lf 3557064724) (lf 3557064724)) (node (lf 16040845519) (lf 6125012663782550487052) (lf 16040845519) (lf 16040845519)) (lf 2105581))) (node (node (node (lf 13221601413) (lf 3244351) (lf 13221601413) (lf 13221601413)) (node (lf 15235113123) (lf 8634058096983858167836) (lf 15235113123) (lf 15235113123)) (node (lf 106115691372703) (lf 1103489671583268896) (lf 106115691372703) (lf 106115691372703)) (node (lf 1576312102422429726) (lf 792726996127137812) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 647199) (lf 1053928083772227612) (lf 647199) (lf 647199)) (node (lf 90067113590792198824411146) (lf 8412634130898297126964) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412634141899923931268) (lf 1103512763743715396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892553) (lf 7010483408616565243930) (lf 1892553) (lf 1892553))) (node (node (lf 10256524826167014998022) (lf 918844284206678088) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35737416605713) (lf 8043681241621995257920) (lf 35737416605713) (lf 35737416605713)) (node (lf 8043708269824413548682) (lf 828753600028393480) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943791) (lf 855785095410728998) (lf 16040943791) (lf 16040943791))) (node (node (lf 17594132365324) (lf 8633886957998994522136) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015777091751) (lf 1103478674856214536) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178579089) (lf 6494001588452941152268) (lf 132505178579089) (lf 132505178579089)) (lf 17249018049))) (node (node (node (lf 9740205143286557491204) (lf 3342667) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15369281699) (lf 7527091331768779194412) (lf 15369281699) (lf 15369281699)) (node (lf 4362469408) (lf 134701180977188) (lf 4362469408) (lf 4362469408)) (node (lf 6913040483) (lf 111056580591636) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695919) (lf 1116987274916986924) (lf 1695919) (lf 1695919)) (node (lf 8633913991695749628042) (lf 9150666023434607001652) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15503777987) (lf 5682227753418909384712) (lf 15503777987) (lf 15503777987)) (node (lf 60480320978986) (lf 7453250302382673575962) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 18143619768329) (lf 1117004865827602439) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174686381) (lf 9150639008433912496192) (lf 16174686381) (lf 16174686381)) (node (lf 114912724082829) (lf 7674737322161552801800) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057660081) (lf 936849888971980842) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6375596055) (lf 8043681219631762702360) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719513) (lf 1103478675124649996) (lf 106115288719513) (lf 106115288719513)) (node (lf 14698569923) (lf 909828289194442764) (lf 14698569923) (lf 14698569923)) (lf 3326217)))) (node (node (node (node (lf 1138821) (lf 3195163) (lf 1138821) (lf 1138821)) (node (lf 4362346513) (lf 8486276978811053899804) (lf 4362346513) (lf 4362346513)) (node (lf 34088820293658) (lf 134703730999316) (lf 34088820293658) (lf 34088820293658)) (node (lf 729161) (lf 747682203089190932) (lf 729161) (lf 729161))) (node (node (lf 42334217805837) (lf 136348770959367) (lf 42334217805837) (lf 42334217805837)) (node (lf 15503581351) (lf 9150566939844758159404) (lf 15503581351) (lf 15503581351)) (node (lf 13356277955) (lf 1103503965905731626) (lf 13356277955) (lf 13356277955)) (node (lf 6778552356) (lf 828753600967917590) (lf 6778552356) (lf 6778552356))) (node (node (lf 11879587985) (lf 900819990092513334) (lf 11879587985) (lf 11879587985)) (node (lf 1062946280693907596) (lf 8634103147273783115830) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13490512009) (lf 6051207670890045292552) (lf 13490512009) (lf 13490512009)) (node (lf 16175177933) (lf 1071941381092212762) (lf 16175177933) (lf 16175177933))) (node (node (lf 50031738724379) (lf 1117019160485757030) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170899) (lf 9150639012831959007304) (lf 12148170899) (lf 12148170899)) (node (lf 6375989319) (lf 999876089398591500) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 108863999901766) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 1409359877) (lf 1409359877)) (node (lf 2617548835) (lf 8043645193033766928412) (lf 2617548835) (lf 2617548835)) (node (lf 35738356211743) (lf 1103478676064174106) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245066955) (lf 891800691847462932) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 6346382602072256233604) (lf 1116976278524854279) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416589961) (lf 7379562419573154644020) (lf 12416589961) (lf 12416589961)) (node (lf 55530505183301) (lf 134706147819630) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 8781442895090918227990) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1946329107) (lf 900825483422728199) (lf 1946329107) (lf 1946329107)) (node (lf 12819243183) (lf 8855337977568157040698) (lf 12819243183) (lf 12819243183)) (node (lf 99740291233316286277107722) (lf 7674539163777948139528) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13503521126143398363182) (lf 101166076330020) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 8043492070650799079562) (lf 6641602569237720039448) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 134152566751396) (lf 9150621013826612281444) (lf 134152566751396) (lf 134152566751396)) (node (lf 5436448841) (lf 7010456379322219577356) (lf 5436448841) (lf 5436448841)) (lf 17248936127))) (node (node (node (lf 73735) (lf 3178821) (lf 73735) (lf 73735)) (node (lf 55528357404707) (lf 8634103132980131954716) (lf 55528357404707) (lf 55528357404707)) (node (lf 12819325111) (lf 134700912541728) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 1071950177184858132) (lf 14967070927) (lf 14967070927))) (node (node (lf 1187975) (lf 1116978477548142603) (lf 1187975) (lf 1187975)) (node (lf 102816082665643) (lf 8486484157588052852788) (lf 102816082665643) (lf 102816082665643)) (node (lf 1630279) (lf 1103512763877933126) (lf 1630279) (lf 1630279)) (node (lf 2040037) (lf 738675007189975066) (lf 2040037) (lf 2040037))) (node (node (lf 100615582834835) (lf 1026930672914726923) (lf 100615582834835) (lf 100615582834835)) (node (lf 11215908654132681342992) (lf 8043699256020504772672) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8634058124478159274122) (lf 8781415865796572561416) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 936849888703545382) (lf 1974385) (lf 1974385))) (node (node (lf 87971467575436) (lf 8412535036313332006936) (lf 87971467575436) (lf 87971467575436)) (node (lf 100617327796375) (lf 1103490769484300296) (lf 100617327796375) (lf 100617327796375)) (node (lf 8855378520966094717072) (lf 6494019602851450667020) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3195139))) (node (node (node (lf 10268844169) (lf 3342673) (lf 10268844169) (lf 10268844169)) (node (lf 15369347237) (lf 9150422824656682041388) (lf 15369347237) (lf 15369347237)) (node (lf 141300197744801) (lf 1103478676869480486) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913024067) (lf 6272586621870053474326) (lf 6913024067) (lf 6913024067))) (node (node (lf 2214731789) (lf 918833285130780683) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 7527136373262611120182) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453701) (lf 7453115184498247565320) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407546245291) (lf 7231916395095520575514) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 48930482233365) (lf 1026940571136852058) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953460881) (lf 8486421118188385828936) (lf 12953460881) (lf 12953460881)) (node (lf 130306155323533) (lf 936823495189987336) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445818464107209818288) (lf 8781532978078582079530) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12819112095) (lf 8855337958876459368472) (lf 12819112095) (lf 12819112095)) (node (lf 136901614297241) (lf 1103490769752735756) (lf 136901614297241) (lf 136901614297241)) (node (lf 5570600981) (lf 855760900920426508) (lf 5570600981) (lf 5570600981)) (lf 3260685))))) (node (node (node (node (node (lf 286725) (lf 3244303) (lf 286725) (lf 286725)) (node (lf 12819095703) (lf 8412697165899917639704) (lf 12819095703) (lf 12819095703)) (node (lf 16711622837) (lf 1103512759985618956) (lf 16711622837) (lf 16711622837)) (node (lf 5503483924) (lf 8781587004781436207116) (lf 5503483924) (lf 5503483924))) (node (node (lf 1138699) (lf 3342687) (lf 1138699) (lf 1138699)) (node (lf 125906229502117) (lf 8855301941074556616748) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231119024) (lf 1103492970520854566) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789635) (lf 6272613643467817746454) (lf 15369789635) (lf 15369789635))) (node (node (lf 5435957257) (lf 1035926879402246196) (lf 5435957257) (lf 5435957257)) (node (lf 26391299260428) (lf 8412616117599299239990) (lf 26391299260428) (lf 26391299260428)) (node (lf 48933166964745) (lf 693629111150739464) (lf 48933166964745) (lf 48933166964745)) (node (lf 129207851638955) (lf 855785094605422618) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 101715631349911) (lf 1117012562409111563) (lf 101715631349911) (lf 101715631349911)) (node (lf 1466419) (lf 8486484168583169130568) (lf 1466419) (lf 1466419)) (node (lf 1062963875027697804) (lf 738667307118788620) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 811059) (lf 882802289893998640) (lf 811059) (lf 811059)))) (node (node (node (lf 1335431) (lf 3277089) (lf 1335431) (lf 1335431)) (node (lf 88521223381137) (lf 8486313007608072929308) (lf 88521223381137) (lf 88521223381137)) (node (lf 105015911211163) (lf 1103469879702585366) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901657) (lf 882790193923571732) (lf 8120901657) (lf 8120901657))) (node (node (lf 81000834017453136196747268) (lf 810731504870522904) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11208532105) (lf 7379517383576880857140) (lf 11208532105) (lf 11208532105)) (node (lf 14161600707) (lf 1103492971191943216) (lf 14161600707) (lf 14161600707)) (node (lf 65428391780423) (lf 8781397859094644441110) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1543675923) (lf 1116992771199516679) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 9150639002936354357302) (lf 3288719399) (lf 3288719399)) (node (lf 936859236700815496) (lf 7453160220494521352200) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8855504637150434525356) (lf 101165807894560) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 85232590957989897410068490) (lf 1117021358502264843) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550824083) (lf 9150621000632472748108) (lf 12550824083) (lf 12550824083)) (node (lf 14966989007) (lf 6493929530858903093260) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 130854232637528) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 8043681221830785957916) (lf 11476967587) (lf 11476967587)) (node (lf 11732417495893667069982) (lf 1103496268250480666) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122060489244826) (lf 792723697592205332) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 253969) (lf 819740903416971292) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 7527172400960118521908) (lf 1400875) (lf 1400875)) (node (lf 112713432342723) (lf 134702925807678) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504023753) (lf 891795195497594902) (lf 15504023753) (lf 15504023753))) (node (node (lf 3557007381) (lf 1026926274868150283) (lf 3557007381) (lf 3557007381)) (node (lf 12819226791) (lf 8486529196882861523002) (lf 12819226791) (lf 12819226791)) (node (lf 120410282221763) (lf 828750301493461000) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192090799) (lf 7231889380094826070054) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 18143888236565) (lf 9150359763266782461976) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638307581975) (lf 9150666053121420951658) (lf 34638307581975) (lf 34638307581975)) (node (lf 7583965201) (lf 6272613637970259607564) (lf 7583965201) (lf 7583965201)) (lf 17181687998))) (node (node (node (lf 1237127) (lf 3260743) (lf 1237127) (lf 1237127)) (node (lf 55528894275589) (lf 9150638988642703196188) (lf 55528894275589) (lf 55528894275589)) (node (lf 7084410014100092207262) (lf 1103478676735262756) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6376005665) (lf 107764488110100) (lf 6376005665) (lf 6376005665))) (node (node (lf 1433739) (lf 918828887084204043) (lf 1433739) (lf 1433739)) (node (lf 102816082649251) (lf 8634103146174271488052) (lf 102816082649251) (lf 102816082649251)) (node (lf 12027736546106405347334) (lf 134704133767248) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2040009) (lf 7231871359099246788634) (lf 2040009) (lf 2040009))) (node (node (lf 12282159251) (lf 1117002666804314123) (lf 12282159251) (lf 12282159251)) (node (lf 106114751783085) (lf 8634058116775067467840) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388872717) (lf 936849886690279432) (lf 44535388872717) (lf 44535388872717)) (node (lf 7583957040) (lf 8781532975879558823974) (lf 7583957040) (lf 7583957040))) (node (node (lf 2214846487) (lf 7379562404179991855128) (lf 2214846487) (lf 2214846487)) (node (lf 855785096552431766) (lf 1103512759717183496) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 745555) (lf 7231916387398939181068) (lf 745555) (lf 745555)) (lf 3318163)))) (node (node (node (node (lf 286731) (lf 3195157) (lf 286731) (lf 286731)) (node (lf 35736342749213) (lf 8855464059666025971736) (lf 35736342749213) (lf 35736342749213)) (node (lf 136902151184537) (lf 134701314785300) (lf 136902151184537) (lf 136902151184537)) (node (lf 14161600663) (lf 765694402843820052) (lf 14161600663) (lf 14161600663))) (node (node (lf 614411) (lf 3309935) (lf 614411) (lf 614411)) (node (lf 56628540203047) (lf 8412616112101741101100) (lf 56628540203047) (lf 56628540203047)) (node (lf 1597507) (lf 1103512761730449446) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 6125057705276382412822) (lf 15772442819) (lf 15772442819))) (node (node (lf 9731940489) (lf 1080962874132037643) (lf 9731940489) (lf 9731940489)) (node (lf 130303739125925) (lf 9150485880549023481910) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933703852041) (lf 792708304429285384) (lf 48933703852041) (lf 48933703852041)) (node (lf 1062978719843958954) (lf 855768597501820954) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 87971199107208) (lf 1080989262411497483) (lf 87971199107208) (lf 87971199107208)) (node (lf 3557187603) (lf 8486529204579442917448) (lf 3557187603) (lf 3557187603)) (node (lf 5436465227) (lf 101164465160204) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 1071953475720118320) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597579) (lf 3309861) (lf 1597579) (lf 1597579)) (node (lf 7084274890716363292816) (lf 7379517370382741323804) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 104466155389082) (lf 1103496267982045206) (lf 104466155389082) (lf 104466155389082)) (node (lf 1794139) (lf 1071941381091704852) (lf 1794139) (lf 1794139))) (node (node (lf 95118293082253) (lf 900803497418096664) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515687) (lf 8855256909476329340980) (lf 1515687) (lf 1515687)) (node (lf 8338874188302428700867) (lf 134702926594110) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 531481387455791142) (lf 7674611229068567592982) (lf 531481387455791142) (lf 531481387455791142))) (node (node (lf 10403111059) (lf 864793392365174842) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 8633941019886220738618) (lf 4228243499) (lf 4228243499)) (node (lf 50032947060803) (lf 5903651732698609958920) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856929839) (lf 909815091565248544) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 120407060603027) (lf 1117024658312331376) (lf 120407060603027) (lf 120407060603027)) (node (lf 3557179428) (lf 8486529214475047567450) (lf 3557179428) (lf 3557179428)) (node (lf 16040714443) (lf 8781325796003048243212) (lf 16040714443) (lf 16040714443)) (node (lf 991320) (lf 936856480538820676) (lf 991320) (lf 991320)))) (node (node (node (lf 9463472261) (lf 3260721) (lf 9463472261) (lf 9463472261)) (node (lf 12013854883) (lf 9150485866255372320796) (lf 12013854883) (lf 12013854883)) (node (lf 106115691405471) (lf 1103473178908606496) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 1071946878649925652) (lf 1826911) (lf 1826911))) (node (node (lf 385035) (lf 1026906486007955484) (lf 385035) (lf 385035)) (node (lf 58827831877675) (lf 8633977045384704884788) (lf 58827831877675) (lf 58827831877675)) (node (lf 125907840311429) (lf 1103496271069052996) (lf 125907840311429) (lf 125907840311429)) (node (lf 1974503) (lf 6272613645666841002010) (lf 1974503) (lf 1974503))) (node (node (lf 30238650343447) (lf 1116998269764829248) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450033) (lf 9150639005135377612858) (lf 1450033) (lf 1450033)) (node (lf 129206509461699) (lf 738665111585325064) (lf 129206509461699) (lf 129206509461699)) (node (lf 16040943847) (lf 7674638259462424887334) (lf 16040943847) (lf 16040943847))) (node (node (lf 17594132414484) (lf 8043591147639215128600) (lf 17594132414484) (lf 17594132414484)) (node (lf 531458844581576726) (lf 1103469878763061256) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 132505178595529) (lf 6493992581253686394892) (lf 132505178595529) (lf 132505178595529)) (lf 2105585))) (node (node (node (lf 9739988966106397196292) (lf 3195211) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10773348927599370608644) (lf 8633886968994110799916) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4362584096) (lf 1103490771363348516) (lf 4362584096) (lf 4362584096)) (node (lf 6308888608) (lf 107758045659156) (lf 6308888608) (lf 6308888608))) (node (node (lf 1695879) (lf 1116987273641295879) (lf 1695879) (lf 1695879)) (node (lf 8633859947400709554314) (lf 9150620987438333214772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893181639) (lf 134706147213400) (lf 13893181639) (lf 13893181639)) (node (lf 61030076801067) (lf 8781397861293667696666) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 18143619768341) (lf 1035940071326973963) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607919) (lf 9150611986836148224064) (lf 132504104607919) (lf 132504104607919)) (node (lf 43985633050636) (lf 7453367386077380771848) (lf 43985633050636) (lf 43985633050636)) (node (lf 16175194289) (lf 828759099868315690) (lf 16175194289) (lf 16175194289))) (node (node (lf 4228112411) (lf 8855301930079440338968) (lf 4228112411) (lf 4228112411)) (node (lf 101717107974297) (lf 1103472078054785036) (lf 101717107974297) (lf 101717107974297)) (node (lf 1794259) (lf 8781442889593360089100) (lf 1794259) (lf 1794259)) (lf 3227913)))) (node (node (node (node (lf 548899) (lf 3277079) (lf 548899) (lf 548899)) (node (lf 35736342732817) (lf 9150638986443679940632) (lf 35736342732817) (lf 35736342732817)) (node (lf 34638576050203) (lf 134702925594644) (lf 34638576050203) (lf 34638576050203)) (node (lf 14094483606) (lf 936831191234035732) (lf 14094483606) (lf 14094483606))) (node (node (lf 1663115) (lf 3219847) (lf 1663115) (lf 1663115)) (node (lf 88859811120685952352403462) (lf 8855355984270085161004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6644359235) (lf 1103489672254357546) (lf 6644359235) (lf 6644359235)) (node (lf 6778798148) (lf 7674584207470803320854) (lf 6778798148) (lf 6778798148))) (node (node (lf 10805715081) (lf 1116991672963498036) (lf 10805715081) (lf 10805715081)) (node (lf 130303739076749) (lf 8634058111277509328950) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 74772696432648) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726093) (lf 909811793030365210) (lf 15906726093) (lf 15906726093))) (node (node (lf 101165808427144) (lf 1117018061242564708) (lf 101165808427144) (lf 101165808427144)) (node (lf 12282405043) (lf 8634112164368642523208) (lf 12282405043) (lf 12282405043)) (node (lf 5302214727) (lf 909804095509004300) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 936856486981271620) (lf 1728691) (lf 1728691)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 864779649745617040) (lf 8633913981795782049820) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 35738356244527) (lf 1103469879971020826) (lf 35738356244527) (lf 35738356244527)) (node (lf 51683154083866) (lf 792721498568917012) (lf 51683154083866) (lf 51683154083866))) (node (node (lf 112710479093893) (lf 1035911486239457304) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416491657) (lf 8633913994989921583156) (lf 12416491657) (lf 12416491657)) (node (lf 55530505150531) (lf 134704134553680) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040911047) (lf 7453277321781414592534) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161240211) (lf 1116994970222804999) (lf 14161240211) (lf 14161240211)) (node (lf 7449600047) (lf 8412616119798322495546) (lf 7449600047) (lf 7449600047)) (node (lf 99739700883462732043010058) (lf 6493947543058389352456) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833839) (lf 765702102512386084) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 120409073901723) (lf 8486204919017992585240) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973740197) (lf 9150639022727563657306) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 6272586616372495335436) (lf 1712209) (lf 1712209)) (lf 2007277))) (node (node (node (lf 13221798021) (lf 3277119) (lf 13221798021) (lf 13221798021)) (node (lf 8338730055520019054755) (lf 8855419025868775440412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953575607) (lf 1103490771094913056) (lf 12953575607) (lf 12953575607)) (node (lf 14967070927) (lf 909820588183601172) (lf 14967070927) (lf 14967070927))) (node (node (lf 647215) (lf 1053928084040663068) (lf 647215) (lf 647215)) (node (lf 90068884478223274941366282) (lf 8633995059783214399540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1026930679425286276) (lf 1103492972668338246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712081637) (lf 720660608680460314) (lf 16712081637) (lf 16712081637))) (node (node (lf 10256632912558071889926) (lf 981894678989979720) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 62126769446957) (lf 8412616123096857378880) (lf 62126769446957) (lf 62126769446957)) (node (lf 8634004080183119200394) (lf 747672310840082440) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911055) (lf 882806693175001126) (lf 16040911055) (lf 16040911055))) (node (node (lf 88521223397517) (lf 8855247886883911794712) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015777091735) (lf 134702523547656) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178546321) (lf 828753600296828940) (lf 132505178546321) (lf 132505178546321)) (lf 17248952513))) (node (node (node (lf 9740205143287027277830) (lf 3178833) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 125905692565667) (lf 8855256905078282829868) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691389105) (lf 1103503965503078436) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 1071967769371164692) (lf 7181475939) (lf 7181475939))) (node (node (lf 7600842271574581133446) (lf 819754097556504628) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1417261) (lf 7379535399074901999670) (lf 1417261) (lf 1417261)) (node (lf 15503843527) (lf 6124949611188743929864) (lf 15503843527) (lf 15503843527)) (node (lf 60480320782378) (lf 7674611231267590848538) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 48930482233367) (lf 1117004866834595916) (lf 48930482233367) (lf 48930482233367)) (node (lf 106114751766673) (lf 9150666030031676768320) (lf 106114751766673) (lf 106114751766673)) (node (lf 112713566560397) (lf 891787498916200456) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248952529) (lf 101166478983210) (lf 17248952529) (lf 17248952529))) (node (node (lf 6375858207) (lf 8412616101106624823320) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184567) (lf 134702523580428) (lf 136902151184567) (lf 136902151184567)) (node (lf 14698569875) (lf 936849886958714892) (lf 14698569875) (lf 14698569875)) (lf 3178765)))) (node (node (node (node (lf 1204357) (lf 3244315) (lf 1204357) (lf 1204357)) (node (lf 87045020344130017658339344) (lf 8633850931400998748188) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 34088820228122) (lf 134704133701652) (lf 34088820228122) (lf 34088820228122)) (node (lf 991321) (lf 765696601867108372) (lf 991321) (lf 991321))) (node (node (lf 80999653353768227677749252) (lf 702645113813434392) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503646887) (lf 9150611975841031946284) (lf 15503646887) (lf 15503646887)) (node (lf 13624713411) (lf 1103512761998884906) (lf 13624713411) (lf 13624713411)) (node (lf 15369543845) (lf 7231871356900223533078) (lf 15369543845) (lf 15369543845))) (node (node (lf 14027071633) (lf 900819985864507403) (lf 14027071633) (lf 14027071633)) (node (lf 1062944631225090188) (lf 8855464076158700388406) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027399365) (lf 6124994647185017716744) (lf 14027399365) (lf 14027399365)) (node (lf 16175177901) (lf 828753601639006240) (lf 16175177901) (lf 16175177901))) (node (node (lf 50031738740763) (lf 1117019160754192486) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550856883) (lf 9150666034429723279432) (lf 12550856883) (lf 12550856883)) (node (lf 7449731143) (lf 1071933684510261260) (lf 7449731143) (lf 7449731143)) (node (lf 2007221) (lf 936859785516154954) (lf 2007221) (lf 2007221)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 2483101701) (lf 2483101701)) (node (lf 2885984291) (lf 8412580074508629049372) (lf 2885984291) (lf 2885984291)) (node (lf 34638576148527) (lf 134702523695130) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066907) (lf 87966836064276) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 7526974222789667537028) (lf 1116976279532273688) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515697) (lf 8043645206227906461748) (lf 1515697) (lf 1515697)) (node (lf 6778593349) (lf 1103489673596534846) (lf 6778593349) (lf 6778593349)) (node (lf 131407143526567) (lf 936849887629803542) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3556941843) (lf 900825487650652224) (lf 3556941843) (lf 3556941843)) (node (lf 16040468655) (lf 9150485882748046737466) (lf 16040468655) (lf 16040468655)) (node (lf 99740291233317385788735498) (lf 693629115311538184) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503516619794991923246) (lf 882795692824231972) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 8043618172539944263818) (lf 7379472332187444281368) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 134152768102564) (lf 9150639028225121796196) (lf 134152768102564) (lf 134152768102564)) (node (lf 62127843418185) (lf 7453178237092054122508) (lf 62127843418185) (lf 62127843418185)) (lf 17248805055))) (node (node (node (lf 188423) (lf 3227973) (lf 188423) (lf 188423)) (node (lf 55528894275619) (lf 8855464061865049227292) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325103) (lf 1103503965234642976) (lf 12819325103) (lf 12819325103)) (node (lf 1827023) (lf 909823886718533652) (lf 1827023) (lf 1827023))) (node (node (lf 1302673) (lf 1116978478823964700) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 8634058110177997701172) (lf 129204361732267) (lf 129204361732267)) (node (lf 56630151028807) (lf 1103496271471706186) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876169) (lf 8781388854094412939290) (lf 1876169) (lf 1876169))) (node (node (lf 10268893331) (lf 1035937874518523976) (lf 10268893331) (lf 10268893331)) (node (lf 11216124826914795126800) (lf 8412634137495366893632) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1679437) (lf 7674638242969750470664) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 101166210547750) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10537353356) (lf 9150404799263056248856) (lf 10537353356) (lf 10537353356)) (node (lf 105015642742935) (lf 1103492968507588616) (lf 105015642742935) (lf 105015642742935)) (node (lf 1080978823360118928) (lf 828755799320117260) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3227907))) (node (node (node (lf 110511187435657) (lf 3211615) (lf 110511187435657) (lf 110511187435657)) (node (lf 12148056197) (lf 7379562415175108132908) (lf 12148056197) (lf 12148056197)) (node (lf 106115288670369) (lf 134702523793446) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913024035) (lf 6493947550754970746902) (lf 6913024035) (lf 6913024035))) (node (node (lf 3288473613) (lf 981883683873701940) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 8486367065097252634678) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166964805) (lf 7674476113383164837896) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307900334283) (lf 7453277323980437848090) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 48929945329673) (lf 1035947767908483083) (lf 48929945329673) (lf 48929945329673)) (node (lf 16174817457) (lf 8633995070778330677320) (lf 16174817457) (lf 16174817457)) (node (lf 130305886822541) (lf 8781587002582412951560) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 909820589123387434) (lf 974947) (lf 974947))) (node (node (lf 14966595743) (lf 9150485864056349065240) (lf 14966595743) (lf 14966595743)) (node (lf 12953526453) (lf 1103492968776024076) (lf 12953526453) (lf 12953526453)) (node (lf 5973254165) (lf 891789697939456012) (lf 5973254165) (lf 5973254165)) (lf 3293453))))))
set_option maxRecDepth 524288 in
private def p38466 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c1dd43bf8f3e0efa1dcc79f07713f060498fc0837b024c0de41bb812606ea0e0c09303813fbe3cf8fee9f6f01a47db511d8696427288dc7a50f15446639087b8a22f019c0fd818702d54246848806ea22b022c09481c70345444e3478036a22315ec2ee508d820a4232887c06703f606140b5510d8e4a0c6a838c329021211ac1ae483fa0e220fa885c7250b014426835885490871c6418e48219086208242cc88510b120d641a889310a921d642d8874a20f17442c051058fee206e44a881aa207022407f82ff008a027a880c093040a43ba87fc06903f60f640b550fd83f603da87dc03509b143e60b18616a12f425c16d4fcd812a3f327ebc0511fad43de319878aa1eb16c4361507ba0fe0a4e03082929013019483d40d990120362879c061078e41a2878c1210b4a03da877c12121db169c07b5087a10e028a875c36b01ed43a61b680f6a1cf1d7c2e450e588d6087a871c08d0fc1438643087eaa1bf207443150dd87f20f8285fc495217d41a683480d8a0730cb481c50db90c621be44b886e90cb025419c80f68ab3025c2ac480380ba036440188950fd601cc003903c86f70dec07b480781b2200c403889511261fac43280710012138286bc0d91006201c44a88930fd6219486b84e08abb025c2ae50d980d20cec07b50d383de022c86950d7801201ca86ac3c71071434e09690d1878e1f82863d0c70ab9433e01d80a28d4b1a943c550cd8fde2102864c58f00ba125486450cb80ba432628284e290ef21dc2e450c7805203da862c5d501ed203640680d8a187036440188950fd601ca860c05d02ea055285fc6f10a7d106620c878aa17b200c06c503da07a0a4a85bc05d216d42ee3f7884ca173040c03bc05d00ed42de01f806ea16b05d40818327107141de02e9060a08f11ac1b0483980ba41dc44288390522004c0039046a0ef01743f9881920ed41a6834829490af223442b50b3a0d6207a826c01901b241343ee4845910a211282ac09520a9217e449885e90d7216c4355087a10e0362402c80501b142c620b904f81b2413c0d15091a122087a857c05d01f6027c03890ad8fde1fea16ac08d05a9210e4468842900321f442d8800a157211444287fea06703648198070a15313c430d50a78bce189c301480b90160362852c38b0761428e15c832085470a8c1f050a1857e122a84fc38b083942762d480f6943b043c50e509b80ce081c1eb816aa1330e2c1d7509781b2413441f483d912a20f284ac20b01ed424e4498834a12320943f7c8930fdd4236030908c902b05d410f47e180be036440387e1102a056a847c83f20e20d7a846c03d00dd1fe644b87f8a06b40d41af507d811a0184121907d05ae20cc845c897107d41a68348834a113018483e5087900622543fb506581fe0bfc1af4a1d8122013c05e4831943a289c1318a5a8fcf013c0ef47db906220e43ed87e70fd621a48325085900e0362832d06500e5420e06c84e3100e42064498864a0ff20e44428868a0fb090c149507b8a4a021283cc49509d141de037800502a541d604f835d20e71fe4838c897109541be04b906d8b4603da833d06701b141ae4498814a0d3224c403506790123fcc0a948518fce2142832c00909c5204644a8810a097017c825506380be00fc081817520c301bc82fc0d9206740cc3f5505d911a208282dc51309a9410e8218830a0b307b40a95057912a20c240ec8971039415612382f490c32254430505381b2201c3f0886509c1414606c904f903a413644b8804837f024c0df504b825a412606c88070fc220540aa4817902e223441b504782a601bc822c811208722543f5480f912e203a81dc09520753fae04b8feaa0831f9c41c503f8cee1bca81ec83901b21f9c405503b86860bc20e1c093038540e61218290838704bc0e1503786ba40d606c88492067225440150318b6e1602817c093038540b63e787490f89094612782510f3140ae2e1866aa05301f40ca5027842a19b2812c16507c9408e058858aa0431e843d4501f833a073a3d8c79f0f6140761a7846c8f630e5c1dd43f78f361f541fb87b0a037179c31b50198f360e6420483baa02f086423750158faa1e6c20687b0a02717543be5011885a10bc1d282eea01f403c3cc436f87060dbc07b500f806200cc349500d84aa0d14177500b86860bb2804c34105dd178e38b854b0b0117662ec80e30bc5401e00f803309a540162168431012a091c1a182eea007184430581389fb712947ed5001812e16ac252855c9fff1e7c1ff83b89ffb20c444a884890a722544294ffb8fa21ee27fcc0e301e608c27fbc009000a00042c8850309c205547fac8671fe7223440b4ff189f21acc3cc4fef87320ee27f6c0e901de00da125c24904961e627f5c5ad0ab93fa62da80f69fcf1e4c30a4fe5822e07ec0c28230847303740758234846708e406f82329fc71e6c3d84fe18b4e17827efc0f104693f7608e83849fb7025c2d585549fab025c24f8fd49fb316940358513093a13e27e9c5a51fa53f5e032811b0a4202127eac5710b4615527e9c51b0bc11eb63d1862d0f593f463c787b89f9f14c431a4fcd868a0bc27e5c24d05d93f2629886f69f8f1c943dc4fc58a6218ea7e1c13703b53f0609b81bc9f7f1e8c3d64fbd8f5a1e0c1d74fbb86ae1d9a7dcc391086a106a7dbc24d06820a827dac3570601) (ReplayFast.packedGroup 6 0x234c909897e921308342db867091a7234c4cc85ef12121f3c4cd808f011219142a5921d12dd234e48487d11292022c047808d24361be44698787084224d491cc1b106f717bc323436986d20dea91bc74d01ed48d61ab830283a7051c0e9523386961f1a918c6fb0f7148be172870a93171e743dc4909931648ac4bf922f1292242449a87b90f1e486c46981b10cb2191a917c98b245e24d4484c7b9011602343cf9217121148be915897f08a248b632c87c6a457022c0479212a4530b942155217871610824c5c98b242e266a913c24705dd262e912896f0e2e1c844cc92231315489604780892439488e047808d242948861ff83bea43f0dc4243521d8b8215aa90dc08b0112486610c81d0a42f023c046871b0e26262c4cc92158cee1be2909c5e70c754846030886921024104842800f0525483e047859b11114836048811101ed482e02a80bea413105c2245207823e08d2902c7f910c5480e08380fb020a37aa900c4e323ff438403951fd83fe047c87651fb80be41e47fa815aa3f3073404f51f78d161c228fad0e100e147ce02780bea21f04bc88751f18cae47be2f78644a3db080409781baa3d71c942c451e98c7e3f028f3c46b03d242428f2c1f3078e054a1e2c32d048642343f59057107a40e416d83c5078e10728f1c69f09b147860cb816aa3071c548c151df837606fc09b8644a3bb0be411f9152a3b71fac03951d9817607728ebc03f00e5444e34891128d7b1af43cc51d582da08da254c0f1046d129e25484a70f31474e43584e0a163023419790b0a12f02341978417212d474641787e48907120c3dc51598b4a13e218ac31522b1473e3a587c2a39b179c31a51cb847a42dc8218290a3930e5c1dc51c78d5214143ed9088a38b145427c4e038b2a380a8e1c59311114706033820701ed46fe01d850b0ace46f603891bba15a02828dcc20902d546de0c3822ea36b1c5c38751b38ea61f0a8d8c47708cd46be0fe8234a35b1c4c8d5c7430e1943f603390fc8eeb1dec3ba87b8a35319d434d51a781f600ec03751a58c5e069a8d1c7d10f8946861058466a33f1c748cec7cf0f71466e20b81ef034546661cf8430a32f1c7c18f5195889e03da8c9c33d041643ba8c8c71d0f713fa61058fe8a25b08fc16b912d04d9463e345870ea31b1244270518b8e8a03da88ec20700ce44728c4c6a309f1461e25084d6a30b0f6c3cc4fe986963fa28c1c6850e1d4606389870ea2ff14842ed513d85fa44f289dc109039a010c17d913aa2fb134c26b87210b0d45ee0aa8ff30fc51dde3b98776a2f316942ed4777822217823b9c7770ee61ee28bbc38b08350c5e18b87b8a2eb143c03b51738722107243bc88910ed45c63df87b8a167055485981a4a2df090c82b883d05220b6c1e0916d882a119a897d12f00ed45ae0d1882105b545a63f78072a2cf16cc8b2c49d09f144d6082850f226944fe082832505f244fa8afc1fd22bd458e3cf879b0825458684c814aa2bf11e411b515d88ce0d2c3e1515b8922138a8acc57d0181455e38c831aa2ab07b40968154a2a70c9484782d6a2a3127428a84d6a29f1c5c3dc514d83da05528a5c43308dd452634f84d6a28f10542348466a28b1fbc0375143822a15ec0605141893a135a89fc23f007e0b5c866806ea27b011411f913b813e42ac16b5139a0d60552251d0cd00e5128625184a10f3144de02983170afe030289ac75f0b2a1722899c7cd1fc544c60fe8236a25f1fac4088154a25b20b4420512b864e44a607f804505fe41d2893c11f0bb544962df8568a247179c890c4bb0c0143fe835815aa1e320dc7f9815aa1a705d482c50cfa0fe138a865c12d02b541d60449074a10f0224843503d80c240f2834c06120d13fc60358ff08fb7018c3ed506383ce418a823c329208d42fe04790bea183168432a50bd8666434a83cc59920f142be04490aea16b01ac878507d83ce430244bc1e7216922562c890ca912702248674891865a41f2039c05d00e501be02e806e80eb017403a407180ba01c20d1c08b03450a4603082908147022405140a78112029a16bc08d05ad069604581a4834f022c0d344e580c61392271c06309c5027e044809e8a73023c29c44e180c61382274c06309d1139e03184e6852f018414b429580c20a520adc05f02b5055602f815482af017c0ab415980be05620a9c05f02a514de04785368a77023c29d453d811e14f2050c0890141029604480a4911f17042b442db811a0b6a29fc08f0a7d0b6604682d8911b061c87f47df91261f7a416c8931059222644a90bc8fb322543ec4887912a2222436c89510d9216e42d8890910b216c443487d90b621f2441c885111d20be442882e905722344414827911a209a3eec8970fb91fa644b882a80331fa400c47e58fca00623f1c7e300311f7e3ef80188fbb1f7400c47d98fb20062848c10300ba424288fc41703de0cbc221503980c240e282cc12d00be416288ac1e52229403604a900ca0130254804500b812a402a7e9c11b1fa53f8608f8fe08aab025c2aa40c581220312060c09101810ef63cf83bc8aaf025c2ab455b812e156a150c06905410bd604a82f485db025417642ef812a0bba178c09505e13f2e04a8fca85e7025417944f980d613e20b5c06702d502160328084817f024405f40bd812202f2061c09101851a863ce86a08777)) (q (ReplayFast.packedGroup 6 0x38bc70f8e291c3a01042868493011a090c03887eb241e05443ec43c5878a3bcc2ff8ef8878b049c6af908d0fd600f402f808d04860f1437787d91e32124c7884d5f9dda17fc77346ef811a00f4093805f0dde1bc47748f17211a090c3f587d90bfe17ec24d4d419b6e36e46c18cf51b8a36d46a083c49a5b04d4212894d8cb240ba445c127025a360a1dbc3c103fa11e43cb81870c2a346c30b806b0b620edc4a6888b1b4e0cf423384251a41222e68d8797030e185c03586150b62062c0fe920d067a348c75d888b020e3ae469480550bfe3aca694c79122e234162be80c10e3e177a18bc79100a61efc18b87b90afa496a445c18703161e5c30b806b03fa18542d8920d067a348c01e83431d520d1c74d832302da0e1c219888a929b07f47088d81067a48321dbc3c10f2e061c30a8d1b0c2e01ac2d8818b02da2534191834706860edc7068d811c1e34140828791070e10cc4459171007e010470591371c29222e445806e876f0f040c387970c2a185c2d8806b1a3625341a1834706461f040c5816d086619643df83b69a3f04d481743b7870e347c71583b69a3f33cc6d28d1f1b450ede3cb86170f221ee41db8eb10bfe3ab4693c49d00aa15fc060872309b10ede3cb86170c2a16c41c383b71a3e3a9c7528d290fda349c37586f120023a82694c03d1abe01c42be84fb0bb5349e845927f1d1e17fc89b8e9e9a3f4234445c7eb20ae42243d283ce876f1e5c30b86150b6234b468f82431c2e34a43af8595076e1bac37890011a4d0ede3c887970e76222c84582d724fe0bdc68e824b00a60edc0608721051538ae3cb86170c2a16c43c8810d020a34a467987b91c2f15f428c85da929b07f423c87c10f2a119c211894c9abf42340388ea30a1e3a92699c7dd0fd934860ef8234929b11e40fe820d0866483407b8daf1b4a025c3888dab0de211bc4a64d1b8f2e061c30a8617031605b423c81fd0782036c07080f9023e044408e84670cb21f0420a8423084a0e9c1d28d5f1a66346c6c08da519e636b46d783251d261d7c2ca87eb110e1cec37586f1200236aa68dc06b1c2e010c68d8eaf1a523b2c741832505f6072c857809f0a1a1fdc761883d093a40cc01b80571d2d346e021806b1a363ac46908e7d0a1e072c8df90af1d5a0bfc24e92891d21346e021832505f638ac16c8841108a1fbc3ff806f013e072c68d4e2b85f61bac8008e2b1a5a1bc46934e2b808601bc3f687f91126027c2b181cb1d01385e70c8e0f1c2e3414287832505f600ec03887eb107a40cc16a8e0b04860a947064d339a66398c0448e771cb238ac73c832505f607b409681551dbe204c2cd908b1dd639ca73bc0891cee387c72e81ed025a0cac6f24e7781120c9417d8e771c5a341c287803b00e21fac3f987f5107a214443e90331e3a386c1528e1c9cef07b409681551dbe204c2ca858f211639dc775c2d90dd64002731cd8b1b3e360c6cc808d064a07b40968de58b2a3b7a699c1271a66398c6f28de11b6e0cac2ca808b03da3b7a731c127011a0c9473181ed02aa3b7c7f987f11d2633fc2ca8d029d2700f40374e63864a33d46e08dc5007a01bc3af85950fd6221c39d8d418dd61bc48008dbe9a67398c74992871a6a350419282fb0ebe423c698d03305aa34c412182a51a653b7e02f90489d27010c0938d5b1dbe34f2731ce631d253b7e0e581ed05f6068c882809e9d274a1c78d8ef71d260cac17d8243211a433416a4e93855e3baa731c043024e01bc3f587f30fea20f4408885110fa055406981ed1cc63c7474982a51dde3b7c8198efa9e3b3bbc77d82fb04860b52777c75f226a0d7c2af856305f63f6c77a4e939dde44d42af85631fb63ba2731cf1d1df21d7c17d835e9abf398c6af805d1d263e3c75d8f731bda3e2c78185950662049c04681cb03da413a6afcd3719f6357c6918d611ab2022c0e5812903da017c2ca8331209d3a4e01e928b0a1e01c43f5881b1d2637747788ea9039604a40f681a2a51737ac75c8f01250f049c0e5928583da44e440f81a29d2701ac41e92871d7a0cc46d390331d724a14749849d2513015c01b5287910e204441e812702aa034c06a81ed1e0a4a1c16d873f04861a8c1508ee2a50f1bac37890011dfd40ce11f82fd05a9398e6878e631c2239846c68e651caa388402e850f011200ec2ca833103da40ca346c68d0f314a166d38e111d6639fc0e591bea5070ddc392928181660c7241fc32506ba20fc16a527f864a08fc17c82d6a4fb158c17f80a320e60d7a93dc75f06c1497e2d5925ea4f3080c213834308cd49de213900aa4eb112c1cf842aa4e702ec0f052718cea1a62937c407077549b613c83b8a4d71eac5a652698faa1ee2933c7130f71499608a85dea4c71f54930c40f1fc5497e25284f88fa71c8c3dc44db8fa61ee2268c4d10046136a92ec3570b861d9a92dc1150181496602a8577093e134a92bc389075d49562088fe2a4a70e64218525187320ef2927c1b103bd493630f87a8a4970a041df52498106065a923c16507c549161728430a4871a1438452418a96191291fc1650c2948f60d88646a4771f5c1bf848ca4371e7488c499b8fae1ee24ccc6030f031e043d4497f84f20ef24b7c21b0ce125263bf8696926b12c434b48d38d121a1c01b463991a618e432c897e8c73234c327808b011e18e2469c08b011e) (q (ReplayFast.packedGroup 6 0x8da2dcc2f905a90f2e37891dc8017022c02e84790f2e1a941cc83a7222e33cc21184150f2a03e408f8111055e16e430a87c10cb208cc0e2800b1d723d3c7c68f7103da04b41e5832d0486207c82e80d922d6424c39a90888017002c09683cb250a41740bc87fd0c2e357c6f68f89108f00ec2b180a080173aa46d38e9b1d7a00ec196859500163adc6af91c71d6916e623c84130222047c07c80e3222e1a9420a8cfd0f82196411981c50b7233ec0f6884699f73a8c6d68eaf064e33ea423c05d025a0f2c942905d02f21ff467f803b108d33fe1e5881f21264174096808b1c0e37646f08d010486422406c873522d5211e04f82fb1f0116e60e2808b00ba211c01d8cff03da0f2c40f905d103a1fbc3fe80730142027c2dc82fb100a0c9c1958f4899ff00ec30b8d5f05721b9c36984f9093a33fc03987ed0ff2028404f856305fe3a5267fc50f0a163b12423c1c500ba33fc0f688471abe185a67fccff1a02022c8428805212620741e58da51b4636bc42390891abe1aa46d44cff8b22165467f8d5f1c01340619283271ba533fe2c78e02908f36946d18daf1b560c9412185950ebe1bc416d873b10b6211a67ed1170c2915f605283c108f21e5c0a886a5074e445c6798425084610543ca81fd046e08cc07c811f022207142be861499f700ec17d8243013e42ac16a4cf58d820a822bec7c10cb2185c6af82b9055e33d42be8db91dfe3bc47718f051db60cb4378913c8afb15f419283271dc115f667d8db71df63bdc76c8ef5007615f267dccfd007633ea67ecdc51b8636fc6d986f102f244fa67dc2fb013e1fec3fb87ef107a01bc81981791db933d66d08e811d0a39f473f8e831cf600ec198857d8ebe49f2052c3c108f2054435283a7222e33cc21282c303fa02942be8cf519f3044411b4cf383fa1ffe08e82368d4b07f423380e1046d15f604582c308f207f420a8423046e08cc07c811f022207146798cfb19f233fc02f81ed07960c9482e80d90b26165468087c11a0502961e08151014a11e40c58232879707b409681a2831706640c540a5858611e40fe80a5046e08cc06d80dd01c203e408f811d038a119c20a8423084a0e9c1d28d351a7a34dc2b1856705f60c9469d8d391a62127c42280370ffe00e404f40a588f207f411b823301c203e408e81c508ce105421184251a6a34dc17d8325014a42ac698400b8b361bc419881010ac602843fb883d10da14e429d800b002e483c0cf82da878b179c7e743b7a28a1fea0a8c797030e185468d815103fa11e4696818b235d0c5e856809e831702640ef415183fa1e5c0c386170c2a16c40358d1b19ee0f0423c8d2d0f82062c0b68795076e054404581ed025a055440988192116207444183c5241a0c8c2be83cb0d4a344c67e8d07020a3b7c2cd85331cba39e493f83171c9d341e03581fd0b62483419e832319ee1f047328e551cc2166c37892071a5202dc39d875d0bbd33f60b6806b03fa16c490683231a260cf40aa8ff30fe220648208813101e00f467e908d1a1a341c7c585ff1f09344e083858f1dbd343603581fd0b6248340b69207038a34a422f814b0042007c1d583a89a0f05b402a849d00d607f42d8920d067a0c8c67b8d291ee201d484484fb231133f601e806b03fa16c4906833d068e0c8c0b6815520d6017c3e08d070bfe33f402a8d0d1ea6166c84281071a523d3a686c1551fe61fc46904cfd9e9a33f47b34d079ea23db467ec1050b363b7a352c797030e11e430a8d1b02a20edc0f6812d02da0554409881d0afa193c8e643cb878207f423c8797030e18543e086170b6201ac68d8cf70f2a05441db81ed025a05b40aa8813103a15f43178d5f031634b41e288191106203c845906b0796344c6bd87910f7e1ee469385ff1add15f60fe81a5038a08d21e5c06b03fa16c4906833d068e0c8c09681ed0116017c67b83c10f82062c1c386330afa354c6ac8d6107961bc42cd86a50e7d15f603581fd0b6248341918cf708f21f040c58cfd210a04342be8d5b1afe1bc493f82b91a9915f603581fd0b6248341918cf70f8205b43c892071a52071402a845f0f7e15f43dc4cfd83fa16c40358cf70f82166c299858f1afe357493f83171aa115f6065810d0afa35c46be85ff1a2915f6682857d0042007c01c85df07521d741d5814b1a1a3464378873a99ef02541a180f6878b05b409681ed02aa20644418813103a422c835808b00be07f43e091af038a4a140d284150c5e119c1918347067a341c1e28d3f1a0633dc67c82431abe33f4378859b05ae1cec1ac90849abf40047ed8d418e2e1c2a69fc12d03da0554409881d034a18bc7f987f10116041476f8d21008200f46cf8d930b363f546cb4d21820a01ba683c1551032220c409805f1baa36346f68ddd19f637bc01e82430fba17fc2478de71a0e032c9018fd90a263f84351875d0e79341e0aa8ff30fe23b7c85b80710b2a166c6e784fb1bd637a402b86ef8ae2134a1e2c1551fe61fc41e28d0319fe04346f243c5a406398c01e908d00e2376c2878dd882a30edc23c8797030e185468d8617031605440fe8d2d1a4207f403585b108be48320a8c3c103fa34b43e084dd02da1e442338323068e0cf41a186590f7e35043dc8d27078a1bbc0a88e211e0617fc77e46ef9a0e34fc2ff8d38878b15e47ed4151820a017c1e28e271c5a) (ReplayFast.packedGroup 6 0x19224c0c5c30ec125f62e0866a925b176c26985bd09763e5a480c8a9125a23de3ea80871fc523963898da891c3130434b48d78d9e0a82468c71b0f7122e604880931ba922a630f87ae914b193c326417d9c72388c0e48d8e810f1034043817d115222e447283ff11c2102c4528391118b05141d848b986e2024404a831904b20ffc3d587a3213223da454c40d1152021a45ac091012a0de449048ad871222b2458c389076105f6206808702fa22a648c840b115122b60a083b091531eb4456417d9b8a102c0be80e501b608c20bec40b07fe103c04b8095115223140be82cf11ae460c46888a184c642620bec8a1012a05f471a8e0f02ee396a0bec8a1012a05f474381731e4505f60b7817d1d6122a6205801d07fe0bdc207809701220254016809313320b3c4588d6f1b6e36846d8816f117222a48c1828b116a098c6d948b188160ffc0ce8de11202067400e8999059e0bdc04b8091012a00b44c088b123060504145897d04c638c40e48d868a5f14ac297904c9b6f0bec17e81cd1da20acc7664d6f8122024c6c182fb05fa38841598e1a933302546e589990392072c71a49999b96024404a8d8b038e371a4c0c98111ad233630f8998919314c437948c78c4236b244ec89d0286051c454489d9142051446240879276021c6e28d6f11bd110629886f88137179c31081450c05021e0488093010e237c1ff8917113a110447a809b012e024404a8093118e098c4cb918313520b3c6db82ff1de1231e0488095012636cc76c82fb1db522761ff891708ff096484c4441812202540498319013711fc0ee4087810e026c04880950126102c1ff88c1122e05046c18e1b05fa387a04dc091012a024c20582b307fe230448b81411b06388417d8e1e810f24b41c8841d087e110420588f5012202546e788c111ea227423480970122021c04a8093056609e418e89170e321c940a089a912f6360c7148e21013614b481b440f81ca00ac0b588c70816231c4648dc5119a103c6f08da711be24b46f489889b9f0dc418c4dc18fa21f1a4a1c64f0c6d231e20788cd1b8a232401580e502d6039c2338943118e104446f4da58d621e624a1d1331286237a6b7c19d1bc226224a1c0931bc226240ce8f06918f061c6b7440f919a232401580e502d6103c46388cb8f9a4952463c92d086a254a207c7d111920394015816b119a37842078dc5118e067421980970122498449683910f8a1ca446589af128623d421082cf1352369438b85870b6e1d826d2c9af01d2036c048809312f6177c6e04943935e03a406d80970126250c4d48da50e4a25ec2ef85310b823c524a1c097012a1c64387878d1ff5232e4968391012202543a189a906fe232c47a89218e3e0c72465c2cf0841231e46388df086a232c6ee9260881f26244908ddb086a3f8c20789429b83170404e8dc09b97024404a80931b6e3b3c0e68e1e9b7b0b3c7674da5812a02446d24dab8722357a4c0c19d130136a604b8095235536961b8831c9aff19dc34c4d6f8122024c6bf8da4919b37846e288c9029a35bc49088cd072236a42198e009b5336a430f8dbd1b5637ba6dec091012a105c6f181cb1cb536a60488da90c3e39b40e58dfc9aff35fc71d81cb1b9536a6049861f1e1d35be6e288c91b5235bc07280db046a381a6b7c61f0f460e440a68de5005606746f791171add36966d28ed49b5300ac6e288c9029a02440498dbd222e36a46e74dab8056445c6d54dcf918e187c70184331b9d36f66e288c91c0e1f446de4e07918e187c0ce8dee9b7b0394015816b029a102c6de4def8122024c6f78e2c9b7b36f4701c3911c031e8c1e74de9872237a26f7ced7039a370a6f5c19d213d37a60ce841c9bcf17842c34de5919610d41e74ddb886a376a6f0c0970126368a6eec7d11195376e3e889429bb300ec03890ad1125375611481dc9ba71e7c3dc4dcf812a024c7858f77082e3e426e6c43508dd23e6048809303b9232647c88c91b8b024404981de9b7f187c7df4dbd886612226dcc34f0ec936d639487649b5f187c6d6c5e70c0535ee3a1877c9adf02440498d6e91f323e46bd8da7127636ae04880931b53187c6b74da78faa3f8a47ccda7005603940b5840b11f1369e01580e5080a05aa6d2ce25039a36f26bfc1c703923642497c1cb1b9923e649780e50056246410c8d7b1afe24ec0b58187012623e41c48da50c3e3b5a6d2c0911b4a051c6c246338c6619cc3c54da583960ec26bfc02b01ca10440b54d7b925e35fc6bd4da38bde19643264d7f838a039406d82349af735ec04882191b92072c71c4d7b812608647694d6f9cd63c2c0e58df89ac301540604d5f859e106a6aec7b31ab7094c12a87989ab30234192880a9aa7165c24a84e921b614fa6a8c061047a1f626a6c49d238934fe2cd84950d5213a269dc6a909cd34e61bd855c9a6f023c2cc88889a6b08f41344d3188020efa694c17902b1349e10184270375346e08e8d1983fa03da68ac11d1a2707fc07b4d0d9f32142c7d14d0786720c24681c24705d91a9603386a49a0319dc34d496b99ee03dc049843092ab34044aa84bf12d5340626084bb12b533fe1ab846c99fb47d42704cfb9b3605e46c04cf38e221c5c2aa473590ea0062352c06b0c3115f62d987c282a3047c0888d98814b164428291ff09cd002e23c81fd07820544052857d0016)))) (q (q (ReplayFast.packedGroup 6 0x3482122c24505413e2e172831a9f1308a43e884889f0b015405e412d811604b40f6904c9f03014429180849efb1e843d54f7987121e2a7bbc0ef01ba01ac032802900361b7c37284d90bbe149a7bac61f09be22fa74ac6a91d293ae607780ed0e3a3ae27a1c1cd1e853dc60eb80be9edb179c3004f6b8c8206f27a8c1e71ea13da63a18f678f9e1f0a422c2d5108a35627a9c3c124f1370e0e681c71b853d460848ede9e9f11f43dc4f4d83ce3d2609381549e8f07d40aa4f4385fe027a7a0c35708e93c8e0f98ec6841f083c1ae4f218db60a2a78ec1cd01fa028278dc3c7112d3c6617f80a29e2f01ac78ac0670c35120624087b89e2708f41484f11859e3ee2787c06b00ce1e4c30d4f0b9e1635942868f929e17141c27f8d62847308e4783c64f0d493c1608283271dff222476f87eb000a01ba77ec24320793bee13183b49df30cb48444ef78e3e1ee277ac1b11d3d3bce3c183b09de31b2426b4eef90ce42047f99085001a0552774c7930c2d3b8643788329d8f0ccc86a4239847239de30e866a9bff14047cb49778052006c8a4423980d6019477082391aca143c7ce43b7876e028211cc23912ee143c770806b00ce37fc0b88ec69bff3b844bb850f00d639c22e2c1751c3108e64bb850b0a1e3b842de85c509f601ac014801b1dd208e426b8fac847308e4285850f00d63eb211cc50f0d2a1a7c035806900ce019400d8ec71ed239c40c78f41007a049c11e90b70fd61fb440887f90fd205548f2826d03da3ea417b8f1308f239dc11c8dff038a0282774c50f09be3ba2776c54b0e113ba63d788be92ef187477085bd1dd2137c77687af12ed3bb6032806b17ba467a774c4df0b863ba2775c7250176162a770c5c31dc2140c26f8ee98f5e26aa751c23d1d4514de24a8d3f21b614da770c4fd0a0a140c0328ee11ae53b9e24a85369dc707b48254ee18052006c27d86db09ad3b76478891304c6264a76dc2630d393b667678d649dab005c00392009da30de42464ebb80ce019475d4ecf8a0a142c7c94ecd8fd621842704ecba40a0282752c7231ff53a2e0a2860889bf232c75284df1d1644cc20680eb01ba08dc373806b00ca00a400d86e30dba3ac47658d7709fa135c6b94ecb80d6019c2828ec702ea3cb2758c5c311753a2e37388cb1d4a03ac06e806700ca22bc745840d046e3ac47468d4b02e238fa761d0b70fd60a3c4444ea591961b9c75244dfa266104426f4899a1760d7a26fd015226603bc07580dd00d601a40338065046e1b9c15f82b90da61b8c2f08ea51afa3b2c7b58fb11e863cc47c581751d620c9c44c88b709be418a752c6210c3a22ba6abc06900ce01946ab8ea502ea3c8275cc7170eb53a2e07580dd00ce05b475c8ecd02f206047618e8a9d9b3ae40b680eb01ba019c76081751d863c9a75cc16d01d6037475c8ec39b4e08da75cceb900ce019475ecd6902ee349275dceb71d763444033806502de349275dc0671d6e3ae60328d469d6f3adc0ba817b1c253ade71c81711d153ad687882969d6706c40ed4eb1915e086c49f48c388a2122a44fc8c3113d3abe0348067072e0f92756c7f110ce1414754c4e1001201c2753d04502b13a8e193903c8fb71f6c1494ea185ea3a7e1cf842c9d37124427f84e09d2f08f474ac335052521ee8b4887a9d27013c08780849d233fb427c4e8f8b6613e2743c68b0e213a163e791ce9d0715dc740c49f0aa939fe19580ff210918fe31f902e929b11444a648738a721ce444188729cfb18c40d34e7b83ee0cdc2244e7983da432a73bc11103ae02f2732c5f1095a1e62731c6411fb5398619682969cbb07cc0ad4e5b8a8647c2448c1ed025a071c0b790b286b3023c3788243207a0a4c448883b06b2216c39c4e599c5e1e62727c20d08dd38d605d87250b0d38c6109846e9c5f16bc38084ad0aad38ae05781dc9c5338a40a38145136938a64e881431449227e44f8147114d230e0a181451185389e3a487c29c4b0fec7f14e238f0e0eca710c4bf1c3f19dc34b4e1d87de1ec270dc4571b81385e25e86969c2b1a64707c77f0f5538360fe8cf69c0f1e142fe869a9c07152c2c44e018cea1a5a6fec09d0add37be1ce83bc9bd31cac6f2c67b0de5377e39280bb0639377620280830325376e02a80c49b9f025c04a918e9b8f0d3c3b14db19e8a3d6c3788f62925b096434c49019202039a48cc091012a1c8c143831e9203024404a837104f20c6247bc279077d039e07388f7127636fc48c48d78c9e19ba2c2c2630601039e45488f711ea24041c88087125a235c0738dc713520b3c6af84330fa2372c4cf87c50e521bd433b89970e4226bc07480db0b0a1b1c2f04585812e024404a85851b62132c2e189689b971e9433d878a9b8f025c04a87170e1e19cc345878b0f4a267a073c8a911ee24b404b80910e3a161c38e85d101cd36ce21987c491af025c04985e50bce192c4c440e791ea039c04b8095005a1db438689a9059e235c4b480e9005e007404a86cf0db6267c27c899709ae12fc7be8f790d523d1a496c8a911ee021c07480db125a36cc37285de9b6f0bfc6ef4db3810e22a447b88f5125a36cc37289ae9b6725ec04b802f003a02542e08db11352460c4cb84d909823e5a6d8c2cf1ee924b64bd80e901b600bc00e892d12d136a62198d5e9b4316fc3b04d6f8cea1e2a4ccc0970126) (q (ReplayFast.packedGroup 6 0x4a3a94cd29706e6219294bc02701da0bd2947c247251d4a561bb8320a51f09ec94752698f3649a202dc05b06f54516163852922894a4e12386a0a5230dc4190528f85ea03b401b4a37a2ee28da946c4cb0d414a1e37284d6a50b174c92dc4cd0b154826590920594c247e60a388b09fdb187c7c8c1470c05390626782890d4138ee0a38a6899db07e407b4b2f86f23fb2485c4cf0b151dee12c83b488431e1c0dac1470761016e0da854319da242c02d91ed250a10843bd8b2f0bc138ce33986f8965f146430c4a35828e0ed246ac27d0d41108602d80970a864a147c8890b0a5209348f685b703320b1c21088d503320b1c90a8a35028e1f3490b8b4b0c3e4a3430148d5833248240a38e3311aa187c8f292170fa22cba719c19924121f544a59286884347ec55b8421070e0e441f48aac80b7242c2a18547012e016c71d8e3301ba17843bdc77b240538f611c88fa9c770b840dc91f9006e048414483209c67242c2a180970ba61a948fc405b85c206e448585430a8e025c947805b0bc2037492d49458c3a187c52749038c3a187c5ca48cf8c3a187c5ce405b9216240c21385b70a860b1c04b852909f6174c8fc92050fa201ac034806700ca016c93088cf128a051c10c91e51c1239047198e3b1c7a342431081f50666167407d8806a51f190c2a180970baa3c5c8fc490385c206e448585430a8e0b1c04b8529120647e492dd25b006d357625f8d009217242c2a18d5ca51b1e1437c520384fa0c826aec6431ab928d690b8a349e1f08544f54d5da50a025c7c88d5d2405235690b8b4e919f233c90a88d492171ecc21486430f320b840dc858b0a86151c04b890b251a133c787528d812e135c00d8057240247e2903c5c30ce1252e10c81ce92171ecc21486430f320b840dc858b0a8e025c2668f0e9207240c90a890a928b251490a894a99db481c9428cec9363086c4d8528b828e0864605424d849a0d0417a5287a42e2cba942c0e101be0bd401881baa4fb08645bb4ced8a8633b293dc6e51da949860fc8234a40f06d432185430a8e025c0dc82e11e2e47e401b920724b7048413d8320a40f162c02b920186e60c820dac5430a8e15dc05c80b3036947e616e81b701ed33b604b8f910f8d317e67686630cd2317a7c8c3431a4e080c01280f6836b0c348fc81b50d413c3e7878036836b09543ca879d0c86025c7878037037206d47c88cf7240147e604c920723f1490e30192238f120ec2904d217146d481e0cc82c70a5248140e99217146e485451a520583320b1c04b852905ba06dc07b920503a64854467520583a623528fcc64323f200c401281b9036a33dc901c2f524030d143e551fb8df21e1c33b8421156947e669391f90f9533b662e866719d947e669387c70e520b1c04b85291aba00dc37b890aa3e7187430f8ad2a3d3187c31089d8a3cb086433848738b3621ca8f1c05723c5478610491e0a16307bc858509783de425a83ac0ff20e93d0e0848f429d5b041c75651dd8bde48fa73fc0891cfd473e25e8e00a38f043493d40a5820e02928e2c20b1a5946fe0fa91faa35f0cbc904513b864a44ea7c5c7191f153c660228f189cfb07c473e4d05822a341269ac03f1a6934ee2cf8d3a9a370cf468d51ab808647e2823c109208d42fe2cb90bea18307dc860507980c641e2857c03b215d3dae1028f6a9e3b010c78e4ed18fae3b4267ac34919e944de0ff9206a01b0ffc9254315822a0c52449c0fb11253f2e3e891369c4f0e64215498f8e2a490a31fc2050c7d25b63e78e26926308148f448fd8e064032476c7cd0f8923a61a08fca91cf239c38988e90e2a263c47e871911da098c498494180a60a2a498c089011a0c1447648eb8d9e1b9427c48e791fa23a447588e70abe24c44a088fd11d225b28c7c6a90fb525b64b688eaa3131e1431d49a1836219224c6c6470f2e10c2498c93111d7022404689a111d61c6c8b4898ca2d7022c0469216a28b1ca437b49738b6a25c61a280f692db023c04686cf0c72251e33d86f892831c9c047808d0df219ec499c6c90c7124c6391871f2446263a475c9a10e3e23aa474c8e911f9243e3da87c291d34894473c7b5011e022404688e90e2a1c8c38d872112e225cc47386f70df21ca43c387c5060610cc1ab89411abe243a474c9310f6a0224046896d0e4a1c7438b88e9131e26341818357128e022c047808d0dee1be439487870f8a10842288932926345ac8a287190e4a24c28b5c08d011245a61318304a28b239c38b9144a2930e7c1f05145a44623aa498d22312e1243e2288930921b1ca4482c6590f8523f6486890f244a23f4390871712092436389871b120b24349118904a27f11443e2513788ae1f12403c8070006004467e4cf399e61c2a882c1050fb543c6821806ea1b71e5c1f250cda08a01c2865c17b007a479a859c399085942ae24884e4a11f0454061508d85f241c276ac5af068a1c143ad47db9daa1f6a730c2431cc142262f786590c25413e32c837a9b871304680492f9b8624bc76b504b88620c24802504989822e9a18bc03b062d18fe09b863ea06708f41998290a013043c8f94fed8fae1df27d4c6b71d1d202608d88089f270934804431781f60c5c0374f919ab61e6438382f4929b080c213834307ae04bc233902f0bde25343094f8f825e426a7c6c7170d1e15243844d21807a) (ReplayFast.packedGroup 6 0x16f42b441838436060a949c09d24314a2e968846c95cb2b941774b2f8e3e2cba7b3c3a7085537961a792e680b7016c8008e8525152c7626084bf16fd2b96344929294bb13043004a5b80ae135a518c2c70861287e1c3842a931700c4177405b80b61ed43db871d0f8e3a143e185571c5e12ac32384250f31016e3e7898b0f9e4b7495e805b15ca296c5148a1f14ba4b8c5184a5b9ece1ca43e792dd0a5225b481f8de514b52b9602d8ae50a524bd458e84db028e4bac4668aa2963b051c3e792bd11622c7297acf670e521f3c95e84db25e94bde1c4911aa5eb40fc0a38b4311622c82572c96d15ca2bb43718f7d15e52b963e7896d0a521f0c394903f15c94076219901ca5e70dfc24346438c861e62978c0f1045d4bbe04c8306a5db02c40ef52eb84c628d2974c6e315e54b9e1068474a1d30e0487452cf89e2184a86ec29f21b946a613191a895cb2b9433d92cea5cb098c6bf52e384c6495a970c4c1242a15b417e8dc2a5bf066432352dd83624b6e3dc878f0c8d4b661cf844b08594b5e04e8304a5ab02742b652d387124b12968c34f06354b3e37992cd8e521f0a965c67711c14b2610c843108560664219921908e202641a7831c8c0f0ec43c486069c6738cc35052c7886611b2962c259075d4b0e2d185af0ef94b062fb81b90c8d4afe04c832080b7016c94f85ef0c254af622e87c6a57316f4338529f894a16ac2ab528184fa0c6a46ac49f11a93c5e0fc81fd085d016e2a1805b012e4a7c3e7929b08be1ee43c78f1706d24a0407b52a38b461782950c55d0b46162a787cf0f147d48261f983e6968f1f343e34a558472259249fc239127d1bde079816a80b7016c37b80bb14aa2d1c5b3902f03bd2d9e018803305ea03d42ae4b4781e203cc5b34ab78332485a52ac6f700b60b1c29492a1156e482452a8ab720020b1c29492a3168e297c95c8de90df219cc3bf87870cee2c845de86c30f960a3421983cca57348545e052b187120eca935c4cb1dd52ade4548ab6a3f7174c07b4a5585c202ec5318a54a14f10a43cc4a638052298a55bc0bb0a524a8c55b8bb69fdb05148534b498d9e2ef252aca551dd6168c2ae84ad11a92d1e05d85af0aba12ac25681df0852109c3cc87b30f8d2c5e11080f695bf12c470f4ab7a4262ad60cc81de94c703bc2ae4a5f88ba1f2a52ac0970992133c01b8a37835a077a512c7d10f851bde02d8b17144a2adc51b8a55156a093480082c70a524ac452f8b4715be298c37b86f90e561dfc3d58a6494c729a47be8a62968f2d1c51586f70df2067439586730efe1b0c9354b479fda2d445a1c1471199297e90a8a5f14561bdc37c872b0ce61b0c5a3819d14b5297e52f92bd1691295655a824d20020b1c29492b114aa2d0c8fd920914b147ee1c581470df219cc3c292b8968748245a24a55a42a2ec437b86f90e5619cc3618bae946f016c58b8a2514aa2ad45a18a36a3131e747fd4a37858e28dc8a2c4330f952d0e95882c716863fb60ce921696873fb45a74adf8d061b0a52ac05b162e28945a18a5515b7051c8524ab79ece2ad62d7834516cd28ae8c486f8944b016c58b8a2525621b6c1269001058e14a455b8ab515b628ac37b86f9228a1cac33986c3144d2b6e1639209257a2aea55ac2c70a522b8437b86f9228a1cac33986c315b928961638529156e48548fd8ab515b606745124ab7956e2b7c51492bd833a484a958c7cd0f8e1f0c1a185af16cf0bd401a855c962f4a8402d92b1162e2d9a95dc2011de704bc0de4b17962e0b1c2949209162e0b1c2948ef314d21bdc39586c914c93bce29482c7162e3bcc0a386f90ce61e143c392b98766181c95bc25909621a82953c11f0bc13bce58b82c70a523bcc29482c72413187c37c877f0f513bce37c867b0d922bba58bcef324124adc953845d162e3fb62f38feca56f48240a392b7254f4a9c3e552b788ba4ada953c6c91da948268008af30c3e48243e585af251715742558612a41311747df8aac9b8311446e04b67a562016c17082dd20020b1c294928b0fa24a9c9048b66a56b10cc80b5209a412485437c8e0f14c1482690a81470df21e1430186210c3e1864508816524112d9e5b38ef39152299a750cef30f552d9e0a38b67256a179c75081470c06187c95bc8b1164d4ad60a38b171d43117475092b38332252a58bcbb71b7e2c5a5b3cb751b5e2d9a953c7b30a524a9c90a86f91c1e2baa953d2b308ba0e7c3e585af1cca1572945d28b228a1f0a945c7c708a2117495984610f8616bc2ae92b5095612b424f80b3254e162c08f92b70bce4a2c5338dbf14614a2e7f6928b16e94ade5b3928b14a94ad62ae802919ed4ace5798dbf15594ac602d92a2a55f066421652ad828e4aae10c81d4a4070dc490152a38f361f343e185af0aba12ac25692a6a5434a8c95052a9806e0e9c952c5f30f314a8e2d785cd06ea1f3c3be52a186ea016c2ae849f095600a4800809725460c3495092a50baa162a953c79908461f1a952c2dd254a03da950c30d0aba00a416e80972542175415d8122a54b07ec30d52a380b615740148321012e0b7405992a181ee4a7e230929aa53b08643364d0d9a1a35a226dc79b09b54a6e3e787c6a51f1e44216405ba51e016a5a3d2150dee2d243958b46a53313c4844528f8176077c91c85430a8e06bc0d580bb251e4a64190528f812e))) (q (ReplayFast.packedGroup 6 0x1e5c0eb86170a32145480085829387232c37393770f9a1e6c3dc871d1456068c5368a83150a270c9b98b2517264e7c50753738f9a2a4c9cf89c4964b098c92b92e51649270e4e19373151e4e5c4e0537386ae4dcc2e19368a6e713cc4fb532d8a6614d482649c3a73a4dcc2e1932d1c42270a9b9ca8d013626fa542c7cd0f361ee40d8938d0f2e4dcc325842f0af210cc72781dc950729b437381a3106a2a0c5b2809b13d52a0e9d18a8315094e8e13193a1875e1e1c34c539f8c564e5610d914ba29619b2937c39924dd29b641a86e726ee1f343cd87b90e3a068c9cd939514da2ba4568937f15c129b69ce8a6f14d63884536539d86ae33fc219930f11d94e6e3e69399880e3f8a541ca7f1c422a0a9b9c3a508464dca9cbc5c326594e5655e8ac31c422b029c9c6770de94e463e688ed271f16d43e3538da71a4d6497e8431085a009c1a1846125da03da9c6c65d0a8619229c5c65f09de18628fdc5cb23f54e26277875aa70f098c1d7538588a20e642018e27269a091c1dc514b8c9e452c3e353838a6215a29c0c6630ad14dfe30e84bf1ed94df60a288b0a6f718844df537783461f349bb537989823db29bbc79b0dc64dd639387b8a6e723b41a282eea69b1144713936f05dd068e9a681a2a6e31ca43279308a6df0d148d1534d87324d329b6c62112dd4da61ab9368a6d7047c11b80f30bbd4da6992846d0e5210cc47653658e524c92818c52920614d7e1cc9355880a0eea9a4c5ad0ab14d0e2f88798a68314a49095327886642ca992c3570ec9448e10d866ca02348e47dec05503bd39de2e0876496230e1c9624afd8e564c32515c7cd073e117497f9319257a28ac476435186aa0d4406c41a38dba20d40d14ae58f6a1232555c45120212aa62f7879894eb16b42ab4967a686406a4b1c16525fd068e36f81a290bb1f6442e84c4923f193c3e3491b8816065a279c21b08e9068e27981a323e6246c56c8ad322462b8a48dc1a309e62b948f9891b1f7e2aaa48dc91b22463efc553491b9f7e2aa2440d3430c69068e57284f30345194e2058f88896b179c30e91208347071448d81a3171a2c645db8983130e2a745d0861d097616f430086090ce219ac2b485e90bd605240f5852d0caa29d444041a3838a179c48f81a326c2233c30e83891f9e2a546e5864f0cca2e6c6e0896d16b63d045cf41a38bce10543018f6d027e052425d84b5161e259c4b18a95173a3f3c7e286530346207c53ac7df04b6495a48fc5e715322eac5c18b150c3a0e246e58ba70d8a2eb42e1866b0c9e37047dd8b629237187c53a891b1f7e187c58284bb0f031e04300491b94ea179c30f84151eda3efc26184bb096a247c48d8b0b14e6180c7e28fcf027e194c0d1881f1f7a096c3ef4a758c3e3efc53a8b0320422c443628b130b863eec335934315f92b9627988a9263a4c640cc8ae50c9e406c5d08b8d0b7a39da572d2bd14be1ed41a28ae4a473076c0ef81110181467698e932526313e4e2f38fc495cb2b941778f15804200d42694a2b91fa18343cc48ff8a6228aa41ac659247113ce36f921b0fa246742798835158a2bd4569925d14e120d627991f30f5d13ce279904f26c64c749af8721233a379c41a935f0e424c9c3504835899220d2344c4c90d4113ce390919d1bce486c3ce81b126c613cc25884c90d123c5441a91f30c0217942f3879911fe4cfa41ac6c909621e7445488350bca179c3cc8985267d3c5690d8721233a379c0d8936309e6132434484b10f3a0e7c7c983f90f321794454860114c7188499746898f261e5434486831e2a4d243df842a89e706c49b181990e4246746f3879d14c64d549a086870be21a843cc8387073e13cc29482590d9222a49b28aef15c62bcc55893678bce372a9b2d21324ae2c62279c5f10b12160425780b109e61782485c721016e242a9b1c721004602dc26792a0906b18049b0861d119e0e246e58b9a888720d422153618c3a2c3a9afc7950d124bf2997c61d13fd3c560d68093265e3a4478a93409bcf024404b80db01d2379a9aec239115d3e4e22e914900d23e4c9add33f0855095e013825705ce03da9a4d34926814d66049802d25f94d5e08f902294c70374531510780b6441a531c0ef14c617842c053558d1209d43505353813215ba9a8c5c10b862b1a9a7c5ad0b5e4c229a6c28107794d2e33d872b0de94d2607682eea68f33e421681fd03b54d16216842f012a4cfa9a1c64f1b8123e60498095085d039606d80e5046e23e29a0d33f006e06b497e533f874a0e9c01b5011885e025480846f7a002156437b861aa67b11442444cf983b633e40ef52a1a542162299dc1150bc14ce619c82eea0231f442289011085e4cde1a287c4a5ff0e7c22e92ff07d14cd63da87c4a66710ac47e8798a33b1e7438d919ca663127c2ab532f8f3a0e943448798a65b18ac4b7532b8b821d82994c22b09154c9e12c9005070e0eba6dccdb909154c960cc82c71455287e50f83aea6470e9c3cc5321833218ea98fc199263b0e7c22e842ca6370b1c98cc39f08ba10aa98bc5c1013a15aa98ad2c70f954c4e1ab93118b821d9a987c7290ec54c361ab8762a6170bfc1da53098f9a1f0a983c16b0c354c161b682c4a60719ec5de530196324b8c54e52ff9f2610aa97ec431085a0d0c17752fb8e3a266a97cc5bd0cd54bd63ca842aa5bb) (q (ReplayFast.packedGroup 6 0x3d7aa01c091012e1622a00c093012e192a9ffd25f22b216029fed3c525494fee0ae83e4a7f31e5c1f14f39a67e00dc0d685f31e714fde08780c0a7eb47c407b4d2382f605bc69153f3903a1fb29b0c6450c9647c410280f6a6934d249b044a981c212a29f8c1f9205d4fbe0d781de9ee7037407785da9edf00dc0d693449e73057c09c4ebd859e485a75bc2cf0601351e75b8ebd1a8d107e1638199083d3cde17c846c9e6b1d043854ded812602542184db79ede36dc79a4d17812e345a6f1c20b085937466e88f731bda0bf479c4dd19ba20be417f8de29ba3374417d8f3690e7125437886a910e526360d7898ca7db0ce419f870aa7d70ce417653e987320eea9f3c201025e05aa68bc49f006d17166958e3f0b8a345a746c379064134ae9f38d2b02f63a329f3c16f02e2352a9f2c34305e94f8e9e58a7085af1bc416b53d9895615529a4c62927b13c0e3cb879526913b5e781846b1dad4f862d884f8a7bf0e5c3cc53dd8be604e29edc1ab0c8d4f6630f8b0ea7af4f241dd53d59eda2e329e9c03d00e14f4609381e71dbd4f3e24e93c8a79b0e2c6af53cb95760b3c57953c987360e7401b53c587424f128a1c05522854f1e30e8a94a78b0e8c01b53c38b4e176a1acc33506b13c160308f04a7634ec467c4def9bde0ef41cd8036a78316f42b753bf8be60e8c3cc53bd8c3a2cfa9ddc1e103be088481753b982ca0f9a9dbc61f0c3a2d6a403c063100d4ed607180f3046d2c5e1138b16a76708149d8c1ff03b5425e1219096a75f16f49d8498d8bee191a46ac6850e320b9438588d5036226343e0842e91ab4ebc46a53b1897618747d753af8e320b9405d827d063d4e9e057831ca74b1c647fd48d585ca1a1438c870f0e1616bc46a8554a32b11348ca46238c46189c4df537f8c2e46e43095355858e4d529bcc1b10c954d6617f8316a6ab14a437c534d9542098c5775349895e4cfa99bc3ff24754cb622e902ca60309cc1dc51078982441a97fcaa504c62bd2979c2a907c94b3623081a90859441e25f8b82964b13045924f7988be1d343e24b49a4e22dca592c4bf16f12a6e39593a894db117c99b842a93eb02640f0499190ea14e237bd3490ded259e3eb836f0919258e114843c92870fcc376c7d725e51b4632792cc8d1b193c336427384e609fc01b443d881648ea21dc71d0b15068e2f8868c830722a40c186d1034610ec55581990362259c5d9443b83461b443768aeb106a2ecc04d8a1112c62a7c5df88351766179c4a18b6f132a2644590838924ae372c1d8826104b62ef409f902d17820d5c67f8475087610f4106821d03b60664996921292872dbc219845d164233fc1c48bc11b962d22376c399269a1e7c0d186d1153e2efc5b788351766179c4fa90b31c4e06641638f932426406c4a18ba50dda467c5368bc093eb0e64219846f04364d5450849438c6e4e5c37a4183915227d441a86d1030629c45518a9d0cee179c04d89c712c629e47bc87a51542388436a8a948307441c36889f50306250c97f9359164a4c049728af515b21f3c8cf87c70f22193c54d842ca6b32bcc04d92e3142e258c593530186ae11d410693b11f75250e88381830bce2aac6e0819912854bfe0c186d113ea2b14131809b13e2258c92b8b0083071b4441a89f515c64d645b5930112c64bfc505814d028a18840c15359906a2edc4c4898515561f446e091a30352197c394937927522ee2883c6d1106a27d422e910714e22a8c54e8a790cee179c7bc87a515421b549bf8a94a20f1174368883513ea4c049d9845d106a10cc228846108be4e949d38b25275e467c38e879126b24b947108e1f12262b4c25891fb220e408c32f896aa74f2bd49718b28a6034c0457153a5a74a4e9c9d9caf325c62c9a9d3d3a706ae11c410687672763076c3338a9a9387270c0ee53af95b24b8c58a53a7a5ca2b129d2ccff16d527d61cc934d13e94dbe43687f693eb22a44fa4a9b8332406a4fac8350da24e948598e271536066454e89f50f964d96327901a93eb27d45514a9ba74a389c16390b303321b4441a8a9b26ca2edc5e385e70f9e4dba9b2c83527261ca43e587c50c9e1f3c80d8bb8953742cc0cc883515362dd45db85e70c6e3d04327866726ca1f2a54dd3a71c4e0b1c1cc8a9b1f694eb612c8d00a757197c3e153a58da210cc1cc93a5153635fa9d3d3a7275335fc3b182f927254e9e710872b16e61b545ad53a596ea11bc10d9355142d4d36228934ca72f193c9c6c7290f952116192884493eb1ca44fa5385858e1ca437a534d9c4e4d341238ffea6f31d341b79377a65203da9b9c4c1097e2e029b7c9430f8d4b8605b81e0a18f025c8634db98332076a592c53125c12a6e12c83bc950b17043384a838c424de2536c357264a199c23a4a2b8c4228260a2924293eb0b1c9c949c3813248d226dc71d09b51b463cd81a30f9a28ac9bb87b90e3a270c55584511b8206640d881ad035223b432793850e52498c0b586d114da2a144fa8bb10136283a4fac9f51412406c54d4a0984c62a0c504861d097e3a2a542ca85164a170c337820d1b712c964fb809b17092a164c089f593ea406c54649f584c627d4541c6370f120eba4fac9f526fa2c12536c79b0f721c74536901b15c129b6394898120362b22368c451272223b40d887cd0f361ee438e86d10eb64dbc19f842b0916) (ReplayFast.packedGroup 6 0x4c160b193bd1e6b53dc91b48738abe0db4191875d0f661edc3cf877d10e615ec0c38185063a52ac9824c5181ee1e443d987b7093e151c53692370efa1f142ba834708b24eec89b8c5718c2314462794b318a925160b194f701ee0db43c7861302c653dc07b83230eba1ecc3db92370cb21df43e285db06860d1c2af8f350aba21cc0c3818519662f5c6508cbd18fe0414283918e90e7315c6308c51189e21cc62c443d8f36058c3c887b3041a10f49db8a6d0cb2070c0ed879b043225129dec78f005e03a4475861702ca53d20a6c6e5281201f407180e101ba036c3cd93b721f24d240a6820d162e11bc3cd87910f6610cc21a87c70cb2542c216861f2779542e07180df0f1e4aec0de8617006623aaa84c79f0f3647cc3ce93c704c6240a0a6c61d00fa063c3cd90f9269250249db879f23e60e043d987b71b7e1b3c0a38b9b149e1e940f0814d022a02bc59f877d0e86060aa04c22d087943e61fc94089e6b53dc3c687b70f1e1c2c79a874709f243e407b55078f3a4502a82c78f03fe07ec30a550393b2098c5085501828a28b244ec79f1b8a2272a7fc621137553f60b580310541246e114891a829b10d41c4814d079d53ee1fc940aa9f31e3c0b1861503fe063aa7ac79129e953de3c7806700d6185aa7acded081d53ce0a28a18a9e3284c0a28aee88870ccc1e38443052953be38c94ed8d161c2aa75c1ff1b8150462289391168e23b43e89410a9d310a44989332a823504499e54e78d1653963a7870aa5a310d47dc846d058e4b42a71c2010cbe196407b8ef329c30dcca6fc0af0641537621a846ca8630d3ca1854db859e3ed2a6cc7d108ae487aa6bc451090d36ce3948db2a9ab098c70a54d385c210c2a68c74f1f954ff69fe8036a81f16d4a0754cf8e9e4c224d0c54b1341533633087c69bc708146f154cb8bde4f62a64c105021204346a4512988d60ca489454c1806a00b4013802126b5529ea5390b6a7ef013c9fb46438c8610c27b5c71905ca10bc2158795026a3dac3874e998d163cd26ddd4c11d3236ea3b7c76f1da919e617f8017001220cc3fc87e91e3209b433c84b70d2d531e93f872b1df153161f691c88e831d048fb54c3812a0d14a0d54c1839a36ea8c7c59f231d52fe07d8072a71f4e3c3ad54bd868a0bd2a5dc7d1281a1f1aa5cd4b9186e07345f554b98396071c5f654b785821232716cd9b1c5a072471f4dc98b3e3722a5ac59f047a372624884ff219d36ee6e481c71b7552ce27f84911da7090c2cf90ce9d33072c7694d4f932e23d413189169a3b34740c08e989a3b353c0bb8d1ca96300ec04f54af9ab60bb28efc203084e477aa56c62f037952ae34f9488a953356c80554a7a1760d72a52c7c10d85528e24a859709c54cc601d80709c23168c9984d23840a06ea687ce111a46343a41fc23f05f220fa0b7c16f1b1d5286046832505f240da781cf030855527e67c81fb03b5527690884e329370044a4cc0172079525e24f8a74a8b71c54a2d54958f6a0c6aa49c71f0635524620586eca91f152c325548d82ca065244cc105113201ca87dc05721f60a2aa45c58f0b91522602b828aa90f1e4c323864b095a29d2a42c7c30cb2520e2d68554a9031e5c30a547f8c42271a961c2c722ed1d1696187450e1142562ea909488ab089422a8484a8fb154c322547b87d61ec2a3cc3eb239150c633b94310d3151de1bc87d7091551d602b8d16a4cb15d493251ef8cb247ba7d9c5990b2616847d95105864e4412a39c2e905ba060a836c1f90126047c83650e7821a439aa38c60b1ab5430e02e90c2a8df1aec6a6546d807a04a40e38103034a4fcc038546b83ea3d2274dc59d1d3543b608d8065041643b2a34c095068203daa33c597092a1382a32c12903ca06928dec50d0aca46f212ac2f105da09543845463825e3daaa30c5a30aea423c05f802300a63e2c2ab545f83ea056aa2ec1150b4615d405f80230aa938460bd81751c21516e342870aa8b317043374f2180d2019400d802706fe3c8416254578e861c2a74cc1751d31515638f8ffa923f10cc48f5453820a01caa28c43708d9513e3f88070a89b1a2c917544b83621e5c2165449821a11d2a23c59f047a433aa22c5290e11510e3828556a883098c938543f9dee060aa1ec22908160652a1dc1470c1150e60358067286f17bc32c861aa3b701a4033879507c935966aa86a91ac9354601f8d5123b550d66998072a8671f3c3e25431a7260964163831aa85f48bc17292f4a45f1c649174f4380863d0a8e3c32b238d46be0f791ae9e9b05bc7a6533d8fa24cf279ac7131e693de63e78f78a85b02ec8f54e418e4a390278cc0ff1e31380e38b8e02a35703f48d552338f9a48ca1fec3fd1fc53b0e0308ec28a5f023c297513982e644e2833c05f20cd45be196916e9ddf017c77750cf8d52433c74a542b8a1601040384ead906e1fc40378007052533f60ba8ead0a0a3fcc83e8015000a33f2a14c08b1dc54c2e9858474a84f0ddc1b380f6a46748cc3e1542584f20c82a11c7590f8950863948760a83f0e741dd541d8ac23cc2a0dc11f213950663e2834514da10bc09a81bca82f0d5c23852378e9648daa0ac5e72827050c3015411890e503e19f8d14a81b116c22c80f6a817020ca04c1650325501e7358d6902e23b0294ac0af2529501647486c2a2573e0c79e8df92256))))) (q (q (q (ReplayFast.packedGroup 6 0xafc6228c7d1d2e32b2622cf19226a301a617c6a300ba30bc6398c010d761adc15f8127011203ec6448ceb195201bc11e8e970cf234ca616c257029a000402c816d0bfe30b25e6c79d00ea01bc287850701f633646658bcd17f9310e82b88610f3a1e6c37486a3014a519c27384e501ae16742cf80170526310c67586b91911310e3ce84d10ae23f846714c2d8f3a1e6c65886e909a21a8c6218cb30a0e029403a8cb70fd615c46164c438d46541c35b86bb00aa015c65e8c7f17ee31a474b80fb21e1095e6228c4117a20534000879d0f361ba435184d10abe2f5c15782bf17a62f54193823d052620cc41d87f910d63c645e4805504ae45445ee4c4185722f5a12bc79d04ae13fc2818bdb17c22f362bd84d084af1e7485584e517b6123c26b40598f3a1e6c01c8007007a010c025804917b62f245e886e909a2454492c82a9056a1a8c2bd8bdd17be2f4c5ea8be10b2e0c9c281907b09cd00060418001032e0ae402c803d00922f4202cc08302da00040c7819707f253d402c82af057e095c5e68beb0a4e1e7402a84fb192e136461b866919b22f848a68bfba1c201d25e6c4fb022a146428f85ff17b631546418ca31996040c193918f2196335488e8cbe84af020c000819700b20afc15c82af0daa0fe40c7814d02da2fec669851f04ae17fc62a4257822a0714a7a806709f61e343c8878f038e2f342e58575095e310410091ed025e095c01b8039188601d4622c5ff17b5310e3f588610bfe332ca338ccc988317fc6204bcd822a53d43db908f017e0bdc18d803919d2310461d8c39047a310c03a8bcc98871fac3f9886110a2310ca338c451daa37246254ce9822a019c10091ed1de6518416e93f499a7020c000819707f2016415c82bf17f607140c794f509f605b43ce87b70a4e01549de8c37038e325c9058ddb09b2038417b831b19a600f403a87eb0fe62184428914d18873294621907124f23302669c0670f6e538c5e64c97986e15dc61e866917c130f601e80750fd6218461e94670cd2336261ec66919bd30de02a879d18ae2f3c01e80750fd62184a33914d106231625fdc18f0a322fae3088beb18be316a5f5c6650cd233a2418c57709b1126e2bd920a80b305b427d80830002065c24d803d00ea1fb43fc87eb10c201640f0818f0f1e0ae415f88312972080477986590c8920c601e85ff17d62fec07d883097f713ec5fd8bff0a2a519c5fe48318142440c4184beb89f631c463694670a2a30da418c4fb1946329c28f851528ce158c66c449b83c21e743cd87b70f3e2f3c5e486d505720afc0e68bd106422f5441882ff1efa288202cc0830002065c1fc818f09f605b401e80750fda1fe461e80592972126c5f582b9057e184461bcbfd18de440c6524beb807a13ec03a87ed101e04a40a585ff03c2325c5f58515186e2ff202cc1e129ea019c3c7820128c647b4097861309de13b43c687910a2a0abc15c82bf00b214640918257006d325e669866518a930f600081e10106063c3c784dd187a518c3094c3d800252e40b684fb007a01d43f6880f0106065c3fc849b0252052c0f085ff17d630dc5fd8bed0a3e19a46004c379db60c5a5f5c79d0f36187c530449b986e2fac15c82bf235630e417f8c3c8003126ca59808329f213ec2ff8c970002000c0048007007a010c0248bdd17b62f245e8851f02220aa415a8be1046a2f4c5ea859103ae0c9c867810d09c22f345f390810f8242140f78bd8992f1e3c24d8617030e020c64b8bd69d030404a3385631d95325e2ff849b2966020c27d814d02da01d43f587ed10c21fe464b85271996047c2d391370bbe519c0e2855f199a49945fd80fb0141325ea59865f09361e3c30b81871966020c24d816d09f601d43f588610a3e1b543f687f90f1e185c0c394fb29ea52cca7c94f70f3a1edc64b80e101f2044408e82271d02453426c855f0b0e518ca848c01188e072c05055098bfe029430f8e01286b1e743cd879f15d6051c530514da8ce123c24f84e10b22337a740c02100ae0a841624c978fd6218427d9467046a03dc64b8cb50f3a127c74084d90c823ef264bc4fb0f221ecc616857703be190453681c2985b2184a338cb4893752cca7d808302da18440c985ff0bf6542427d803d00ea1fac82b8811107a017426e85150a320abc15c82bf185a333c6418c6d1946049c7a4914d2a0a041c11e8327019a310465f9435052649e43e0867d192e335493f86f10935542628a8bdaaa0b07cc7a454b38f1e184c30a8187197614643318cb6a957041ca1554098a32184a9dec78f0c2510f63cd879f15a60db60a38a4e86ab0d546658cb10a0e0b0c5ed435589fe143465982c317b905360a6879d0f221ecc3cd87b70f3e1e3c37294f70d9e4ef421e86150c2e4f8492f85b1006a00cc24e8c512a0a03dc191836d14da48dc32c87c508b240bc3be834308c64edc11a85db1bbe4d240ef8941260a0b0c6df9509278e31946388c6d1872319c6148bd106aa023402581ed0a1a430c2cd8c78a60b31a479ac61f2a1131460c782c3032110f621e89458cbe3a1221ec163277a53dc0a69237087a1844439c7b30f8510f60a693bd02c653dc07b836d0f661edc3c78613087a2514628877d0bb621cc67b87c498a3058c79a4873806a1e3c30993bd02c653dc07b836d02be1e343d98c51095e4c1443983470f89) (q (ReplayFast.packedGroup 6 0x54c6148904300ed4a262509288a21f08f4193859100c604342da85af1b3a365c047910f1b0a07aca97d08521025494a33510f811e1644031952528ce21a48409041210a0a440fa81f1078236048878d82aa5b54946c6810d007e01cc3f588612a0e367c2d794671b2d54ae17c8d8aa1db16748768d9caa5352cc354886920823a5aa93c10700e554962818d9aaa470be41af552187b2363aa8fc3d51b1d3bf60468efcaa3b362c93c8d82aa27545ca89551b8d52167c840909309c6546600b8e94aa2f043419a8505231d38462b88e10a1db165c2c88d971b32025c87655158c82400281ac32700c240f440590350476090c44182f71b161ce493b900b0dd6108c97e551399e2544615b8d8eaa1f3604a86c6111b3943566c08cfb21a9542e4a68d8eaa130a946c755079b1a0cac0868505231e53e66c49347855e363a404c20722be05ac00f8d9b0a06141c6cc880919e1457e6c7818983123b4e6788ea98a0e366a4a6c1e3129a361488b8187026204bc6c181ef1b2211e48af80e108ce4d1c119494d83c607940f581e91b0636746c893e702da06243088cf11b363654283894d21021fbc754494d8c2225346c593e710823b4c6c48347054a0aac2058d871b1a119c11f82f9082a0b52769c611129a362c6ca93e7031233c46cd850702da3b4c8fac7c11b3d3b4e7698d3b001247d2a7ace951b2953ce1618d8ea9c71844a5ccd9d296f198c6cd54b38d5212442cf84e8a91723ac2f0547f8a2a3ea2a30c0af03c13a163e780f7246e3a142d3877c9afb35f46b985051f5d35f627e85011af9298e30f8a629b771c7c1ba8c3682fb36ec0be540b8c160942704c17902fe06047044815820620529facbd508d62f629deca43028e2b129bbc61f15114cbe30f947ea60b1f3ca665253a4a639cc2b28d98a4a7159c2b08d9690f7041c43d9252a52f31d40008c0ca09341245de5265824e419a6ecc0fb1bb120c602a879d093e20c2929c56129153b2e765831e900320042e4520380aa541a8cccedf1dde005427051978862080c2154a27a7b215546678798936f26dc0a28a26a29b1e64211870ea1f304d40dd50f1828e181a464c67b1191437e10c901ea19f025c04a91809c5b0a7c9dc492f925e38b283fc723240541ee22888f89f67024404a91969d9700740168eca810f11e40434ef3812202544214ecb86ea0a2a743c2fd05f6391a480cce91201372604b80951d0d24860488095124134ce10c847489971c846f384cb2805348e1678db69a430254049919899d712542cb84e8810f025404983f3085e021a674c0950126494a671d07921be39f2669d25f22b2161a667c03500660ea264bc31f06424a5c4324c4b806617d4622c64b1a461912621c03703724d1261fc095012e460a61ec2e51f160c7c08980be986f09e418d413b871e04ec1d84c2f8b822812449d0ad112530b63cd879f29e62bd2614c7910f6e02540488ded063a039a602c6c30dd122d645a80e6887b130456c436b820e04146544359a1760d820c7c12702ad0166a139376800300042ff8059028a187c3ce879b14224cbc36a8e011425053603a90e128cd02962ba81150b46177203ec10d06b901663cd879f23d1000603e8001081601640418193281653d203ec0590002102c04194f7032e08b43d9807d01ea0daca06848680fb0164041807d0002102c0c98197045a53dc0fd80f70f1e197c309407d80b21464000840b0106064c65b86630c2232ea02cc001081605343ce87b30f361edc02c806b014a01f437482bb058213dc2468487044a33dc18d9304814b102c48d8193032e07ec11690f90c22057ca7a879b00d61e743c687b30f6e1ba435d86b70d4613dc27a85e101ee0dac2438cf7232a1c2c0dd8d39197631fc65e8ca1192630fc65a8fb303e20d6202cc001081605343ce879b0f1e32cc37486a3031e01640cb8bd7014a32dc7f08612831f102c3d994b70f1e061430b4001831e000403c843d2a0e1e7426b849f0586123c0a6879b0dd20aec15882c10d4631a463f8ca1196632d411e83270b2e0a4c83f84e8887b063c2ff82c31961095e286850f199d063e0008257185a063c0a6816d0f3a1e6c21e8c050a1a1ba435d86b705720afc3518c8319aa31b46518e9720863482602c16d04ae0534000805900ea1fac82b843d185a063c3ce879b0dd21aec35b82b9057e1a8c60285ff190530166028293047a17fc6364c05866a0c9c656443d8002095c616818f029a01640b6879d0f360d5403a87eb10c2415c37482af05720afc351843d190a31bc6528beb847a2f361938292887b42ac27384e51906035c00b8292831f053402c878f17d6063c0c38fe10c29063e3ce84d10af6157c258816d087a141c0c78bcd18ae2ff43f687f91e39063e3ce84d10af607840c785710abe05b43c785a50c2253e432285e11de603e4a5c806f0fda1fe40508bed0cca301221ec79d09a215ec21e4beb82da2fac614850f185e10f492c8c3d186d30be3c781870c2d10f60f0861f087930a60b6814d00b212c45f58bcd0fda1fe43f5879d09a2157c66c850705720afc6218c731952325c78c8c0097d71e74268855f029a01643db950700aa015c2c3925f18522fac0c74c2982da061c617850f00ea1fac3f687f51022415c3fc887d188a30a47a486b7057e035463c90e718cd311635d86a30d6e) (ReplayFast.packedGroup 6 0x4564a4cc6470ab9456603086eb0e0a425e84b8d8a909f2fa44278d9d0b32365c42ac8550f31213e5f486111b2a16446cc884f0b2e365a427d51f0baa396241bc82b209604bc6c181ef06123624030808b026604c40648033004a00ac0fd87f101b2163407b94991b3a20dc2c886111b2920de0198131026620ac3f8812f1b0607bc04580c906123624030904b01b200ac01281fb0b1a03dca4c8d9d109e20dc219803117d236640a890ef1b0a363423583610eba45646ca85971b2e547c3518ef91b161c1467a551f8eb6541e3808798a2b32fa48ac549997d2164c2ce8d9522b31af4aa08e8ea097009401581fb01f233f407b85a91b3120ae0978d8306123624012802b03f6367c41580f919fa03dc6cc85a50b4e168c6ca8d9d1b2e18c482550c18dd633d46c5504b9a7e559c860482b9b3e04bc6c181ef06123624030808b0192412c6d280d9210a20ac84091591b2a1aa49f9d49909d145660978d830066009401581fb0c2236746cd90c10cc618bc3188d991b2e45648fd8fdaa0971a8c6cf812f1b0607bc21983091b1204cc09880c900622fa43cc868b19ea362c77e8da5826204bc2d0859f1b3a400c6ca4cf5885a0bd2184d52106111afe15695068d6b14fc20a953a861304cc098803105422fa435a879881930c8c1848d9f0062032435f86b905411afe06482ab1b1a0ca4a8f4381806233d438093be86130c240644377884e360a184c32b2aad03461c0875a819f1afc3cc40c981920c8c0928033003e0094015803103f6362419a8333064e0cb46cf8d911b1a362c0678d1b2a6a361467880d1082a4cfc2138d8306120bbc82583691b0e1f043ad8d9d06ee04cc2fb8d810aba05d46cb90b727e639f21bbcbe91b490c266c4832d1b160344019802b004a007c19a8d9f00622fa438192a881a336241938d8d03f600ac19180cf0666364401280f7065a362c19a8d9f00622fa417a900b0e060ddc9df8466819f362419a8d9f0b5e365c2d98d95092a16d46ce832d1b160c9c6c683331b2203440678323024a00c43a982ef05ea0c2420a84271b0e360c11e8e7d103e1f7c01f9568aabb1c0c3cc518d9056195242ac5af0e0234e2069c0d303ee25341eb8d90888f16542cf859b1b3236546cb8097216901b66c281e7078203e406d8d8d03f601b40ba81231b1e0f546c8955d08d6111c42a87ef054a5582879c595066e421284ec33f21394116081818100e101d641d905710d61fac271800900e90b5e19882d69ddf3bbc270428fa08239820fdd569051e07ec6cc850f1b350a3e6cd81fb1b320a3c2c98d9d03fe19a46c2428f83f636641478d91041652e2147c1fb1b3233f414790451b0a43cc6c0820921a543ce9a38d8903f6366467e918d03c60ccc879518d83f6366467e93471b12022c0678d830402080c6c0800d1b21434e3338d9ca08b07ec6cc8cfd051e4d1c6c481e329e607e40fe8cf11b0636440458333100533f60839568851f55a467e93471b120ccc1478d912ae241148694cfd8d4633f46ca80f3231a55b66a68d92a31b0104ab64f0589fa463267ec1fb1b3233f46c08209297133f60fd8d991e0a36142c8810b19fa55a2782c1fb1b3216449a38d8929e607e40fe8cf11b06364408390bc83f755a40fd8d9103fa081c1018d851b02222c78290cd9fe641f2782c1fb1b22082c6ce9571040e3604101888b03fa361408190cd1e0a3654aba8d8301164d1c6c4806103c61fc485b8d872ae60362abac5a10b32367c82c8d96aae74d1c6c483272ae53c160fd8d910406360c04581fd1b0a040c1058d9d040e36044459571268e36240f1859d1e8e3c147f98d8d0fe242dcabc50cd89f6147c6c98041219a3d1a82cc4a51f5107ee82c8d8103f636141048d9d0cca366aab2c761208d4166ab293471b120f1c199957720b236140818f1b239655d2abcc2b51b0d55de40c9041268e36241e381e31d8e40cc08295759b0e55ce15a8d8ca08b411403b557183fa081c6c281751b0155b6ab293471b1201840f190610116360c10082032ad955be6ad82f4aadb43546c851a585ea157420a91a4aad70414ab4505983f607e46c090591b05434e0fe8207040636148698d80aa3f547c6c850aba156364aab4d4f319e1559e4158866aacb366c67d818103f63612ab1c2af1b11434e8698d82aac342dc6c342ab8556363aaafc1072185557619483371b1a367c09085a921b1556e08e90fcaab3163c2498538aaaf0ab46c655559b1a554e15f8d8e9d6b105c0d3473d9b3e1d7c2ca810d0d460c8ca718d8100be07cc0068d890682362c6ac88830e7900360f9805f078e003484287e12126004c14b400d801a003c75a4ffd8ebe04341918347068636246c595131b0e3be47fe9522aaa30c8c19d833d1b12364412183c7052e205c73c4e999b3e03d407085950b3e16842cd8d991b2a36746cb84f12aa23a642f055518cb24002aa7c1211b3216442c9950d1b29410e8218072aa9b2fa42c885931b2a502c6ce554b82da05d4aa4c16b1b01551e6c286691b35551619282f9294e451c16a554397d204d43cc8031068e1afca8f82a0aa8313ec07c8d9902a2046c6c28cf11b3654fe0c08076a36346c46c7553d9b1e0a946c3553b8dd60bd2a88d5111b0d54e643388691fe641040aa953780260a4aa9ac065023203daa99c1e90652222214ad0430529))) (q (ReplayFast.packedGroup 6 0xa421e4d4f319e2055e0998d81024a33ec0ab41538266360402f80c9024a00cc0a9833b067a0ce46c48d911b1607cc04690ff210a33f46cc851909f21a8c72e8381902e39820a9c1331b0203240928033004a00ac0fd8be901ee54d407c811d19e236140ba81e702a6419c7f9808b00061fc46c18071026a04dc29f430985563622068c58f1b3e365c360838101a10a7615083c11cf1057640f909304860f1c1484133819204940198be9025e04c40998d8301160574184829d1b3e0cfc1a58345069236346c88d8b1b1255ac20b8061079236543088d9d10aa365c73e859920a10f260ae829d1b3e0cfc6c6812f1b060d2c6c883451b16105cab583090192363c1618cf1079205b40c4818700ee36143f5846b10a611121e4c15d053a367c1a28d8b01c20cfc6c6834b1b22363c0978d83082e55ac0fd82b91b0e20fc234846b046e361214ec15d053a363419c833b1b1636241e488330d6a1a8c77c46b5879220cc0ae829d1b1a0cec6c483391b16090ca7a815d053a363419d8d8900c20c240978d83011603241e48da5100a33f46cc80f50066146427c43c9825e360c0ae829d1b1a0cf46c883391b16105c19d8d8904860c2407a80c9024a00cc845881d05b6069c37586f10c5e15746cb429d8e7e36541e48d8929e633c402e812f1b0605741a38d910682362c20b956b061203d4070808b0192049401981fb053a369427c90852162057c27d87ef038a366c03b86b5030211a41178d848e7f0f246c494f319e201740978d8302ba0d1c6c883411b16105cab580e1024a07ec2cf90b1038a1ad4234846b1b0a46dc6c746b5aad620fca9e43c9aad60c240ae80f5025e360c0458033079236742d086b519e2200c6ca873f0d46202628e84f88e7f55ac39f4803aad61aa439fcea32a211ad61848061025e360c04580c9210a420440590410d6a365435486338c663a5235ac309025e360c04580c902ba03d4099813100662fa41eb853f89f63fc21ebc80321861a8c020956c87933694ab59569061201840978d830116032484286111b2a3aa4a8d430982ba03840978d830192009401580c703e207bc6ce8d911fd253cc1a38d9f19e236243088d951d52463a0aec12f1b0620246ca815d03e254320aec02b004a07ec0ae80f70a7e36140a883d71b3e556c6c6875f0b2a03e41e48d91061236240978d8301161ad481a453f87ae367c6d2812f1b06079435a853f1b2e0f5c6cf802b004a07ec0ae80f701f20c246c4806101160324092803300620364405905d11063bf439f8d8b0dd6469235ac8091b2a0574097813100661a8c27c90030a321ad2415c6631b3120261eb8d9f005600940fd815d01ee03e41848d89025e360c04580c90d52167c4048d8503ca48449f94633802e13a229fc3d71b3e00ac01281fb02ba03dc07c83c91b220c246c4812f1b0603242cd853f1b2a1aa44048d8503ca18ca404c0f929e60544380d525231e33c229fc3d71b3e166c015802503f6057407b80f906123624030812f1b06022c09880c9200636740f8853e8c67022c834949d078220221ebc02b004a07ec0ae80f701f20f246c883091b1201840978d83011604cc09880c900662fa43e087991b3a07c41eb8d970b3214fe318918d01b10f5e380949882bb0c246c483d702ba362c2c68061025e360c04580c90c6636542d885ab0b6636746cb8d9f03e218c4378880d10ea14fa319c6331b320c246c483d702ba362c2c68061025e360c04580c91056367c2da85af1b3a365c0f8952e9057090c2c6812f1b06032474a86a910763bf443581f11056367424a85ad1b2d18ce1eb815d1b16163407183c91b220c246c4812f1b06032401585a5223a169c6ca8d9f1b3a1aa40f88efc87af53cc67881052aa905762c683c91b2203240ae8d8f07ae25320aec58d06123624030812f1b06022c06480d910164214406905d2082420443a86331b3e05742d585a31b2a3664354951910571634a9284e282bb04bc6c1808b019216341848d8900c2036482e880d10ea18cc6cf90852102038c1e48d91024a007c0188d9710560bd420a8e7d1b3a16c42d38d951b321aa424a90c909c633c427d880902ba0212415cd971b3e163404580c900c2203443a90852102202c44186eb0a7e18c46ce85b10b4e36546cc86a9092a1ce427185bf0a7114fe2c6853f092a36542d885a50d6b3674a5b8d988c67163409280310b6616d42d78d951b3a365c3188e7d092a1ad21e4c3091b1201840978d83011604c40648125006210cc0f7882b209620dc82e83c90b1a16cc2da85af101a36546ce8d9710ea18c473e8495082e430429f43c9906e4174415904b025e360c21983091b1204cc098803117d20f2435186bd1b2a54ec0f780c9024a00cc12184171dfa3be40d38597106618bc6cb908b0aba1bac16d43c9805600940fd80f7106e4174415904b025e360c0f78433061236240998131024a00cc018884f2a3e0f246cb915919ea3fac6c5862f1d690f26019882b209604bc6c181ef061236240988133005600940fd80f7109e20dc42b905d086604940188be9212e33d46c58417235e1e640d383c9078618ca84bc06117d21bac3cc8703212d547e415904b025e360c1848d89006604c4099802b004a07ec07b884f106e4174219812500622fa46ce951f1b2e39f420b953b9b16557467a551f9b06) (q (ReplayFast.packedGroup 6 0x4cc6c083471b2207cc1a08d8b011a032429f40cf82de36740a98d83026e04d40998d81019204940188be9057a0e046cf80cf0d660a841e087e103e6550c6c8438187020ac467880d10d7e36521c0c16f1b3a0af40998d81004a00ac0fd8d9923fa169c6c280f703ce046c678817502de36740a98d8301a236540998d810192049476f8807011e14046cb8d930c823f5215ec025005607ec07c8cfd01ee169c6cc4297944a49e20b7d4f9052e36143198d8d01a236540b78d9f0d5204cc6c080c91b1e0e0408182bc870307d40d342978c6636340688d9502de367c3548381026636040fd880d10060a5c1e083c7236236421c0c1331b02049419c833d1b1636441e3838128bd20360b78d9f0c6636340a98d83026636040928415035a203419e8d91078e39ec884945e901b18cc6c6811d01a236540b78d9f0d5204cc6c081f502a6360c064802503f6200c67e82971b320f1c8368d911b1e365c23b9079045e05b4a9c480381a236540b78d9f0d5204cc6c081f50192069a0b7c6331b1a04cc6c081f502a6360c064812503f60cfc82586b31dbe1f840b7816d07820f1c6c28d9108f6047423381ad045d1ace0a98d83006600c4046808f1b161acc6cb416f8c66363419f904b026636040fa80c9024a3b7c0ba816f057b0af46784633aad255ac0998d8103ea03446ca81531b0603240198031034e1aa46cf8633011a023c6c58d97068a1ace2d7870505ea06e42ae46338266360406481f50a7f049467d8ede834f4844a4d84e882a7054c29f8d9f0266360404580d11b2a0324012802b03f60cfc82581a701ee54d408e812119e236146cc81750b223b8a0d3c53f1b3e04cc6c081ed011603446ca805f019216342d785a9101a365c6cc886b0c65054e29f8d9f026636040f6808b01a2365402f80c91b1a55ac0d3880d10d6054c2d785a91b2e3664319c4952a4a13820a9cd8d2ad604cc6c081ed0192022c02f81a7101a22149a38d8902a60f1c6c8853f1b3e1f046ce81331b0214fc6cf81ed00662fa43de86550c5e18c46cb92310ab9069e0998d81268e36240a983c71b2214fc6cf80d11b2a16740aec7c11b39054e6c6815d268e36240688d9502663604012802b03f6069c6c881530b1a164487680f702a233c444b8d8482a73634ab58152834f0574ab593471b1204cc6c090bd01a236540998d81004a00ac0fd858d0b2203dc6cc811b02a233c478d8d8482bb55ac29f8d9f268e36240998d8103da03446ca80c9024a00cc07a834b068a36446c583c7082e05740a981a70b2e18bc6cb87550ab914fe9a38d89026636040f680d11b2a0324354859f0a7e18cc6c6956b0d660f1c4018d908c6714fc0688d95268e362435481331b020ce4aa88d8a8a7f03446ca93471b121aa40998d81024a009401581fb0a7e18cc07c8cfd2ad60a5c07b8d991b1a0f1c2d385a31b22363c6ce8d9708ee45b4671463381a236542cf93471b121aa40998d8103da022c02f80c910162034820886b0c651ace0688d950b3e04cc6c081ed0192022c9a38d890d5241a229fc0d11b2a167c9a38d890d5204cc6c081ed011603241e09069052f03446ca81331b020494012802b03f603e467e80f71b32169c2d18d9d237e365a0abc6b91b3d054e0998d81011607b409280c90fc103460ab815329e633c40ab86a301a20f040998d8100662fa41e382971b22363c06381f503ce07b40a78d9d1b0a360c2d88479026a04dc93c8d8b1df2415c3f5853f00ed0a5e019802b004a007c0998d8101a20f1c6c880c902ae1a8c14b8803078207ec6c786b31b1a11dc233933f216a366467e8efd1b1649e49ee46b3819255ac14b81570d463bf46c581331b0203441e38d911006055c35980d1078200cc00f8025005600c40fd8be90be64aa423394a9274a0bd2401c33d068636346c5956b1df90a5eab4813319f6032c06a81570d4604cc6c080c9024a0a5c0aa451d9b2233dc6c543c982663604012802b03f6464c0908d9121b20f1c6c4415780660f2427c81570a3236620abc033079213e427d81331b02009401585b719fa055c6ce851d19e233ec40180d503ce07cc0f68d851b22360c68d8d8d0a2a364ca1587f510fa20dc2e4855f1cc6494a41bc75f23e920260208cfd10f617246cb855f1cc5200e01983c9026614746788cfb19fa13e427d8d81024a44ba28ec033079220220abccfd00660f2427c81331b0207d42c981570a3a33c20abc033079213e427d81331b020324092815702aa3b7c7f98003289d055e0998156879304cc6c080c9024a16342d885ab0b4a36746cb8d9903ea023c67e8edf02af53cc67d8cf081a304cc6c080c9024a03442c685b10b5616946ce8d971b3207d40478cfd0fc10346ab480d11b1a55ac01983c909f21a8c09980c919f6055c14bcff31d5a054e35d8d8881a303446cc8033079213e4012802b03f6054c09090b5213a219474c40d180660f2427c86a30266032467e8d9b29e633c4401815719f6143c6c688191fe6034482087f11b1201c400382969007366c09981571fe633ec28787f1102d0f2609984fb07923fcc3f894f319e2200c6c480d11b1a33ec40bd56b00ed034601581fb17d2054c19d90d9216a111c0688d98900753cc67883c91fe61fc440c904109f6032439f88031b1a032c0a9480389f6032435ac6b500e51cfea2986b5800e) (ReplayFast.packedGroup 6 0x522a14ec00d03f605b40b583d31b1d03260ae8d95053a366406487db1b3e166c6cb87018a32497a14ec7011b3a55549a38d89064e55aca798cf1053a0cec6c8815d1b2a01ac2ca858f1b3e365c04b8fe88fb707ec0ae8d9500d603246cf859b1b2e41bc2c69555268e3624193956b29e633c414e833b1b2233dc74c40c98e023674aaa93471b120c9cab594f319e20a7419d8d9102ba365403580c91fd11c06aaa93471b120c9cab594f319e20a7419d8d9102ba365403581fb0b2616842cc8d991b3e365c1a5906e853b05746ca86111b3a164c2d0829d1b31053e1e0800d03f605b40a795488dff1aa414e415da9e633c4754815d1b3255549a38d89064e53cc678956b231e0a760678d9e82bb1374aaa93471b120c9ca798cf12ad607eca8b829d0a0a16446cf87db0d4605746c58095068a03dc0338d810dfe1c04047889b24f6365a37fc1f3100636420aed3471b1253cc67895552a2e367c26e829d0dfe36441a587e1100636048e080931b0607c40ae480383ea05723f0d3471b1202342c894f319e21414aaa83272ad61c0602e90d68dff4d1c6c48243011a1644a798cf10a0a5554193956b00ba435c2c894f319e21414aaa93471b120c9c37f82911076415c3f594530012474a37fc1f31b0255549a38d89064e55ac1e0950a81a7034c6c746bf85ee0d7a35cc3252a45034e06981f51b011ad62b885dc8d671414a934633aa96361229fc23d007e549c136882f0fe50f6601f9042868305b40b5433d86564212155c59109fa456a14ecd951b120aac6c3829d1b3e545cab442ab864e018c67e858d2a26367c2d785b51b2e367404784952a4a414c00681fb03ea3604a798cf128ce21a443590410fea01dc35a816d06790a761a7910f2a5a33c20acc2ab1b36143c2d8806900ba07ec5f48d8d0c22502c6c08cfb102e1fac3f7881106820a746c1809302b203da1a0ccfd068e0d041a48d911b16367c0f9808d21e50f568f08d9c82b314fc00681fb1b1a363c0a9816d19f60f640b54153854a361c3f988510fd620f400683d51b2205646c083d9111a054c0f48d8482b31fac41e83d51b220a946c387f310a220440f98153078205620a9c0f901c2054c1508fb72a9a362c0a8908d1b090f5607082a51b0e03e40fd83d505423edc11d95451b1514fea9e83dd807e03e4039424f849e0f7415043c9801a05b467d909b1b1d0e06193956b001a07ec3f7909300ee1cfc0b68cfb067b0f040b5400b9b260104287883710f6365c3fa887d0fd6204428783272ad62fa42d58d4d1b2619a43318d851b3a18443058d8119f60cec6c88837067a34a40aa8d8f0016222c3cc95150dfe45c219ec0d503da20246c1433b9b0207cc86a428f8a0e14346ca8fd91b25091634286a0819f363cab195531b1a363c1228d852ad61db439485b703f6018419382c3057233c46c3823d1b3606048e590b707821fac3f9883d20ae2144149828f2aca1a8c6c887c12a8a36746c580cf1daa365a15ecd271b050a3e394834b2aca3642122cd9b023e55ac3b685a9051e0cec6c587eb107a0af46c4834904890ceea798cf10b5200345f4833b00ee01cc67d8039008200fc88b8d931b0e0f4c28f869f230d0cee28685071b26365435b8d4c857b00340fd90571df240e435183c1222e36041e38d91069611e43ad86eb22dd0a3ea798cf1023e1db42d481fb012a0d14a6190fd00d608e46ca8cfb00ee4384a338d971daa1c143518e11215509160fd80690d7251a4154875b1b16361c375927e82df1274a3f415380ba3edc1228d8b1b0e0234197803f20c104ce38c8320824b125427440d1a05e360a067c1eb1a6d032e090909c80db3614678817500da056c06580d500d23b1c6c4406d819207ec036833f21dd0326006802d003a00bc04b8d970b2e365435b85191d2101b66c28cf11b1a03242c681fb01ee033c6c487c100da36442358cf102ea032c06b95091b0e1ae4a538fb72a55033e78d815a81930d241a58d891e363642006cbe9006603446ca81531b0604d409b800d0b1a167c2ce85971b3e36746cb86412a0e1572006c1531b0604cc6c080c9024a009401581fb02de367400680cf1b3e1acc2da80f7051e36640a89101023636146c68cf102ea3d42147c0d11b2a54940678d9f02de3674a798cf102663604064805f001a0af435990d703e6056e3e08d90819f00340b78d9d004a054c6c1815b1b1a44046cc80d11b2a033c6c482bd019253cc380415b81a236540678d890d5205bc6ce800d057a04cc6c080c9004a00ac0d381e71b0a53cc8fe8cf12a2e3662006c0cf1b1203446ca81331b02032419d815b0702367c354800d1b220cf41a18d8d1b163ff477c8d99107621ac69f94b31b2e3f546c9415b81ea033c6c4816f1b3a03446ca81331b0204940638cfd2ad636646c683c9067e0ce40ad8d9f1b162064354828e8703033c6c481331b020324092834b068a36446c581f3078e438a19dc0cf1b1205bc6ce81531b0604cc6c080c9024a19046cb808f06760e046cf834b1b2207cc86843818676054c6c1816f1b3a19046cb862f019e36240688d950266360406486a9001a354c6c886f10686362a19dc0f502de36740998d81024a031c67e956b1b3236341e4833f0672056c6cf8d8b102621bc0a98d8301a236543178641217e365a067d4f319e2033c19d8d8d2ad6)))) (q (q (ReplayFast.packedGroup 6 0x54dc83e406d80063604a79859b0b3201b2002cd85001e36240018d8129e633c40ba80d30016048c068800d0192365407c806f019e00146c98fd90d464334756400faa7a000c6c094f319e205d40698d8d01a2002c07c80e103f642dc3f587f3107a214406a8d8b211a003c6c840d581a200340648d950d763eda069c00d01aa000c6c0800b01f20384a798cf103f6048408e84471b3236146cf8593019a05d46ce8d890f823b1c6c840d1801a0f040688d8901aa000c6c0800b01f253cc6788cfb107103461e080d50006360400580f929e633c4a848d87019a05446c281751d4e42da066c0c91b2a53cc67885930b2a36746cf86c102b103260018d81001653cc2c8859f0b3a36640a8806d9b3e01b46ce400d801a53e2007c23f2a89003606480031b02002c07c80e129e633c400681fb01a6361c11e81530fd61fc441e9057104e0a441e08d8f001e03446c695451b16033423484791b0a079c40a9063038a022c15e40cda9e633c40fd80d31b0e08f400580f901c203240a987eb20ae0a441e0800f107a03446c695451b160a4c0018d81019a49e476181ed1b05003e0018d8101a6361c11e81530fd6415c1488d8f0192002c07c94f319e201740ba814f1b0a222423c800e82a7034c6c394f319e200fc001800b01f233ec03740d38572363a007c08d0116003c6c58d831ea60a42066c0031b02002c07c94f319e2023404580cd1b16360c7a9883881a303240018d81001603e4a798cf1023a36140f388391b1e0f0423b80d1011a022ca8e40d180063604005811d1b0a079c07c94f319e2017477f40cfa9e633c4020800b01f253cc678800d03f6034403781510c650326a7c80031b0236440f9800b01f253cc6788ec729e633c467d8003801653cc6788003023a361406481811b35032606780d31b12054c064833308ba3642064c0d31b12032482b80cf078240e46c5800b0006054c0ab811d1b0a03e4a798cf100ba472c1488d87001e0acc444914903ca0dda0abc00b2a9e000a0a9c0d31b12032482b80cf078240e46c5800b000604746c281211b3203e4a798cf11a0e361c8e59033066a36446cf87c121a5034ea9080cf80060c2400580030242366416d80c910c2002c001811d1b0a04846cc80f929e633c400685050b2234eca3384e71b3e365c351876f1b160cb440381eb129a0f52064c7eb0016000c08e8d850242366407c94f319e2366c287953e8007000c6ca86111b3a366c41580031b2a18446ce8d9b0016047c3328d84800736340648d89064e000c3f5886120ae033c06986ff0526005c27240d380061fac43080cf1b1a03246c4832729e6002c82b800d1b32048c2c884e1002e0a441e091171b1d033ea798ed2800753cc678800b01f200340fd800302d605b48af8076800753cc6788d8d0192362400580f901ba036c0068be90782000c6ce860d1b36141c1ee807300ee361c020829d04964a246c94003864e53cc678800b0b3a000c0f58d8502a25494359873f0012474c41d4003801603e4a798cf100ba069c37f8d990a0a000a064c00d03f60324a90816a8007435c00186b28193002c0708be902ca03246ca860f04a21aec15040c982da002c07c94f319e203243f590b72a7903260b68d8d001603e4a798cf110c2363c0c482a51b0e42dc0a986a309ce167c0ab400baaaa55ac0ae8d950192090c00585b101a63672005c0cf1b3205746ca806b29e633c4aaa93471b1255ac0fd828f1b2233dc6c5800b0d463be482b87eb1b360f248ba400b851e364412180cf1b3205746ca94f319e255549a38d892ad60d046c081f51b3a366c67d850f00ee35340054341819e36640ae82dba9c63652147c24302ba1f6c6ca4243819e3664064815d1b2a01acaaa93471b120c9ca798cf12ad600340fd828f1b16090c6c980410a16034486187eb011e003c82b8d97052216ac1e08cf71b220f1c6c78d81222e551a121c28f1b1602540678d99019205746ca806b2aaa4d1c6c4832729e633c4ab5805d03f612741219085011e365c2d58cf701ee36441a2873d02ba36540478d970b563532121c28f1b1602540678d9902ba3654035955503f6090c16d84f919ee03dc6c883450e790b6e0ae8d95019e36642d894b8851f033c6cc80c902ba3654aaa93471b120c9ca798cf12ad601740468efd1ab2421435188830fde03446c9849d0486497c7478d971b3e1bc43af873a848753cc6789555268e362427d838081a301042859526819f033c0ae8d950b4a01aca798cf12aaa4d1c6c4956b03f60a3c3f08cf71b1603443518fd91b26010412188710fde424c037814f2071090e380815d1b2a169406886a309f2123c1e98d971b3e07ec035828f0fc233dc6c586f1019214e42af917881a30f4c6cb8d9f02ba36542d281fb00d61c0414787e119ee362c37893471b12090c0649555064e003477c88331076422c437885b05b61ce420a875d0bba157c29d862f033e0342147c3d31b2e023c0ae8d950b4a03240359555268e3624193956b03f60a3c77e83410a390a3eaaa93471b120c9cab583d31b2e023ca798cf1019205746ca85a507ae1a8c1478d9a86830324aaa93471b120c9ca798cf12ad6017400681fb207a41a400383c1078e41841a08d808fc336443edc1f303ee543a380c15d0a3236521e9c15d1b2a1c040ae8d9509e205746ca84a50b4a) (q (ReplayFast.packedGroup 6 0x225e0349468912b1c7c74647418e261d020e1c2010385126e08a849a911b117ca0c488b824e44e2442c5ef26c104b602f812c8d7f1e7c9ef45b3815a4a12273c7090e1e16cc4b844d58222482a155c1111ee10a368dc87ca814b0beca584009847a3a5441d886b0d52167c0528df9001213ec27340a5847a3a5482b87eb008a1acc6b4806105823e0a004c23d1d2a20ec43586a905563e64849884d066a096414680a51f4215dc0048f83058a04343af86bf27ed029611e8e95107621ac35480a52126213441983350b3e018c24a90c9111635a47c18e93021a471c442903d04223c9a052c23d1d2a20ec43586a90112023c00886391bf23e84a2386c90d9e13ec0528fa305563e6402a849f0aee1352442c1851cd63b0402481270fb900263548e9720ae1fac44580090d662212445c6a91d2e20ec4358895110b0b046b446b58b461ad2434c6411fd506260c48d7d0a0e140c27f8d7083130624434850d0a1235d2434cfab0a1e35b20c4c1891f59216e76c8f9a902f127482d453b8c3e179c7b6853b0c6918a631487ae8d9719ac81886348247048c4548af28c570d4c39987628247216c0918ad709f6205c2ec93af0dba1342091c6e7159e21a4315812315861b2c57885c30ce23eec106927314dd1b2e36e8ae70dce2b3c3658aed0cea12fc34b48838c021e1434b487b9f8e060a43ac199209d21a63718af11452048c561862b23ca170c42d462b8c56232c4ea462b8c56216e3738ace8da3170c3b086d10cd521561f984728a231f443e392cf0c2611649c441238a22187c31081228a2314443d78af28e930df4115848c88e71f4423945118dce498c4ea87d50f3621545678511097e216a288c74915e2170c288867102f6182242dd11915cd215e94f861290ab1f443a48af115ae1704335864f0f86213e394932a90731e744684749a5d220e43d490210f462bb455687491f9520e641c8acf0dc2187c579483f88ae121a41cc6290c56048e41c8af280ff01fc05781229073498c4ea4837833a18da417c79d0fa520ae2688e6e902f1b5c3658ae7239e2bb20c4c1891f61205639183712501069e3eb81a68cf3051c0e7413b8e42151c264858880c308f403082ff008a022441986790ff21fa43ee9103027609a232ec65d0ea62892406c65b27b5201e3a791f70e221c6447443a982620ea2253cccf094d1dc61c583b28e63102489945f98faa17e21a3c2c505430d1c15045f988063f8a26ec67511c10a8e22b82a288e712243e340d18c3a201c30f80d088ab11442448dc087ab451423940d187aa4ddc06887670cd211d21ead3c70daa03449878aa107aa29c49e387d11f96241453c8a9d07121e942f386df1ade2a7a1ead32f07aa100447a88f10fa2468c512865f281a0f5e116877087ab034498742458e2a0912068c61f0c3a201c99793c701a24ddc26e8a7907ea0d3c22a816511ea23c41ea83d7271603da26ec61d100e03449bb861f278e4cbc1a786df0daa102c54f8aa10cea1e941e785f914f90f3e3e894d681a31874403861f278e1b5455086df153e034453c932f29f64f1a1e6c65923b90346997861f278e020c1ad835311de23cc310834f0f4a203453e83cd080a29c41c484dd0e62034421983cf08de3b8c33282192036288441a8a9c81a30e241e8821108d603441e7906b1e9a0ec226ec6750d561d8426e88038b6e149c357c4b11c010f46394875f10050f364068a7d0f4a19d499793c7010623cc40a8a71071249c412c82c5051a0f4435686af079a07cc3989198902b23d4478879f1fde0e6412c827f27ae4d0c3478d7f154520363d286750bf30e4470085f90f15201e31088cb100d202632c85ef2481201e37389be9007235c3e547e182a21e4ca4747dba22646023b8c37d09191dbe0bd946c8e7f503498292368e7b1d5c3e144898fa21224243940f0f891ce603593ce8e030d1c8d046ff81c24bc2360cacb0d231304563463f936e050c0a389d28c670444061460fa2ba1f1a2cec51922f114ee2b0866a88ef140423b451d8d66164476644e580a6077a23bd1ff28cd114e02e832720c1111e0fe823501c2119a1f7c29920490f76167934a87af08b481443d587f20a6c22993b887a7101c93643c98e8650ca1e3c70f063e16bc74143818e2e3bb21bbc03505da0bcc1a28f8c8697152c8d643418d22054219ec4270c7d0cee38c82e5063d0cb63a3918a86130e5c1f7924685b70e5c1f79024857b09e4a6242b38e4a0c82151c39728f20fac1518486850b0a14928429d954a170454c4293812e16b468942918f6a121a147cebf1cd205c46b34251a80e0944709817f1a4909460bc81731a21090e30f8a0483f733cc2ae41a786f2121a0c4cd7d0a1635da0bac72b0ec1057639186a082b71f5c6e941598e52371a0abc4b12759054e38c82e50e1d05462a591b4829f03749ab811f28ea161a08ec7170e4a060a085c115017903562c981f71111034e1a58d1881a3042419e40cf839a44a2066c33f0ee20e12064c10b23850036048800c80db298c735400f8aea030a006c0b71edd002e2a280058e2e47da001d4f91b1e000c19382bf1b19000e001800b01f253cc678800d000a05442c98595019a36746cf8d890676056a002c00d29e6034c005812300da365c6c280c91b2a000c6c08cf1001e362400287eb1022415c28c925f0d46) (ReplayFast.packedGroup 6 0x2fc07780dd0bc23dcc3e894f71f8e3c8246dc8db14a9238e05f806900ce115c90448db920e227c01380bf01de03744ab86e50dbe0fcc15c892912be3b744ad85de913f241c05f806700ca227c46d891311c622fc12883f3115a24a2471c0bf0816255c52a489f817e01a4032889f04b20b1447883f311c61eaa44fc907004e16dc05f806b00d2019c032892311e2102c15c82390dca227c6858e471c8639247268e0b020a0c9c0bc918f0ec222ea491c0671a4a233644f88cc920f02fc01385b701de0374483893f0bc2259430e9337041a19c2483c5b70c3e3c1c33548b7841a19ba357c2870641009e01386af116e02fc1ff924d1d5e238e3d187a10daa2492013c6af116e009c36a8906804f1abc45b8977004e02fc4b886d512a9009e05f802707e6238c36f94d51245009e03480650036009c16286df051525de6df86af916e01ac03289770a4e264c36a86af133925de36f88b692bf495c489495780d2019416286df0daa09644c99271133924fe36f86d51326267405f83ff00d201947a982c4916f295447888b691f708a43e8848c91e302fc11c840b07fe4d7447d8fed12ad22de0338065032601ac034806700ca094445782c512ee0622455c71d02b50c3e187925090070e6472e46a5a0ae1faca2946058b22138226fc62f0aa903b615c9250817f08e407780dd017e23c426f895f0c0a178407644df817e1b9c36a899d09be22dc49f86a50c9e187c89146058da61b544b240ed915602fc15f84df01de03b407580dd00d6019c30286170bde3d4486386d510064d72302c23900d601944af85270962137c45b80eb01ba01ac03380650c2e08dc30f85e51a561812478c0bf04721b3c372895e900703ac26f80dd046e02fc11c893f0436188403580651aae352c7968f2f1e4a165c88240bf9efa137c4558e3d1f0a22fc37282bf135602fc7ba88f0817f3df47c28e3d0dca22ac15c82bf1eee264c4d58d09130a037400d80bf100604cc4d24d0989be22fc49f80eb01ba256c11788db00ce01942e281431a113e163738e3c900701ac032872b10061d8271ecf7d115608e452a840707f6247471e84df26fa4d727bbcf7d0dbe1b7452a4f75927e019c03283571a1e3d0279bc4351e6e3ee226fc8ab07f2137a7b8c72b0245137e455823909be3dc42088964930b3ddc4adc0bb0565137e7b8895b09be1b544ce44df9ee2256c26f87a5115610144898389287226142f38d6f0dbe264a7b8cdbf09bd031e063807092b7104445544df89be22a449449559efa2492483cf7d120d22ae4ad895500ce01940c9806b00d2019c45f8f751ee21ea43d187a1115622dc1f391db29493dc67b88fbf11553dfe3cb86169ee301ac034806721b6186a4adcebb01d603748ea4957a872255a4aac6d30dba1b8c3e686e70f3603b406e806900ca08e44af895b0cea3d4c16283850d2e3f1c4aa4f5384b249c24a7c71f1ba524fe49f86e71152253a7a8c06b00d23c9e345874f0d853c6e3da87089c5708ac7154f058e320b94922842f0f221e543dc8eff8f7a48ba77ec799085252ba22ac45111f2115277cd40d08e50f5e20583d69ddf01940338192980b0aa46024eed9722357c5474ee78e121c3c1a294ae95db0d0c5764e619cc21d82771d1850c353b6623293048e7f1cfca0694329da7060c763c45d079133b618c813304992b560498cec8d831b0425d8ad49d871ecc2464ec18c3e4f1a75fc5ab29953ad604e80029d5b28942334011a3320044777463d8c7a16b49ec4ea9898215ba753d34327f93a66031859f210517de2fb85f5006d3a5e5948b77086a2d42748c08d011e3dfa746c7b508ba4c649c287c49d0f054c2d7922e9d071a146c94e7d96b208645264e7b85ca210a73cc5af288525ce04a8972884b080c21290f89cd3041402e832b0b3e4182730c5610de53976228842a87bf0f7c1504e139d0e000a708c7c5281e1f1a6d2c03d020605ec0374d9f811a0c9484240099f4e3cf47d18f9d00123d7a461c7d111850fae70d845707d612226cec2e528b5366e1f687b09b33161c6cbcf850b01365605d87252541364e13e815c9b233f3c29893809b1f429451c4d8d81fe3b7a6c5c5c302e9362631094149b0f188430e89ca9b0b067467d4d83840a06fa6c0c5e7033a406c3018665203d35f60b283f907c535de78c907320c935d62948d718e9e47da6b6c74f0dd135663398d4c9aa71a0c0ae4d4d8962057269fc4b104b2057269dc5290e1934261098e091a1134a60b381389a4b01940c94d19833a19e2689c0570d3e4542138c27104f600da688c19d0282073a683c433213d33f667e81432a0133f64dd814713b133ee21a917299eb12ec2de861d0c1219c40e6856e97d305049119412918b0e2c46241bba1f2403c0dd437b8bde19641bd4af397d22bca199c333065e3d12678d27d14d1338e4d9821b14750dee1bd8c4ba3da18525f4ce2f0c892bce2f78659209e1f1c3cc820321f12bc63a1890495db1e443cb956e8afb197c2be4ae78e9e33ca56bc1350381201e345880690f7453c43d476f83ca1dba567c54718952b0e0ff8236955b165487347458e261d12537c5971dcd28a62b0955893ab164478249d38e4a374a066c121019926de20288f692e30fcca6c494d81f64cc2477c3792925235e01d94be82e705cca3548d1838e519244dc71328ad))) (q (ReplayFast.packedGroup 6 0x255ea1887629293255c4a487aa925b36fc49649579d4217fc3d7492da6921eba3a0cb9512061eba159c2b30d0322a45c642b38bce009434089290e2e1d04159895717361a2c6b8874f0e1614a416386350c9e1f2c219841b0f0e24b43c14965a76e1eba4abc9570f5e47cc75087ab0bfe25224abc7af1c3a298a159c71712521d043518e0124e212c412c8f7d173e2d6c1598f8d113e231c4ff8e1d02ca4ffc56986170c320fe4131878f27f22a543df8fc6913f0964a628ad304c60db454a8eeb285a256c09092a28f070e1c1c583bd15a50ace394930d0ec62a541a7895b0566293c04c82bd033a074c56947418bce1c5c3a08783113e2d6c3d193b70f51227e7dc82c71b7e539c5cd478396122c3c3458d710e9e1c2c29482c70c6a193c3e5934908661ea43c1841a8e83179c33a87410722446a3a0cf7d161d1a065c28b370d022c1c3a08b8f1206006c38b8d710a8a14a43a7868b0e16179c1fb86351eda06640ce864f096229243e5846519ee1e069ab81da8e833df45ca46819b7e2e520d0c34304aa2684a54402583421b8c012460ba35a227c44d41a1804a06843678b831efa2df20d0c1a1170a2e3459284198c3e1e020d0c0250d9e068426088e11c021dfc9268b9a834306840128b950bce182c5c885311f8a3f3c327896d171e1e8433d8419128d182e5ca85e71efa2e3c4b687410c9e130e294863483432cdc59f8b350982187c7b6402592ca00945bc86d30c1500960d092cb034200944b28b1d1c021b4c5cb41a1804a25944ab8b91170a14c42f38b9312ba25643e68fc51f9e067c0d0864f26121ca403486f305a60b44340888f0ca2487498884c301fe41324b2c96511522e0a1f5c01b07d525de0cf81a120992596012895712ca130470f8253173925965c88b9517262e1429885e71f8a06640ce8a490c3e2a1490e820d013207624abcb3b25962cda305c5e712ad0fde3a7868b2036193c90987ad0a523c6a129ce0f11c10096129878f0c161f344d083f7299e1d3c6b8892512aa009438c947120150fde129860b0bca0fdc4abc7cd13250fde305896504a6182c3e689a112ae25dc1fb8b5692ef405430543f7972625dc1fb8719151d255e4ab8b368c17094c3c986e90e9e26946b888070f6a1b0c30587ac934b1e4c9ec8fdb0c7a03d407986c30f960a7c75649a1a7b218f48d9499d840e183a4c9cb7b16fa19d49cc8ac725ee389458149578982257a1fbcb9312ee2a3c42788ed0e1a1c2421982c70f2a45dc1e98aca84a7094c29483f70f361f34369895716f2179c3dc86fb26122616327863492ff4c349b88634916f170445b495792ae259626087cd12ca25fa4abd34f0aaa12b43e6879b17262594547897716ae1ee437d85f91f96289a1fbc2531fb60fdc5c1924d0f421e8c5be8b030d161d3c14f86c287ef094c7ed86e907ee006c3458fdb0e9e1b0c14f809700ce1c2ca4185ad0f6a00cc3e28701281a0f5c9bf43f78d161d3c36182ad053e301429488e907ee13042b6809919d90fde5ca8dbf160d094e129895512ae1f344b283f717022a2c5be8985202a2d4a4c2cb7b261a49c4394825904c61c444c98ac687ef1f344b28955130a0fda4c9c4070f2a0ee24c2c4c112ff4e6c7008a911db62b321fbca8f172625dc5ab85f915960fdc93189f687ef4df41fb8b0692ef17049b449658f3603ba4afce011671255e12986e912ab1a2c3a7871084a7094c4aa879b0f9a23b437e87b892ab094c37489258e9e4cd46b842538686094c3db8719295d094e1a1892505da0954129874f2aba1e6c3744925924a24fe3cd87cd0f712496492878d1ada1c22492c433058e1ee43de870923ee1e544bf892522ee24a64548b3e924b2b4c8f9902115991dae342879d07021dac8a74923815a161a48ec2e525ea054a489d44b26f1243e3cb9378920f4fb4089838491e323c4213948e91e31c5c2a587c10e19238e92089a10f26152c0a891df0c91236e8838b94919b1f3c57848bf803617dca3e80369177006c88948b38fde21c2457c74f2899229e00d93009147117c3aa87c4913f1a3ca4147ad8e9e1f0a2bfc659168d120693189e08473115c7c440ef8e321ee206ec7cd27b6183a05fc6590c2901a63e387c308661ca420d87870de9019e345874f121e1c2a032d3f103c100a601882e127e100963458719280a1c4200dc0bf0036103405f8da700370194034802900360094013c6df09b10096013806729ee019405f80ef004a07842bf8480804f009c0338065096202fc012837101ba3aec45188a704723b6c45942398dbe01a2035c3ff0471019ea7b80690dbe02fc012847b00ca01a4014801b09b2120c36a8eb92345019601282bf00c9009e01282b5004d019606e8069004a02fc1bf834f00d6019c032852704a216dc3b388ba84730ad41df406994aa02fc06e806907e608e49ae87ad123901a601280bf06fe03741a78069117622bc758876680d308e401280bf00d211ec75d406994aa019c03483e71b7e2472077c025056a02fc91080dd017e03bc45f8913113e0fcc9be8928913f019c032825081df037446640eb8922511a06ec0bf08163bba013c0bf00d6019c7bf8ffe804b02fc0338065113e50f444f802711c6236c37280bf01de03ac06e806b004a006c2ef937f0fa253dca1c887b1fa240bc68281de91b7236c483802711e2) (q (ReplayFast.packedGroup 6 0x25249a48e1d23e50a160c1879f07320a148c3942d1cca3652365c02507ee20d45ca8903170a179c012811d1eda12c436590211f7e247c3278b8f160e060c3a78a5e87ef009441a874111522e7c5c188db171a1704700888f1d522e6c2988099173a2ad41fb4857917648ba3a0c025106a2e544818b7b170a179c3a08b911f7e3f1498f8b068f5309e49284741970a0094810853b171e193c7df874f14be2c1a2bfcb9316ae29245bd82191509120630084b112122a5420cc26306ae4b8c180931b161d03761cc8dd301ba2a541ab8f41077a083412c92ef03c1037605d828505ca28dc71388bb1dfd009601280dd0bde19648f7896d24be184a1a5c71d0e86152c1a5825508130d0c1e443f189824a7452243cd8bde196442b91ee81bb0f3480a83f1079a1f343cd848101ba2e4c7e38a93081244ca06ec3cd2266037424083cd083228ec56d8407157910661e680250afe106237dc3571a6515fe1f887710799102620e89fd08122284568441d9456101c56840dd804a0f341f887cd0f3617bc32c88091cb6241406e9233168e1d6c35b86b11dc5106620c84330afd106667f846f043610444df43f1804a19641f883cd004a10642f793090f9a1e6c5794419a4c617bc5a3845b1c364c244c691ef24d205ac37d929f0c350fc61e687cd004a106420e93730e820ff44fe8621145618243008ad11c0e0fc412c91c88e8319645a387cd120a17bc3078203040e193482c861a883b009432c83cd26121ca45a38433083a1d842e0866908de2d4a20ec481079a10645a38433083a2d4c49e84c1262225f454286010c12223c08481eb0f12381c2cc94a1083510760128481079a10645a3843319fe107454580250bde12041e6841d26121ca43e6879b0c8a1ee42948719207e2dfa20ecb470866130430085e50f124b7c20e4419879a009432c8b7b1726213c98443cd890200943a0841912420f3432c87a9113e25fa3d4c78f2482191451287a917390f365ad865912b20f344b0897f952a17bc4048645173a14a4167921492c3256458785ef1012413c3228b9d033214a433b86f30e521f2c219841d0f1218042588960921349cc4848eea92c310cc231895f202e293a4afc01b017649cc775942d20da077a4acc87519f51ea639487a89243248401249298e5245123d4c529207d1dfe3d4877f0f46238458144198e8224a45cf9373083124a601289211706236c447852923dd24866df87af079b298c1e693488f072d4c1298b5a8bc73efc5834489857a2a3a240c4810dc624a2240c929166e009459e878309022ccc2448ab3124229ec13192e50d3a2cec25885e31c06197499d49218e4a49a2244c48116661f346e989d30e2e1222240c90d0c421202486c97d26e24caa3c1cb37167a24a43e6802516561e0c4908959121a2aca4acca2b07fa2782490c79b0f9a2bdc4ac8921156525669718fc714f52486595890d8f9a274c53d890d26191e0e59b892916661304369895e8097196470d4025804a1b8c02547458e3a1d147fd4025804a012c38e87cf1ba624a43c1892123e63b0445089029243248438e87cf1ba622a456988a1152924863d78b948f0724a402580250a6a24843c18b8d15922d0c52347838f061c743e787b90002187c6c08a4e8e8b006c47287430e3a1f3c3c6837507921f0c44d87450efa082c1a190c492431f3c1ba895b1bbe091c490892d85ea52f41a187c49243006c3e78fc706ea24846ef878d0e3a1d0c1e4874505be1df484a87c28f07179c7b684b1123e1e0c1c581b510a9247e05d942d03be14a499048ed83320b1c90b48558f5e293a3c1c5e715a6288c41b864f204225b456645358e3a1f3c6e942d38e2e5392025c04b2266012c20682d289132cec53d8a9b0da62ce2169c04b004a0b4c9cd877109122e145c58b5515922a34131930d25ca1ca45c487170f0512262448b9315264e8c56844898bce122429a8a7f27462af229ac7cd273a29ac29a937d24aa26fa29ac5e70f9a38943e6879b154e14d44bf826325ca14a49388b0b16121c5c6b8448996ae2a3c565897f261a0e2c294872911da10cc776848922ed1dc63e6879b1f8d122616387170e190b4e3e6879b166e4e6c5598fc714f61b4c13182d28567006c22b885480970acc012804b125212245c6892d15a6247c54a87710fa225643e2477184c610cc3b8809b13fe08a44aecdb9213d1dc61b6877092b3098c9729271173a1d3c5cd491f95a61f445c6809b13fe256480d891f213d25660cc819d149e02ec6ea492d8fa22e7c4b4879f07d62c3c1c88fc7152a24b45ce87171ba524b69d48db31abd122600d82b312b224b45c5896115a236fc58684571c3612241fa8fed13f924b63e8892d08ae3f2c3948763069e121c1fa8a630f5d25663e882a31259227e3e88fc68a6b3f1c53942d3a4e22ce2025c2b3170a2cdc5ca8b930bce25744ac889f172249343bf87a3160e386c7e5864f0e52406c31a87610ec61bd430f8daf0b8e14d4299832505a63db40258976913f36fc5838fcb0e9e49343d08b8e8f073ed434c82c70ce61c2a159c2b30f062e145c68b891b7e2c144a48d7f15920964a624783804a0acc494874111522e746bf825916b626845878e1f09621e0ca628ad3113e17fc1d8489f8bce227c30149a1872210d47dc8cfb1abe0b1c0ce8a95149e264e39280bb063d) (ReplayFast.packedGroup 6 0x37412983d508aa370422891a30fa2533432c865f11f2110c234841505660db4245848907ee30841f891170c1a1ba4358932289133efc517444388a21e7c1cc880321664aec0de893129d2185c01880330f323dac35e869287e339b470c86e9055e07cc35184431ca50f5622887d110f61e4421592cd1b821f1400d830f845602c40f04253804a0374129830988161152129c309004a03742288dc12346215412984510fa21e7c40190b31ba60c3ca744309804a037422887d11b82533432f84510fa20db4184848a86db23e41be8a1a8613114447c87d1045603dca1186e884a713441fb8e6f0f5e236a0eac1130185037624481d516b60c2455e80dd168628ea06ec0dd03aa00945ab8b5b04a614ec5a9430983aa2d6c5ab80dd0f9e1e7c129919116a5075606e86e301ba00941ea81d523e6187c1f8853b149e0db44a581b50612405a00dc01b12e529ae00d8ad494bb006c77c45f7803617da22ac01b08a9295600d8ea6949b006c7084271803609c2273c01b09cd292e00d941088e7006c2394a49803643a23edc01b0fb50a4e00d8292865b006c196473f80361cfa006c01b0019291e00d9288948b006ca3a40cb8036032a069c01b01a528de00d8e8480b3006c02c4a278036310a469c01b11a5288e00d92a89437006c87549f9803652ea4f3c01b2985278600d935a93b7006c78149bf8036509a4d9c01b281926ae00d941a934b006c9eb49a18036503a4bfc01b1edd25ae00d8f3892cf006c58b4885803622124b2c01b1a2d258600d919492b3006c9e44949803637ba49ec01b278923f600d91fa918f006c4b34273803609ca452c01b267d219600d93448f53006c7064783803621923bfc01b1a291d0600d8cf68e63006c4b546cb8036346a1b4c01b06d11a3600d920c8aff006c8fe441d80363fa21fec01b23250dbe00d836e81ef006c07b4037803600da1f8c61f1206009446d83f121e2293a1f8cb83106a2e342f38d91173a0f2420e845d1d824b8c9a441d587aa03743e7802507e22b4c1fe853b149e0db410c91e5129616dc0cc88b103a90ff601288db0c123db41b6883517190fc601280dd07e20ff429dc01b0e3a3de44a287cf10f620d43c8878d1bda4b3407b85d50162408c2c3849f0aba135c1e4889b084e3ef21f8c02507fa20d47df90210d1a193c1f8845d263a40b40cc901b170d0fc65818b051f7e408429d864f0d190f561ea83f101ba1f3c3cf802510f615fc5278219229515fe01280dd0f3e1f3c1f8887b07fb3efc810868d0c9e4a74517932d14950fc61f883d587aa298a1f8c0dd004a15fc1fe85e307e22a545c188db149e4b549498a5d1eda4a7429481990bca22945c643f18f3e1f3c8108fbf0d1a193c32c83f11eda18043dc926717122c143c28e8c8d1b1f3c4b692bd1611178e3e7894e87fb00945ca8a4904321a343e783fc8aff009441a857f11b64f522bfc57f004a03742f18ed30efd178e00d80dd004a0e64966894519d20da438f8f7901ee02bca12457f81ba00945ca857f1da6178a2bfc7a90049122637180dc883b1f3c3a182e50c161f0a1fed2bd0bc50f569af8024861310cc1c392ae81bb03743e6830907aa28ec20e8489157a051c1fe88b115f51226398841d9476279c10a81430c42504c33685e50bce193c5aa92df039d0f561848b5901ba0094465879b0f9a21ec5a989e70c422432184c3d506120374465841c83ab075404c866d0c12180c6d6864f0962179495e8583160a152c2a18547293110763e6841d0912272c0a388b11c4a276a244c2130286073c0cc8a2b0c42231c81394131592193c2f28646883b288c51589b286130f5406e802506122e4c5268e7d083a1cc44fe441d8286188420e862102860e643e6879b129619b4a0981990c9e179421893090f32274c47e441da6e61822184c0dd0e620374012841d0612122437d89be8913084c0a181cf03324c9c80b441d87aa03740128ce306123d0450d43f7828e050c4e543d581ba1f3401283d507ee2b44515925513f90fde3e6901913fa10747f143d581ba1e6c01287cd10f60f5424483f70afe495436584c11db64dec48646cb93964d449b6457f958e2a2c13192e31f6a4c6c58143f7891203743cd80250f9a21ec1ea925507ee2b1c51589f287ef009426e857f0d9628ac1fb46cba596048a2bfc2e5115e4c6458489f926fa2b32244c0dd24de009220cc68f26850fde96589fa87ab1e6c01287cd10f62e4c5bd83d5159628ac92a89f687ab170480c936d13ed0f4e26089f286130e641e940dd87ee122420c80dd004a0c245cf8a4f07aa298c2bf91f306da22c449e457f973e08647a0857f15290f56527821923ca19b432783d50d962b4c1b686791b5a06648278b8c8d9708641cc8f41152a1c9496482e5058e4e4c5ce43d58e521d7c1ea430989120c24012448996ae2e5406e8a4916862b2c10c890317263efc7a08489160d106606e84190f06037420c802506122e7c5c188db149e17048f28dfd14c62a542bf90f123e515fe1cc840524d90c263d789491b7e298c8f9934908ba0c2220cc9030afd037606e83f792ca2d6a06ec6cb004a0fdc08e8de70e822e7c06e8a6326be47cc20c8ec1121224f65878921873e11746be4909a4ae120612c828592b6379493940dd804a20d45c685e709022b4c06e82848e831b2c3d78a631b7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1da634787108e7349c450846f78c42284a2a6c621143114762a891f0895f299450994151769100e2eb854d11090fae5348bb91b1228621a3c4c70a8212ba19ac79721510a1e28c8af080d70ffc03540e786320c8438c956e80d701ac15d83be80d751ec1ff806b066a0a1c07343358fae253a073c90100d626dc03583ff160a09e41b88035006617c41a3406ba01a0ffc073806b1a3a231a035c3ff077601ac07383ff11f60e743cb806b1a3a039c1ff8b0507d61f542018487044608ac37b8739066a147239cc7d50f2a1e5c52e934f0afa12ba1a3c347058a4dfc35d86e88a3b2c9430d43eba6fe13d4374415b859e28e2073c3ff1b4e51ec07388ab02b5039e28e815b01ce0fac1ff84f5160917e635d82c487d724041ff83bb0f2e0faa073cce901ce1c946f3415ba8f617e40ad43eb873a4dfc59d861282b7056c1f5851da01a1ba21f5c90102b617641ff83bf0776403413f84d1004a256427a84fc82b71b8c1bf815a866b2cd439c415b87fe056c19a9479072e059497943358fae0ffc246815b045a4fa445a83d485434f0c30c41fd808214720adc7d707fe121c24681fd0462036c1f587d707fe121c24681fd0462036c0ad8b35170a0eea0adc7d707fe121c24681fd10b61bdc7fc91270d1a298c41c815b004a06243b486cf11d600d415083348def507c0b5455b8dee00cc2ad4d2b94c250545d946238c4618944e34d25973e17045c149fd93fa17044f9454d8a9a03da684cd091aa9347667480e6940716f42e18a029a373d7c0bc8e9c987b3c2c61e4d178e324a421a3c7d50da60d1a68ac5c3275e2eb2685c7950e1534267ac85051eb9100e20187d509190cd612883349a0b0ee41cd8346866b0dfc3ae8469066933de7998dd705fa3d12676c10506c242ec037485b81c203c41184347868e121a27ec85b09fa37fc6b34ce3847a01845e64c3d987a3e621acc5bd17590cd67d38d691f063d7c6fc8335020a0d648d344fd9d9e13f46b14c43823e177a61ecd690a023e72143c287077d301625f888296cf256c6ef8eeb1c6a091c04a8057093e29144bf898d16cd2c1e41a8b0687a310cc1e84be98dca00925cbc1b1290d247e48f8f6c972b0254048831e97270a1c39283bd17261e543444b93850e24641de89490f2a39025c8c39b15d92e3e38f809501223b2c18e4b8b869e4a0203fc5cf00fd2e267d9836929be03da5c3c795073a0e6c35084c9099e00da576d4bd15da1f12524ca490ef92a9e01a837504e21c7c5534b858e722bc24dac2131369259677589651c692e0602a873896ff1f3c77b4a4195e213b44ac473d8cc21cf24d8c219136126d610d8a40836726d410c8f0e808f03ec023402b805606ca1c1c71d0705029607d80a49587047c5614aed88462bb21e3c3c70e15053e058814e88a7041422949db91f2276a446c0f11119011e02391bc96fb12ec96e451d8a0a147223bc04108ed2dee0849532819307ac0644a2791f2289a5bcc71918792d6608294a693c323e44f04b5793264d54a164a3f8c9e24a24daca3f043626d25aac5bf1f752d4e39280b324012a2e2f786591516413a59bc795166e256259ec321167a0c7a5a3c99312b62cf61b282f49677197c51d4b398daa009259bc4f50d852cd613f83be966713d4578473188c2117c39849a5880a2692595d1a3164b197c4d94b1d88a2292a48fc4b1123d28ee3e88a3a9637077c9da8a6a962f09fc6984b0d8c9e19aa585c5a70b523ab23d1c7a30f422c6a584c1b710ca19243cb8de290cb06dc32541b38066007c4f0886505ba06cc07b48c7928a0f5406f822b118d2c1e2eb86590c1d266e2309304884b10941dd471b8e361e744cd4b05877e09fc4d24b038bae17bc4c6930695f700cc57bc5f126fd2bce202924895e31e5c1ce937e87e30de41f847e590a21f9256ac43308e52b463e88a4d07ae110c4d94acd80a60782565c96703c11d3605d81de88c700dc46993428507118c3a6943284eb0a0c13a8036958f17bc9bc46af8e461aba55ec0e101ea177a55ac21925712ace2ea85cd01ed250e07180f30469112e22589428baf17bc406425584aa1c322e7c5cf0bae03da03fc96701ee0da403f4aa785c20c6a1fac20b01ed08e61fa823895270e8c9fd4a9188ba3bd2547c5b500b11d663ac875701ed2a364b089e095174f9c30a4a7f857e256a53dcd5b05e50fa695d83e883431f3c3a1871303420f22539c4511c3629cc7e543838706404a539d4e924e906860d0860a949b102c90f4a4ba71e1f1251dc3d714b928be22b83f508e5286e1b2837301ed25ce59f8b5b086a2c3a42ac0e11fbd200e3a787ca8e7f038c079822e8e7b197c07b46bd86e2230a358cd1d1a851a4e3e8847b149914ee794941d1e5d1226244853b0ac615846f8453b9f2a159c6fa44899bee3e7c2b28f968887197c39e406580ca077a200c8b1161d0fde05d93ba84a71d6c3e540dda7ce527a012c02501ba114447c8253081a292a129c02501ba094c1fb845111f20acc1ea87d1260a25141b7848b022208b46e0865908aa468c1e482b9112a2aac9f38931037a185c0198fa887ef0dfc1f8c45111f21f4499483d5928a1cfa129c02501ba094c1848a6284a7009406e830904a50db622888f9080211ca129c253004a037422887d107aa37048d194cd0cb2110c1b689ff149e2fa4569436d804a) (ReplayFast.packedGroup 6 0x1bdc74b44178e72284a1f5c28d07d5101e21a8a7c84d309a45b742f59c022c5a176cb351c2e473c33b8bc2817f2ddc5b78da716e502ae05f82b924a202ac3e782ed1b762e441de42ed87da02ac36d87cf0572494405f840505460bb417a8b0706f50bd61f682b924a21f3c4548407080a0b0c36d86e5004a1f54143894509a21d7415782bf0ab20ef45318af11cde35cc7b28f3f1f0e3dec7488ec511d6012402e823d020a1ae4093848f0fc90bb63cf8e0f05da0e7480742eda3723832143cfcd20761f12134cbb314c22d2c6c28b2081570ae492883ed080a0a8c1de8797073a02ac06e86150cb219842aa902f03b502ae15c925106f60a8c20382b91152494420283ed015627c40aec9bb1c0e405a055c3ed05720bb41de839d080a0a8c45484070586494405f82bf02ba0e6c36f828705ea30dc3da85c523720c6404887970ab62b5c119838705ee0eac2be8af11482145401c80ab0e7a14ec6878e0906465324358823f04d220a4416883d109a0b541ae821b08de105c69745c59c1a52022becd2b272a364217ac7970ab62b5c1c382c715da0bd43da80e10642482c29d415d873a1e543cb86e926fe24643578b8102b90bb615c9251017e0fb4202840711520a8c17683bd073a2a2c06e84af0f2e0b0c15f85551a1e15f436f86150c9e2cd42e2854d265e0d5c70845c58cda25f410d8b768afb298c2e245558f2e445c9f893b10c290bb615c9251017e0afc1f68405080e22a4151879f077a1e5c1ce8a7b06f60bb2257c9e5138e277c4f88f11142d0bb611987950f2e2b5c1f584af0aaa1b7c531937f12921a843da857d09f2008c062892f05d915562aa86fc9293376c78a892f05e60bb66e88a20817f0afc15c80bf07da0ef41768d6305be3bcc09980af0e321e5405a89490a9e03dc20282a31c05280e955871194724b44519440f94862cc45b58db9203d0bb615c80bf05da0afc7c5837a85db0ae405f83bd0f2a0e1c15f8d63058e04cc38c8f8b1de60fb4202840711520a8c56b82ed081e1ba41438a4115e201547ed853b8a76290c4f88d8916d514ee11987111c0e086c310853b1dae29445a0819d17411c4620d8d68881f1d0c3e7877d28ba1c22176c2b9017e0ef41ce87950f2e1c641f684050dbe280c585428d881e0bb205fc28d05720fb420283bd0f2e0e74388880d02d602fa388c2b924a20dec146c2b924a20a3237eca9909ba2a7a176ccff1ada11ba146c2ed07da0a8c15c8405077a1e5c3ca839d01820a34330902f19f103066e280c08aab384467f840f8dee086c70342ed880e1e7c1f68d67054622a415c8405077a1e5c3ca839d081e008c2aa828d8c2a426c14687c70f6a0bb22aac55529063b9c3da86fc881f0a8c45483ed080e10143cf8de51ace0ae41de86e90f2a1e5c6f385550c2a103c52045559bca197c2aa872919e61c442528afa9bcf0fb4202809514811bf637e8de69acf2c2c38a86df0d0a359c34282b90dbe1c5458583ed080a0ef41cd839d1bed38466c88b6e8def11bc7a08a7d086a29e22aac3eb0ec20a7437b930d1b210bb601180210eaa1d4c17685550e1d383e2f9860d1c1b426c3e34e0b8f4a0e446b74e0793ca10d44ef4d6d9ada271a14bc74f29de35c4345874f055e1b0c7ed8ebf0cb2200c14b864696370d9458d81e09c0719843cb80dd0c29153e2a78dff8ea61c226a2d1a10f85343e6878e371a8a05c47444a039ace4dfa4feca0313f937f601f86b29bef37dc385870905da4dfc07a94ca9bef401c78a87550ea60bb48c194cb26fd37d67098e449be339942c4437791760ddc01b4def9bde433a3edc0370aa61f6a45ac8b504e537be3c994008ed30a8c3a7868b1b9223a458286c3006a12943b4900b1249253e6e2894e83fb12440fe48e98d161d3c47480670e161c0499a4de7a9521f120d0c7cf0e8623340d04de58f9e1d0c0d0c1a10f8537563cf87cf24cd36fe10d8db993e208545214daf973a2e0c2988b8c9b4f2dd454d8a888def2a7c9868b6e895f1bdc2574d9196e613745b14d6d842628826b4ca3913ca38c45984d67a4be459c3844d638e3230da6abcb6f06ae2a7a6a5cbc119fe2dba6a1cd2b142134c625f8a1088e711cc4dd4d159a2a1f547d743d387a627da692ca171c3e284268ecb4b059e2a7a682c943254d31167108b85919e30125a3ca6318092cd659a8b4081830e7403283ff2472030406f902e966b2d8c58a8a991e222eaa58bce1f178509be13c8b4684d709ac003826e96170a0412249598c12381c300494f960a2406347837786ee216a47dc2e910b5231e25f88aba4e234045e147d5897612fc5d245418b863492239c21913e10ffe1cc895906ee23ea1a3c4f91d1e497c07a825485471f44151834686db35fc9388bc2868f01ac463834704522bca1a3c8c706da1f5458b8901134a01ac36f87d107ae020c4a783ff068e09e405e88ab098e11cc52e845908b62c2c2a08582915701ac04187d107ae1b7c58b89a5068e09e4275c79f26e90d1e3e8806b07fe1e7c7ff88ab0f2e1e541b88a5d09d60d1c9ba4af7806613b457b494f92020ffc4a788c6964b1d4c9d5494f88e6116c22c8455167628ec3a98eac918f0ffc46383ba91f71e5442d8958918f488413f806b1202290245ac553188922aea62806b07fe1b546824885a07e4c0c379485b8a9246d23eac6e500d5)) (q (ReplayFast.packedGroup 6 0x96429a45c58cea4bda2c1c2eb13c1094e4778253112915f63a1838307a90ffe2a58153123a1e4c1ff455b806606f227bc7d109ed14ee3e7853a8a9f10cc96143d187a21d8229dc7131af514d6914901d1f1513de592848689eb280425d89f687a712fc1e943bf8d2a0efa201c02f080500b60168aa685a71a2c16944eb8d1e153a257c68f11f50e0e3eb8382895b1a3c42d448d811625da243c40b147510962058b3a881f3714565440994e64b62202c999117d0ffe47888e287db140466843eb8cbe28921f4cf6b0f8d094e3e8845105ba51dca75868d0e96094c59743e58a5248721e3cf9302450efe25e8024877b333c732436f86de258424343bb8cbe286a1dcc16506ae11d41068c50873b49640f0439b9b424494394944487330e7c6be4397845212321bdc79d1d490db610689f4866b11441e4427f8cb23702112c225045a09fa17ac4510fa2428499e42db85ca0f1a15ec54b02a20b8c01b85f70c9604d43cc42a39126469a14bcb7900aa0cea030c23d00c23a52146c5290e52263a140c3e9085909fe61f820284f3282c2988a0484e7497c747870c84df4aec30a42538b52169c3e4424f974a2ecc2988bbe845f125439a8a6e8427139491c42038eaa1d4c07b41a3a3de19642e24169859e357c6d986f482cf1c7c5c4415d9ab624b20a1c7d108b2508a076c621140903961638529230503762a5948f0c921e4c3dd8380817f23f42c1408394c208645b7407980f203b49f4407981061b4c03c80dd1bc202fa06ec08300f20e5c3cf82a307da0a7c0d182db01ba039458240dd80f20fb41cb8083053e0f940e1816905b60af445482a3017e025404b80db11be23d449d8953118226244aa822f042606746de89a8817f020c1cb879f07da0a7c1f281a302ce229a03cc2a3010601e432c8de10bde02fc20288a911ee050c32283bf160a1da42a382590daa1ae40d0869c818312fc4ac4079854622a405f840511ee050c03c86b901821b5404140c1988a009203cc40511ee020c151868b0e9e23a46e486c309ee13d457380c107360e7459b93eb04e601e42fc40c18f3e0ee49528272817f02fc060837b0cb237840418b0509ea2c0a060c0bf01060a8c06080e5160a2ccc1dd40c1915202fc47b82a301061b3c14640bf9516020c36788a9017e09e436483bd0736030406e826f04050376041827f0155030604186c91152030436a815c817f0ae415188a901061b3c14683bd01ba050c05f815d066a198468f93b084071b5417641438d92020a05fca9f0406352a055c719052d020e9cd80ab01060ae49f440aba4a2020e04180ab04fe366c454814305460a0435c80bf080a093c1df40bf85020a8c0a180830a6a22a425780bf043614ea0a1c083015614d445482a31b8a09fc4a783ed080a0a04129825902860ef2129c36d04a50a0604180ab1b8a0a043908b87077909fe1518279136e2d4c05d8b1b12b5050e38b879f0f2e1e541ce83ff1dce02dc2a580648157020c0a187cf13a602ac3d881430546375445486db0dca1ae401284bf05e9080e4148b6e828702ac47b80ab0286080c16d82a92391080e0a1808311520a8c055924b077e096413f8203159e37844d242038406094e5a48b6e840722ac101927114c1080e455927116962c846c28bb2828702ac3d8814282bb2d1c012414386f622a4151828c818328443108d42815703042f180830f3e0fac05588091cb617bc82786590376080c078825281570a8c06080830e4a09e420283ed11520e64055815d02861c421f5c0c11726020a1ccc40f0afa280c143c34f257d0306041879f233e0302134c7cf050e102447f40c1818210141f6808311520a8c146880904d202fa146c3eb14862cc46dc8b6b0156407a134c15d0a760a344da40c18dbe10141f688a905461b6c1bd8a6307d6290c4f8941516d502ae521814313e1020e04180ab01820e649368ce9160a1e7c20c8182818302ac47b80c10f3e09a436e86e30f9a4dd220bc0db010909a66cd82a311520304134825905021f945f488c70d71030605588f70156020c1dd83bf07360e7413f80c11b8a196445f436d882e14ea176c4d1004a17645318d1481830eec1df827f0181020e05593e9010506863ea88da810702ac47b80ab05461e7c04187cf128a068417686590bde1f1c2128649253e34e4256861b0d7e2672176c8a90f3e020c0d086e30db61bf405582ed2392096437288c700490bb615188a901061b8c3cf81a10db61bf41768be881070db43e686dd010613aa1b6c08311520db43f28259298a22a4041836d05461ce405f8b3509820dec70088aa86db1b7c374828104d302ac1df424f84b20db2041c08301561ec2041c2a31152246437380ab2496156c1bd82691c2222ac33a808305462bcc6ee88551fba1a6412c83b9049e0b122adc0ab2496246437382a31152156c6f085ef07760efc1ce88b48ab70fac2ad49198156492c89986e891ff1f3c3a18d45079122ae5a68a65176a3614591482d89822eb2414cb4b086a2c823f2c739115649c48244739977e2f045de86f726951bf65d28bbf169629845d986f7033a23fa35cc6b916dd1bde68e8bbe8d732c845df86b196963c4454f46af8e1e1c243aa8d028103020429345c5a53e2c0a2bec71102ba085423a455b96de27c45b18a8316d515562f9900e882f086c20b453b88de) (q (ReplayFast.packedGroup 6 0xd6c75183f905363d7249ac4330f8e1f1432787290cde11ac3b245df80f22bbc3da85de8b1b1b0c5e28ba70b82194c1b38bc300f22bbc219874b213209644cf8a4b0f6a1ff407b858d0bbf07840ed80990332487490b86f1058e177a2c6c58d034e2dcc21c843300f22bbc84c82590ca60d9c20a8639041a4ed433784750c9e0d3c1ad8ea30f960fe418d85a9049a3d723fec7b529c11d2e07880f30eb64ecc3e546c386ce01e457781a716e60a0c84c82590d8610cca19874b1db2059a361d09904b211b48bb834f058e524a329c6c3086601e4577909904b24b0c32947e59c9e49ca361c65d0d861f2c32781a716e60f245e2836700f22bbc1c59099076209641428ba70b8225f4337820d03c202642ff856e8d870f245e2865d06ce1ca40d38b7300f22bbc84c8259050a4cac5d3465d80f22bbc1c581b514c9194e1b38719034e4a2c5b945df86ce01e4577909904b2264c18d8ba707670d3c73b436780f22bbc1b38bbd269a42621b3caa106ce1b6c5e24367834e2dcc36f925d17350a46106895c834f0ecc5a684510ca60a4438f87d707662d340d39477057222541b38a6503ae4a3c3dc436780f22c1c1b38a1315de22b45914367a9220a4215bc2dd06390a461488a65160e2c8c03c8aef115a284c329865d0fa22932148c65d178a0ecc5a68653160e1b0c07080f505ba0d9c2178ddf03622e9c2ef8bb50b821f9411481d714264f9c4218319063a2f0c2ac82910a623b2415b8e7302e235e23f2c6530d860d9c1d988c316991f6e39288fd0fca2592361c65d07662d34329899f0fa21b0c3e881a9085e0b9452546c380b2038c3618a4a8cbb0ecc2288b4c87d706e43ed43b38ca61f4441783eb142601e457783b301362ed21f5cb0b14ca0fac03c8aef0ca62c1c59188ad0bf2284a1d9c7fd07d623341d5865307d61c645838b23133e0ecc7fd878f0cba20344df893511612c2e3e887390ca524d63e88653133e53c4114848b28c226ca1d9c7d107d62c1c59183910ca617bc482865907662c2c76a864487d70fac29491ef177a2f0c03c867707d614a43298bb50a622e9c58b893528592c5e5da8aef14ca23d46c043eb977a2f0c03c8aef162e40fc39483ea962f2c1c591899f26fa121c50946538ffa194c47a8b0711622c8a1d9c8f50765194e5508b07164601e45778389162e2f0c0c18b4d1abe4df4219865314252c5e03c8aef160e2c8c9be8a13133e13da585c25906e2455a583c99f0565238e37a878707611ff603c8aee89c722a467e43f58dae00921a8c14714650b26320948281b31ff42cc808f01fa46ac06c821f04b60b241a8830080eb169c1fa401791c637d2003c59f0d5201d474a8017000e2fec2714b0591721092581c2c11ad61aa41568d5495f722a45944af3987e0aca578c48912f52bb64748a7095cf0e7c6f682b2852f0b6c14b4ad78f3a1f4488c4acb934a2e7c01286c91efa2e62344c45d263a4c6454881ad05b60a5c231c2eb05c2060a20bc79d08c50ea613e818285b7133c1229362852f1c84469868912fd0546391868511aa0b9412282db02a20a5a144c621272908560a08215203d007600e841684ef0a2413b8036849309241d4424b8f32092c09a8a44956f018c047859721092a9e1938f1285e3060c17840538e3a174436c8a8f099a014c2c54a8f848e01e41454a839c3e35fc258825916ad29ee922879502a529ce3c884309483130487849578e56255a51dc7212519280e55b8da294031e741ff868505ca390425688a5248a465c7e0879893eb098c4fa49f784c6536a4fac079156126de4e382cf13c91836306824a936b038406f8466934b1b7401247ff83c21ffc0ef499da76a4a9a4bbc37104fa256a4b0d503138d0fde2da90f4827700cc05d813b07ed25666178a188fff07e43ff495384e20c624a7c2c7269517ce5df824f1bd10e8e1d185f28187030c4e349498962096412240c3940a33f40618eb5137524be33d86f4925b2acc2c3491d8bce3db43358635096240c21c0c6850701139e2d584e692332acc21d48ff8992133c49e48fb8a521c3a238c34f08e123de0a38a6691eb051c53248f18332341a474c1471441238e0018e1305fe395246dc68f035a22ec13880b50675231e5108141138d22fe0ce8ae29057298c0d0882a916b189474548aba7ca4ee22a0c05302150d662a08359173d229e1cf845d245100b6016803684ab151412a43ef85f2106a1d0c3a107dd10163ba858685c70b8c20245f38be634a2449c09501220c7242dc2e1298121563c88fc688cb119455943e1a7ca09341f044d785820aec4ad402f803a00bc26b940284d31e4c1344829a5c2135a3f2c0b724b518b60d684308a93152401b40dd8e2e03747e8862c81bb06c406e4405931a10123e4c5d320451c4605d871103c11a6671186988f6306b40ed47a78e2e15142d485808ed31f4422892cd14da370454787c48e730dc41cb47358fa22cac3e147118456088c39280bb06e24a446ef82df01ee1514a168e350b9626ac7c68a5a8dfb3e346a082eb006d18b62a5937887db0fb466d42438f4e18b4121439788160e5a361c203285d1afe23e81da8b07160c4bf46b99f1e076a30dc45b08b228da134c269113517e61b88ef309ed17de08491528bc71c5c172833b017202cc2568091114a27848cb8731040615143864535870e) (ReplayFast.packedGroup 6 0x161446d85df1bb1159e06d80e30ca603840978f1f0efe3d2c3a58d550b0a011c7ae855f0ac6159c7ad8f57292e1bac31e8f630b2a0cac3af88db129a1fac443873a91b71d2c6aa8f5f112305fc728463d8abe194c0238f5d0ac63d6c31e8c7f1cb104be0978f5e90f3184474e474b808e3d7408b873f9e3e1bfe3348f5e8d87045c78f812f808e19a47ae4119808e3d742b381191e9616143618f63155a21e43fc812e8d87018c0238f5d0b22159c0e481171e3e04647a5808916f61fdc09745a19e963ccc2d090ad1e31194e0238f5d0c1b3d843318f5e8bbf0bdc17f82fb1e663d1402b869f151d16866aa8dfd1e6516160238f5d1ebe143c6aa811709af19a478f412f9e320aec7994047822a046c6eb8d55025e011c8d34247951e3d12107c50d0a0e3d5c090c16f1eb1011e0238f63023e3c7c09081eb03d23d840e4c7c11ea904863f888270fda1fe43f5881b025e046c6aa811f1e3e04546eb81211e9603e40708e51039a3d0c8d5821f014a3ccc17b846b1e8a340c1238f55082a49dc88a8ee4825f046c6aa811f09ae3c7a023cf5f041e3d5c0908f4b0656046c6aa805d022a375c01d8089023e3c7c07c850d208a1fac0238f610b4207ac444404781f2048408d81151bae047c78f820f1eae355401d850d208a16143f888270fda1fe43f7818100ba3d2c07180e118fe04bc77281c903ca011c05280a1013e087c73f8f5b1e8a157c17b846b0b3e18f46818f551eb2108c25285191fe104be3f687f90fd6083c7ab81211e960cac08d8d5500ba04546eb803b0112047c78f80f90bbe2dec4448f5503ce3a74097860d0aca3d6c320946303860714052863f884e3d12306c0a301420bec0e28d271e89177e08a8dd7023e3c7c3f687f90b3e166c7ac8f5b1cc6157c2ef45858fda1fe47a58f331e863942107c1211e960cac08d8d5500ba04546eb803b0112047c78f80f918fe16147ac859f1ebe141c82287eb0fda1fcc5bd88890ff221447aa81eb03ca079c7b08ee51d3a1834799910305fe083a306c12f0236047c06d91e107b6183452345df9e3a39422c2c49d02423d2c195811b1aaa04546eb803b0112047c78f8f5f030216143088e9d0bbe166c7ad85711faa0b243178ee5112239422efc1e701f241da2c2c11f1e3e3d7c3328f6089af05ec72844cf8f361f3443d44cb9dc229ba1d4c22901090b8e149857f1c690af647681de855b06c4782422f886a1f9206ec0dd0305088638c832122ae02d4171413b816e133c2c441398e7e1bfc53590fd027104de031808f045d03c60b882a280cb33f47be863e805338ec57a4009a4e6002446a8029027603c2014c0bb03be07e40048c3f0d0a39043ce88d5057a019468f81370f31002639180090442089c156890b04fa02ec0ef85871326256c3c1854300522cf40d68964855b1b741d484d705590ea613e8a7e855b22a400486db09961614110816d0176157c17b85df1326256c19c90b5055a1b240d389e7075235ac1518dfa8753359415183a88bbf02ec34f827727de36522c2c4c90d0e364a1d4cdf30d52375a1b3c8a916ea2c9c21a8b4e80131b6c4bb93b50ee203c41b3926b14c649ac77580bb0e461a7c4ad8365057e0ab4364875b19a600221b3c9770dbe2672078c9770e4613249ab823701e2257a143c21908ea0a1c95541a780f22bbc1d488f5034e2dcc532821906ce2d3480b88b10cf210cc59181991d3d117e303894914690ea61b38b4d0bbe069c5b9845f178a2a841ab83a9177a01e4577934d0b0a11b41638433143d177e22f8bc506ce2d342ef8ba70ca617043618bc30ade223c04c8531249e2ed2361c5df0ca62e9c22f8bc506ce2d344cf86c302a6236c53d46c38a52223a2efc0790bbe2bba32ec6771505194e82483a988be2f143618ba70b820ea41b38b4d0ca6060c32e82c717861d2c41a8bb48e9714c49c18d590df11b0e1d48367169a194c0c181a716e6267c03c8aef0d12242459143a986ce2d3432983a88cbb0d9c5a68653030601e4577865d1326096498c9257164519760d386c316e64b1c32e46c386ce2d3432981830e462e2a32ecba708be0d9c5a6865303062f145e18e27085610bc5778795073e06c45918bb524ae14c469f888e8ca7117c5e281a706ce2d345b988d515420d5c329945b0e52197473b8ba68cbb194ca2d872906ce2d3446a8aa108be2f140d38b73243612b43de932513c216dc4854653858e0d9c5a682eb034e2dcc22f8bc511aa2a841ab86850f3a267c3298ba701ba4c34180872904b23e3416d8a228ca7117c5e28367169a235455081a726262dca2efc1a706ce2d345b987e5145624242198a1307322c8a22fc7cf08be20e45de445f8f9e177c38987b906ce2d342ef83c908be1c4c3a187cf034e2dcc4cf878d05121f0c44d8709142616b4213896703b5177e1b38b4d0bbe4b343e7807915de267c5e181830e3e28ac509837514da28dc071807f17122e6c12c8d5c8bbf0d9c5a687cf0f2250fc2ccc7950792108c44d458d841a49ca1b3c1a716e601e4577865d06ce2c8c21a829086cf19741b3807915de069c5b9858d090242622c6c1a716e601e4577858d05230a44237458d8ca60d9c3618bc3174e01e457781a716e62f14219874b0872426412c84150c7217042c680e101ea2af449a87b50bbe325c1068237013219bc23a921d0b32)))) (q (q (ReplayFast.packedGroup 6 0x4d47ac8507129a015c77281cb0bfe079c00886c31ead015e0878f5f0a52015c7b08e510c8204e4123cfd5025d04e6294810f00ae3d84320813503fe00440e28fc128c6185a09ac529021e015c7b081ff00760a4c2d68d551ebe025c25282471dca1904a8a82c9002207147e081bd037e518c00f813505d2064c5468138859354540ff80970c22080c0c98b2b1585091e2528e51039617fc16484d31ead043e7af8e51021e04bc28b80510edd043e26b8f570dde043a100cf5f1ca200ec0c2808500a204ba08cc1731fea3a6a087cf5f1ca23d7400881c503963b947f286c51262185a07dc6651ebd015e6aa80fb00ad034e6aa806f85823d2a02bcf5f1eb6015c3318f5c80af3d7c7288d55007a036c01d85a300ae176c27d80710fd6218428f803b1ebe3d5c74d859d1eb1015e2d18e51007a036c01d8c7f0abe15d42b885731bae3d5c286807109c21fac0e281cd0396214c4088f1f1dca05cc53592611d3a0c8c2348f4f23da3d5420a81f70889005600a84fb1e660bfc7a580111ca2010c06d8779058217646aa855f01f60eda00acf3305fe3d2c0088e510086036c28f8779058217646aa855f09c100460378f4b00223554291801500ae036c34f810f215e0bdc17d824680df0ad400ac011002a355406d8316802b034c6aa8e510232049c74e81291dca080400a85231eba0404021809901b600ec67b878300de1fac3f688610ff2211c7ad86b50b5618147ac41198a4604647ae8e510086026404480db00763d7c39d849f0e9600446aa805d09c22534857855f0fd61fb417b880f029617ec1d587731eb21dfc79980d319ee0eb4131825b06721f641c284971002134426c86d50dce00849f58ae7102e1e8c3c548179422246c530480191521b743f1c6df06b11dfe34f90fa8ee7394402180db1eba148c7af873b0e9600446aa84e1023214542e08aca8023148c39d80510022145c3b7c56724bd00467ae852300221cea3a5c50309a63d6239dcf5f0c3a148c06d8e5100863d747af8f5b0ac61cec6aa805101323a047ac849d0a2e45f239dc50f09c1148e7ab84d79ca217fc7af41199ca23d7c0978f5f0eba3d7472880430a46127426b8f5b0ac6163c08c84fb0d9e198c9f08f6089af3d7c7ae86c51ebe3d7439d84d68e7f18440c8473b8a46134c24e82c91aaa145c365c6cf24bd0b2604b8e510086036c4a684e10abe3f6c164862f03ce3b92291cf5d1ebe148c362c6631ec1148e3ae8f5f1eb2164472880430a0604642b18f5b093e19a478f855f020200ec2d68a75052607fc375832323c63ccc89e8f450f06034c008c52300211ad627d803b09a634243bc86b481a7355479980db26b23d2a013d25900aa15dc24f8026802349646eb81010d8a127c7ac8591007601440428f5f0022061426b40119eb2025c06d803b1d3a186477481910b5a0a4c1918011285207cc7728f550c8221a43d480d319e51b167ac854d8a063d7a269c4fb093e497c01d854d09a63d7435a86c509a1134e2db84fb021e0144269454d89f6497c24f8571021e014477841e79ca2072c09487eb0fda206c3fc81a51ca2072c01d81f103de3d847aa85ad0f521b2c2a640d99d3a079c728812700be0734021808f01b600ec7a6881320d63fcc3fc880f104a3c740a5855f0aca3d5c028852109a64f0c2478f6101b21f8a37fcf4d1d39079672881c71ebe07942ff8d551eae1bbe24f80510a421bba0f2ce510cd23d740f286650bfe3d847ab86111faa3d6431785070edd07960f28e5102523a7444585ff103e3d5c0d286c38c5e3f5231ec10921c9183631881a48bbb157c2b184d300aa375a2d0c041208916162838f5e8acf1b248a0454d9e8a02947a545138a2616942ee8fd90d8a205a087c10f1eb913864a680fb2375111e2da80f682ab218440884e1002a05521edcdb113f5092e79980db1aaa1de47a582ff054507f628384950b2e3b344a641fb8ee617620bbcf5f00763e04097c5ff1ead048630f854c8233040440080a0821f35542878f5e81b718847af404780ba07ac2c98d9f0fde42e201dc0471eba18340238f5d00763d5c06d874b1aaa52ac3f58861102227547ac86111d3a04bc7aa95051ca1036e06d81171e3e043c7ac86111ebe05dc74e410f80763d5c08781191bad036e01d8f57008e3d746aa80db03fa3d6206dc6111a3500ee0238f5d007616542c881211ec500ee7af86c31aaa224401d85671aaa036c0fd8e9d07b604c48f041fb81b63c7c2c2812f1fe61fc485c412f8ace45548e28ee481b7159c2c280e301be03843468dd7129a1fac430881101b63a748aa8d2d1dc9036e2b387950b0a011c7ae80e307b604c430891b91eb208b4113860528ce111c3e0848f1eb6108c84481fa8077159c3ca87970b0a011c7ae80e301c2036c63f8f550c7a375c0978f1f022e1dfc6aa8f4b06523d7c01d81ef03e63b9474e86111eb222444a687eb10c21814a33848f1eb60b24125855f0b4100ee6aa803b0112161407c90c28ca71bfc7ae463d808e3d74088873e8acf011c7ae8f5f0ace375c08884d68bbf1f047b145679ebe18842ef8f570ace036c071865301c204bc78f877f1e961d2c6aa8f5f0b0a011c7ae894d1bb21fac3fa82f705fe0bec436887d1e663d1489a92271ec61bac3828a291eb5177e2b380db01c6194c070812f1e3e1dfc7a5874b1aaa) (q (ReplayFast.packedGroup 6 0x12542cb806300223c7c047805f28ce0154409886f0ff229bc29c862f0dd601bc7b086311dca00540e281d71bae010c05080ff014e1f747a582f704760b3499c8f44802b004478f81f903ea394409380271eb6165c04780db037e3d7c08c85031eae3d74160849b002a3d2c6c68dd680df3d640138f5b092a165c74e801300be13a402a881310de14e433d8a6f0c5e206442c87f9103a519c0088f1f007607fc037801b1e8a02f405287c11eaa031c77281bd1ece360a063c4690e52447c3d286ac817b071406380bd1dc9031e0e280111e3e394404981d71342375c7a5804301fe028205ec0111e3e07fc01d801b1e8a3944093919b039101be7ac80271eb612542cb8e9d0026017c2748055102621bc29c867b14de206442c9467009e39440938063011e3d8c6d887370d4e0aec79980490fba090403790f71dc9029600880c71e3d01be03180271eb6023c7288127092a01243ee823b00223c7c0ff859710de14e43758a6f0c5e13ec01d806f1eaa07cc05280bd018f44dc2a68f5c817b3944024880f0ff2004478f80db038a075c0a58dd704b6029a052c469088a10549f881bf003e0ea2037c42727c901560138f5b1eb23a7400984950b2e013c728812700c6004478f808f01b631fc0c78f4722aa54141e08f611dca3d5415d8f330092015429c88710fbe08ec11f8f45067a49e41a1842724ee11ec23e80e706221ee202ac03b012610740088f1f004e31fc375805480bf394409380271eb612542cb80111e3e036c01d8c7f10c6219c4378ff30a72063c7a391552a0a1bac1e08f611dca3d54049841d00ab36c419e9279084e11f40ae404f9d3a3d640138f5b1ca2036c6aa803d00aa013ca3340559aaa16147ac40138026148a027c86710d63fcc3fa80c71e91004e74e804f1eba157c7ac803b0026375c02a8d550a420a8202ac0271eb6036c0fe8f5e80273a740278f5d0abe009c7ad8f590b2e004478f8e5101b631fc24d81d71dca07b402a8f4b0026355401e81051ebe141c03881550fd5015602a831509061dd42ec936b0a42064a027c55f1ca2049c0138f5b1eb2125403180111e3e023c06d803b0ac615846eb8f5700aa13546b082ab038a3b940f6804f021a3d2c18583131ebe3d147998ff7047e45ea027c1ed1ca2049c7ac80111e3e009c7ad804f102641ac40e8ab7034a0c8c3188f6103fe1a342da8f6306560cc47a5830b1e89013e0f68e5101b63d2200ac09300760c8c07b85a91ec60cdc198863f1ea900467af86650021004e29081fa802308340138f5b1ca23d847af80110b2e166c7ac8f63002a004c6aa803d208a1fac40886110dfd004e1068f61004e3d6c00885971eb2163c7ae80130a4500567af803b09f6083c6aa8fa90c22008c0c8808480271cfc7eb40119ebe3d8410680151ec6013c1078d5500263d74008810f1bad004e00a8f631ebe013c1078d55014a004c7aa81e91ec208340138f5b011e00ec02f8f571fae0644104861100363d647a2833300c6202c42882bb05823ccc8468f4a80bf00547b18f5f009e083c6aa8f61004e3d6c27f8f59025e375c30880d8809f00547b180131eaa07a47af80271eb6023c728804f1aaa00f4081904502721fb43f8832906661fe44138f4b019a375c334830b1eba17fc8a18f56809f004c7aa80a500be013c194806e80bf3d840318f5900be21e2027cf61002a3d8c2da80131eaa07a40138f5b011e394401d8805101622243fc8851104603346eb8091009e04d40e281c7017a3b9417b820501ee0cfc8388f4a826b07a40138f5b011e222441180db0c7a01ba066c1e91ca2036c0e68011235618f410f82f71e9611a4066401580263d540f48f5f1ec208340138f5b011e394406d8729066e135c7ab81351bae010c07e81cd0022005409c8d551fae06443088f5900c6125474c920f1606208c31e8f4a8273017409c40159ca204d46eb80fd00263d5419b81e91ebe3d840138f5b011e00546aa805d0a0e42147ac888b10f1005627d81351bae39440e680fd09ae3d5c0098f55066e07a47b0820d004e3d6c047803b00a202140c886111eb2018c40287f9057600548d5413589ae3d5c7af8f61041a00ec09a84fb039635540878f5d0b4e15ec2ed41cb80aa00ec28785071eba3d642bd8512826b004c7aa833703d23d7c0138f5b011e394409a8d5500ba00f40818139a0be411209ac4d71eae3d7c7b0803b0cd23d742d3857b22fd04be27d8f61041a3a4c3088c50814b0424037407580ba1434081905f0b41004e7af8e51025e3d8432980131aaa1484105803b0b4e1d047a282bb05823ccc7a585df021208fc0138f5b1ca200ec37883cb22761d748888dd680273d84105803b0ca6169c3a08f451ebe009c7ad808f1ca2036c08180130a0e083c7ac8f630c220cc49e88e9c8027040c728803d1ec2082c01d86530b4e1d047a28f5f208a1fb43fc80131bae073404f80a519ee0ad47a540138fda203c3f5883d1ca200f4105803b0b4e1d047a280271eb6036c04891430936107403a83fd05ee07147b18db106463d2c16b82d924fe004c8b0410f9ebe13ec2818e930e7e3d6207dd04716f62122008ce51039a004202bc62f0ab9009e2918057004e375a02bcf5f1ca2015c78f81cd01f600447b0810f1dca1904123410f80ae3c7c72881cd03ca004202bcf5f012e394406d810f1aaa) (ReplayFast.packedGroup 6 0x298a100c20113f21cd43aa873c8517012c54542838c42282a076d3f7091203b48954281982a1ee20ffc1ff088d09e684c81f28497281456c8ba11a222d02123c07902b9090e398842a846b0514303420f8b8224d423640d38362034a100c0e301d21d4c39a41fd864a08fc2dc41fb835a12b48a788bb0e2e27843de870a83e7079437381f313c607943e681c903f3187436841278e32049a0f9c6e303c907b6a10898e83cf01e420941e5915227920e6c6db0049072e2369099069e0964961831a8393269445489fe8373187455a419191ca15f20c7c101108d0616003834a801f04540074177823e4f0a0b5c3f9074105764548af480171d4400541558a222892076c24301d9053627d86228297516c09cc2c71f6904d649781a6826300fc3528aa6825f2d6c1ab8a94824f385c25e8673073504667a985e282270024500410fa07e1d842b08696821b098c1ab8307076a07347a0410b999e1062083c293100e0fda081c931214d039e678847516ed03767b68a0a81b729e42038a8881b3271c0a28a70815b3dc457a405b8406215a02acae314b222b458c4035806a29e2029c8a913b2405402a403b84f2285a01cc07915a500c61cf8280805b1a1c35040078f9e00b406e80070e3a374c016805b0a9600e43b58053007600c202dc71d005a001c6e986db0076016c05688690f721e4480240ad805a1b6c003871d1ba600ec37280318e3a00c452d858080b71c746e9805b1fa21912018c71d0ba2296c2a08588800f1b6c003803100731c742a58def0fc20d0438683eb036e1d1c1968ab3124500c601891ee806b27d459040318e3a001c6e9805b0c8229cc8c84007800e152c38e803125b6150c04a802d0f721e4497e842d1bc60b9c55987c1149100c632087b90f3e016a003c71d0f72025438e862f0abe1e3c4328645000e161c2c485cd0baa2acc44b878300360c8c3ae86cf1fb200c46338cad194e31f4652823d09963a52018c031190e2fc46428c6314de4dbc78c4031806200d46bb8bfc806b08f401a883310963a548328c06806b21bc3fc8a6f1e322ffa018cc7918e231bc2cf8536800f1e3c32584270c8a4de4432802d143a00c42e685d50216126c44b87830036008c01c8007046a5244118400791d6001c6308c55189a315ca948c4e800f1d744758035015a328c6568bd518fa3294280817b000d02b60568cc117ba337466b8c8503d205ec047859b08a502b608480d9015a2f4423b8c7081b32f6c66a8ccd197e320c0bd859f011e07a422940ad821202b4672847717cd02b603195290b3e321c640808f01f500d66128c19181a306ca948c0e80631e3c9bc864b037200b450e8427012a1c743ae862f0abe36642c080e101f2044c08880ad0efa05bc01886eb05d600dc247803501b2036c02e8da51826307460b8c1f18361414194808f0b1e07a443b40db97c22f545ec8bdf17ba023c2c7806301f503663f587f310da214429e8ca7208e330a01acc0b179e316462d8c57007a1acc459853c80630bbc01a9286805b1c74016803116121f3c41c89d3171e0dd406c8321063602cc16e801b15661df206cc0310e3a1f3c3dc883913a62e3c584802d01b20b74186892c81b30dd43c88b8f0e3a0c7421580b3083a1df42e68730806300b438e86410a8600c406d80d90f71036e3c883751bc610b421887410166175406d40d986ea00c42a380970e3a09c405cc321292a02e41708036806300b42a385430c82025c38e8031003e0e9c5138de308621d041b482dd01660c8448c87cf10721b9452d402d81b24b044cc86450f1e17d407380b90059039e584871d0b0e101415b8ab281b71c7418e832108760b8452240d987fe01e402d40d3921e10c2066c079155d031e4048b18817b33f400140a7843a512433840a584fa0542038c2dd089a10ba037c16b0262155202fc2830f9e1c743be84650f8901564e4805500e2273402f806e80ab01546c3406f9396015602a86e100dd01c602a84db00df01c44eb86e71396481c03789b080e31b9c6c34055a3d20152037c9cb00be273460289d1001226f492e86d713ad017e25d912116fa4be47b685e50a52193c32289ce80ab1ebc4ec40518bce247a027c0bb057a264a01dc03500460a2a013c10524fe00fc2514015816a0c72009c7191bfd00463e8913e800b001400984d70a2a3d5a002c523009e3d747af86c5009e3d7400a8d551ebe143c0028013093a009c7ad80db0c22064c2ee89f2800b00546aa804f1eba041c013801302de3d8c24e8e51007a004478f80db0076157c7af850f00e21fd443e8aad1e96198c7b081ff0c2216c49f081930f0600141ed404f802600ec8bc803b0026013c6eb85a50abe344c2f080150495013e2bd9178802b004c291851700223c7c01d8051010a061474e8e51024e009c7ad80151eba163c04780db02de0aec1608f631e663d2c195810d0ebe3b7c1e581f503e63d147b08f550b621ea200ac0130a3600547ec80510acd005601380130a3616940088f1f007631fc8bc8fd30e3a1ddc2c4401380223c7c0098015009e1494100404f9eb235542c28e51007a009c7ad8f5901b6053200ac01500223c7c00984fb0402342200acf5d002a041c08680d2802b004478f801301b639440138f5b1eb2519c43587f527a635540c281768027013c0098e511d3a049c0138f5b1eb2))) (q (ReplayFast.packedGroup 6 0x27c434a88c1014a271c38c87110156069c9388259252a0802052c9df00f24b8c029408b8116281436d8a110dca072436791cf034d022e00e89f100f2029436d808a814b029400e89f10dca072438987d714c6037448081b90db61ee463a8a5b19a106e636d8d3081bb00743a289f0814b007419a89f081171d144b0401d814a285c00e8a1101ba022c32e8230811f0ed46bb92aa803b007404740dd803a28640528a170db6271c03c805325ca284200ec0a5142e01e402980dd142206e400e89c712c20d5c0868eb71376060c0f241b981ba0294045401d803a01e467e80dd1422029432e8a16803b0374508801d00f2014c0528a170e4a0c4c1da88b104b2277c4ab81a7053e1174142803081bb01e402980dd037200244dd8221076a096439182868443002467e41b9814a285c00e803b016d03764e380a5142e1b2457e81a6816f37a40e940a58372069c05b8a05014a137450840a5816e28141108a1901ba079405286df138e2d540e441b9837202dc1108a1900f2014c34a8a050daa4e840e4812712c1088636781a701ba079405b8a050442029450891cf046d088605b86db138e01e40298a05142213048d440dd81ba088211bc6e513fd037603c805301ba007405b909912c21c6412c92d113be0a7c7938fdb1ae1088605b8a0501ba284426e81a681bb02dc50286850e2a088412c824509621b6c50c839b046d02de06e89bb016e07cc00e8a0b00f2014c23482d91a31037623480dd0176094412c87ff12b5094605b81f3044301e417440dd816e07cc03c8053044202dc0f9801d00f2014c342909904b2091451d84b114c6037205bc07900a602dc50c86db1422094417289612741094605b8a1911361e348cf40b7816e1c5c00e8a0b04a20ad44e380bb1bbe0d3c97381e0856b33fc219842f085606643ca88fb2425094600e80b700f2230416382e5138e0d5c1808cff04b22584219824505b613242c1421386ae4c3ca2d41b98d92284205bc9bb00f2014c05b8a1125d6271c0c2c1b50a6a28d205bc07900a6051c22f408f8db6286200ec08f10120074508808f056e02dc0f2807900a609444dd81b50f123e42047ca05011e02dc0f2801d1422084c0c28b97137606e411bc6df13fd084e03c8053011e02dc0f2801d142211a43cb8387073e0ec41d789df19fa096415a8eb3105e20343fe8236811f02dc0f2801d142201e42348685030a0e7c0f38835011d061600e8a110f3a2aa205bc07900a6429420a801d142201e40298cfd016e00240c28a17136e21d490b41858012271c1c081850e524c3450c40eda71a1d9205bc01d142202dc4e386db143225647dd40b7803a284441787cf143225640768433056e021200ec07900a6230434a82bb140a022c260860719fa084c00e8259016e2582109c46900f2022c54881b1055a079c4b0821320223cea15dc2bb1012285a15dc69500f2014c375823104a207cc0308259009e2582128c07900a62a440c1890913bd08c603c846913760b6467e808f039e0c4c98f81e68443258484c41d38d92069a076c07900a60a4403c8053071606d44dd408f84660b64173408b940a28449658a168113022c04487ab0f4218e459c86290111022e044808b0f55023638b85450f4e1c22045c7a11265022603c88e7127e023446e808b0112074c118408d84a20aec128808d1256023c5488938811f0944110408d84a208c412880ed11e60944047808d067e269c90a8995001225e4912833c867f09448b58939071223541568995130e22bc31c87a50bce35ba076c0ed04a22544044808d25c648d44ca833d8db626b219cd24505ca0e9c217846100b509463e6879b04a21ee2179c4c10ad908868b5823081db088407682bba456261a128c07911cd08c603c8914844301e4076891504fe45ac49c40ed8f3601e43e888e70f7102de32c85d70a3a286c11040858ec24e5c335406f8e2e16042c580b7061501b660f8c130ebe3092030c3b5003b42640a289e4802f1b94371816d002e01b437286e300c201bc36d837f0fae11a40e2887b003a13445318d0d004901be376844f089a48ec1bf87d708d2047c11881c520f6173c36d836f156613442d29015004a007461e406d89c601b200bc6e3002d007637282bb0562298c749912a802f1b943eb801702da01849334017867205b437180170dca018412886ed0d9e1b6c00e406194c632e200ec20700dd005e91d801d05620014372816d1d260aec371837f022e3e04042802311d6005c21d8a630eda37e479e8f9d1f0601847d3401785761b940b68e93112a045c042802105e6008c7c0801d0dc61b6c01282b106fe155c07688a9067a005c5388a99153e231c25e8e66802f36dc00b814127950cf65338a211a4628e2076ce93112a0dfc23481c5224e03b200ec16d0dca007407183d48673115c37643138626014a19bca5104322d8a199ce2b00e2100a085c07902150cb633083ba86471f446e084510cb2198432f88f9111a26fc39e822d11850c5e4f0855b085d0c5645f8aba862742940f943119c02265a186c037114a534a185c0970a91092e1258a50842b2e340e48ad3167e085452742e9a132014a173ccfd1c710b666df847285af29f45108a7111d2407c54e42cd84fa2e52164ccfd07690b0667e94ff1cd50af642d8182856f1b7c53142b5830633f445842a18daa) (q (ReplayFast.packedGroup 6 0x2249324075811201d2146c0891cd1032604480c881ab022406a42878112557a142c08920990a0e04490c284f302246a8401981120062133c0890fb9096e044880484a30224444423781121f7a118c08920c508860449036817b02f465c418d9a8e063400341f98912092a0a5c5c1264a029439482590295079696980a483ab12fc34841c9838e1b745d841c7806206fe30e8c04832f1f340fc416982d200c403c9015157e2a0425f8eda82d305a480a8b6882d305a40189133082227a43128771121a2d720b4c031097e1a5427d8771081a170c2ec84d11f2d00c601888a902d22ee43738aca82d322a40b48be882f334cc5b541698db20fd45c6412b871605a206ec09d2559015636d8be8806322a40bc80dd006204ac5a2845100aa1f444c48dc10f8a1da4327872910aa2e840c9c5c102c319bc1068765069e230a09bc39f0ed1015622887d1131201e452c80551c3628bc32780070506409a02ac055149a001a095c0dd026e06fc1c583b10fa2051439c8006806303745c68179026e00c400ec12b04b2071c5a2838b07622dac0958259038e2d140ea87190642007405d814714b1007609582590e322dac36f8bb3038e2d140e482c703aa0c8416f825f04ce2e840e592d1242e10e458c812903ca29648048141003a0fe40cb81931286058434641e5811202644c181c5034a207c3ef85c1096e15ba0eac34f1a66296402793111741072638c9157063e0d3c9888d33174202ec52c41c78dbe2ecc45781a70bc613745d0412ba132071c1728b44806303745c68179026e00c409581c7a132495c5a29319163104ae5db812b176626246e18a351742296484c83af24ae2d141c38b1905c20b7498e92cd035a1f6a018c0dd176e04dc0958bb3038e0b1c9a581a700624b2c5d04031976e19dc5418a5915b647e45a28b1908ba0a7c01841c781ba04dc5c6812b176609645db86770daa069c700872b0ec639841a7910d174106e670085fd1b9504ae0448bb713060bdc34a86c9034e4d2c16381b9168a37a498c8b190712495c4588dcb009208fc136812b093247420dcc6c9034e2edc9a582c70e561c8c84c8259037e00240dc8ba0837f2b6c52c41b987660c6a0bcc13701ba1a0436f817917661b547be8bae82f322a454e826324e2055e36a81a6826f037403c8ac915c604dc3d086d515b904de03c80dd0f562b8a06ec6e71349030e06182fd05fe3242061cc6505f6319a05ec0011829022e3d9848b22c501860e2820d049618cc16b809d017900ee6108bcb02f23022010c1bf037a007c18b40078116285c06189c70076157c03c805300c226ec67e8021076a258412d82610e421b7c36481c914c6069c7c88dad2876362c2f58a0b026e12c450c8007159e4ffc73840c380f2014c0308cfd0ef600ec392801d13e2022c50b88c1018628441b88b5306360b1c9c987290e69030e01d855f00f2018467e89bb0042014c45e86950112181c1da81b5092601343c48241071e3e4430e885c807701e40308cfd0042022c00e89f1007609fc189406181ba286403c80530116030c0c1801d13e21c6c4b0806081bb030c0458a17030626dc0f9807900a6485c0cc80dd041a076a06ec07900a6022c50b80c3030607cc4db9217004214a40cc8da3141618c49a581a7018b0a8433640c3803a27c401085290116030c004803b105e205416380dd03ca06c435f89128187030c05d80210a5247ac258808b1a49030e0618a1914220bdc00e80210a52022c50b807900a628144ac803b0982031406e8ac703c90376010852900f2280c02940c58cee071429482c70de2034c0f982d10d3615bc13390750ec9030e508801d13e20de401085290116285c9658a050176256c0ab91ea80430084163808b142e030c50c86db01b9030e01082c70116285c90a934b03a62842010c01d13e20084061825911de03145088371221a0c64502895901323aa2062c01d13e2205401040c38042030c00e881513e1030e00e89f1004228441b8808b142e01e40298dc3140a0ed46ef8cfc8043022c50b807900a6271c01080c5136e0bf406140c58116285c03c80c512c21be433d81d2818b01e402980c504f1037690a8a108043271c0458a170042096406e89b70609037612c80c5811601e402980c383060b22010c07900a6271c0458a17003a27c40108183136e030c8b48ad71421030e00e89f1140a487450c871b05e62842010c9c7011601e467e80bd0042037406180c503aa038c01185571c960be472f40dd80f233f400e89f1037215e406e918912c1008603c80bd138e00840dc85790aee0c140458a1700f238cc4b041b980f233f472589610dbe298c73a402180f233f404580c3018a0384071802100460bbc2ab8e5681bb01e41da805281570e2c96280a58b820914258888f051a1d82045c08b14221c543ce801d1ff627c2045c01d13e201e402986950fa2029405589df0116079422883e912c2495a045c0ab13be02944dd801d13e21f440458a1901ba1d3c3d687c50866071c0dc8a04838f037400e89f10fa21d3c3e2843300f2014c96182d28373193c03c80530b8219bc85281c722e503760d3807900a600744f888c1288249c44e382591a2e080405984dd140902ae00e89f100f2014ca6881a7288225c44e340a5803a27c446082b3003a27c43e888c1014a1d2410040a5803a) (ReplayFast.packedGroup 6 0x3460c0879d0f361e7c235907123ce071430f80830113098c56240758f3602043ce86e90abe146427d812f02062f6c5e78bd917ba2f4408493f5065207a4068806309222f242ba8bdf0b2e2adc044825b0442420442f886f2946131454d8538801f04bc3ce879b0dd2146412a8075001d09ce6378c6b189a07a48238181051a1d82067cc7517c6331c66d8c5d020a0ca40f4807305061fcc2cf859710a233bc670908d1daa326a03ac00118ea2f8c6638c5d065211ac06790cb02f62d6460181c505ee423a007c103181a306460d8c1718162f2c610832903d211ac0c0807516b242442cb82f705fe071460e800f000509560408cab0002304a081c10317b601345e84225841a193c2db866e81a31e6c3ce86e909f602043db809905fe3c646bb83210ff61fbc46b80d117c507363ce879b0a3e1ba2097c2b90179043e193829528a5040e020803f18d902de7918c1681030afc05e406b996e141465940398cee043a012c9a5115200e4012808117060734565806b016e2cfc84c825906b202ac1e68b9d170607345658b8d1b5e4e0c6f484b11aa6069a05bc1cd1596040c527806b010223545ce80b7020620d452740b79b5e02da035ca95010201ac5ad81cd05762b2a040c1cd1596040c527806b16b625a40408b3f004a002454a812f19fe3d04219820d03c2076c7598099035a48d418382c704b2530414b4081804a1b240818a4f004a002454a81cd159601ac5ad81a7044a2e7484c825901023d02112c103149e00940048a95039a0f74565408180d6105411289730206293c0128009152a1c843ce81cd15962d6c4b48685048a23fc3cc8fbb0bca19a4040422580d607345658103149e00940048a9519fe2d6a081cadb039a2b2c0e28b3f004a08945878255152a4c7422e9319114e2e7408182c7028e238a081c79d0e521cac3e581a70d06040a12ac06b16b6073437d8aca844b07340358acb16b6089437d8a94844b00941c4872300d62d6c0e68acb04320ebc12c847502a20d3c5ce86c9044a0c6a035c255149e01ac569814704e6429459f427380d62b4c573840084ab00940e68acb00d62b4c12a82731739095612a8b3f0dd6060c004827b04aa09fc59f427b8dd6095459f8b8d1b5e179c4404255839a2b2c12a8a95004a09ec5ce81d387ba074a13dc06b15a600940e68acb04e72bcc58781e515ae2e0a12ac06b15a60734565909904aa09645ce804f1a2e2e0c1ac8099014a06842b74255839a2b2c012824b8d922054112c94f034d085607f82ff06b9065e10a8695044a009412584bf00f2048c45a81970dc6498c50a424b8d2a009425f8079024622a447b88cf0c11089610a88a90dce299c11288a9081611545a7807915b6048a112c079024622a437388f714ce0854003869904c62a8c4b888ad164d085603c8123115208545ba8a6711ee08641128249a3f22c9a112c079024622a48528679263e2d3a10ac6950dce06fc01241fb855e32e20fcc095012e46d20a1c0b10e2e0c2c2c385d30dd100de38b81ad012607ec175842905a200da02dc2e50e3204dc18f8e7b06e609ec02d8a7b012e0ce202dc2e50e3204dc18f827b1cf60dcc049805a826f024405780b50672016e0d681a900b5023638a86850f3a4c64175931d035a0e7c9668d210d12291c04680f701624d5c0f0410b8e2e1d4c12a410785ae286a063c3690e3e4e9c51b40c580564cf2043c6750cf62efa040d099256e180202cc0c7164d00ae2288273005608b4114845111f21f446e087c5111a07fa015d0151152114400b820d0fa201e4010922d1b82193c0158cfd06f620ac37280c505a500ae6e080170fa211448d188f90d260b5c01094eb202a22a411583f1026e1da402c801b00561e4403887d303ae0bb457b8952802f005c3698017010e08b44548081000d021e3e8874f0f8a11e42288dc90f5a1a2c0a1810714b9020600b87d10e9e1f142288dc90d261eb40a1857f0a76193ca68820d115201e4040822b03f201e40b6820d010e241412540878a7622dc10a40818e9e37241004017802e1034454840b000e11e404383f3041a1f4403c82010792468c91687c704561ca43278081021607e411288b1162908964548193042b2ca44568a6883f30574a2c8ad8821722a403c8cfc810301e4106824b000e188467e8a8516a229a480f8bb880c3363c51640178fa22c94085901500f208544548007002e1ba40d38c43010212c41889015042a0a2c22a8201045622a43e88079058233f460a80ef00c1020614581f9012e3f6c040820083f3115410688a900f20894100822b022207e2112c09115e108563e89255045a042c4548079040217e448b89971a9e4e8208bcb4b04c62aea085cc3f02160894116873482171b7c36e8af30db61a1438a879d11521f4403c800705b2038406f837d022e08ac088811f06b20f3c83f810b068e0a3c12284fd0d5e08541249484851f1a7c16294fd051d0b6661f820085af1f1c2da87c485a71f444468b1c85a312846f842c98fa21f141c189b284e71f4491642498f3a01e41de85af0aae38bc73c87150e9e2aa41398249286d068e02581a285770d5c3ae87e30ecd017e3bc876d00bd0ade0cc8678856b10cc4ae42a18036308a0ded23506da3d02010c7d11b822aac228827f0306223433081bd1316008207dc7291301022604480fa853f))))) (q (q (q (ReplayFast.packedGroup 6 0x4a403a8c7b06360be406c4075868a3b540ff8c87191a07c430640658f361e7c032400381020dac03987f310a21fac02e879b0f3e0c9c03a800317de303403281110122415c40d81c503ae30e409480d518ca0d1476a81ff18e231dc0f88d3681ab1e6c81c919b078231ac23c81e680070c9c040836b00ba1e6c09883c103ce30a4234847906ba0bdc17c80030456088c06a80ff1152001c0bf8c9a81ff0d1410182f081ab305c60880d50541000e3cd87b70f3e138c0018c11022218cc76a8d9680eb0c9c03987f310a21fb43fc879b00ea04c410a83c108d2079a03ac79d0f361e7c6068075038a38a470a8cfc80eb026404f818f00ea3b5463840058102003c075836b00fa009412a801d0f3a1e6c3cf815d023e043c16286d5000a0c9c07f80811d86314c0b9879b16ee27bc5b886272041043e08f879b0f3e0574040800f01d60dac03e8255003a0494193810f08d20fcc1b08afb109a1fbc8eb8073007a4ac2087c255001e007403e80eb023e04943cd810f22c60f04098818102e607364548b7683030ae4626417391521e6c10d8006821f020400780eb06d6095400e807d023e0494193816d00ee1fcc428835f05ee1e6c3cf879d021d0496040836b1912313c09280730fe621448238667190232343e08c8f065616548e382110505049601e8c0e823f0834040800f01d60dac03e802504aa007408f86d5024a053403988990fe60ca4428846f06c5053601e803f181904963ce879b0f3e0bdc092810f91522f0497f810e824b1e6c3cf815d0f3a318c1318bc11efa2eea08fc2b9023d043e3cd879f02ba1e745e08125029a4b8c087414d807a3bea092c79d0f3649c45e0411f8f361e7c0ae8081001e03ac1b5807d04aa00743ce82c5000a0c9c08f80ff82da01dc3f9885106be0bdc4548bc101fe08ec9719530823f1ecc3db8281115230b2084c8a90879036645480d881d72f8c06bc001179501f612a801d001e1e743cd84fb00fa2f845e980d717b603ac5e886e9047a1a8c5e68ce310762f24435920310622f745ef8591024903ae03e8c4081af003c03e8be10a122f8a03ec00f00fa035c12b8ce681af003c03e84fb01ae0ae465b40d78f3a1e6c00786e90d46035c66c801d191209546398beb19c620ec600886b106233ac66f40d78f3a1344007801d191209543db849d2406296c6698c0118e61a8c671407d89f6095400e879d0a16141403e8c83190a13449018d1302de157c5f88c63191e0cac3af8d7680fb1414285807d057232c46898cb280fb095428784fb0f3a1e6c3748c750d461414287850b09f62fac41987f919a21e74268855f1e32336c9018c0280d722a40034063803a003c0408be1191232a4639836b07b22faa00ec00f003a0abc65b401d855e0aa4040800f00c60dac035879d0f661e6c37484fb003a3edc06b8ca118d2324c07591d7004e0c9465e87eb0fe61bac1a4883d10a21d6c9c781fd00fa03cc8a340d781020aa40358063001e0dac00e8fb718d2328417c8c92803b22a43ce879b003a1ba2044c79d0f361e7c044401d8f36069c634808119420a6414d84fb0f3a1e7c06b8109003a0d5c044c08916dd042604087b3107d00760408ca10ebe32f43cd81a709f631a48eb87f310a21fb43fc87eb10da204401f879d003a01f40a68a9f0212047c5fb84dd1e3104263e081091976164c141411f810232843c887b307c632bc16b87c708d6082408f414d98d200fc0408ca10f661edc190831b1daa32d42c7828703c6042465782d708d6047e3468c5282130f7c3e08c2b03ea32ea00ec08119421d7c65e87910f361e7c3c78329064a0d4c6578c9315122b141ef845d0f823b5461583e1166232ec3228cb50dd60074852817314523db206bd1d70fea21f401f879d0f361e7c0ae8bc104c6226406b84dd0b9103fe3cd879d17821edc3cf9489128232c42c5882c80d7018c00786bb00d503ae01f879b0f3e1d7c0ae832b0f3a226413188a9178101ae36a82af00d60092067c5ff2149030e63c8c6b0f8231da03ac08101862fd45f782f917e5003e03a84fb001e04bc07f8c750a3e146466880cf03f6322a067ccdb0f1e03ac0678cee8207047c3d440ff80ea1464097800f00ea147c07f800102060abc05e41039836303460c8c0f296a309207fc78f019f1f043094075825e1e743cd80250dd21a8c0678be317a203fc5ed84ff00ea2f7207fcbd117c602043ce87b709a215ec1908f34819f04bc94b879d0f3604bc37486a3019e01d635d85a500e9033e01280810f3a040c08480fe80c70abc5eb400f801e1b54067800f0d4604bc040879d004a040c0318be301ff32ac66d850119a213442bd8c031972338c1578c8a80c7009409780810f3a04245ea8bd917ba0ca403184ff17b613442b8857b0abe2f7c5e48597008a03fc17f908703d207dc5e78fe117c9042601280810f3a1e6c3db850d0a0e332c65284d10af6157c1908bfd05fe0a8c0b6814c82072f44637850718e9033e00786b7019d03466078ce30005033e3d987c480eb02042f085d916a6045479a8cab1916338c601400f801e1e743cd878f28121ba2007c12f039a040c2db879d0f361ba427d8519044a0954067800f00ea041403987ed0fe61fe44288273020a157c04087b309163c6408480d118aa315c5f6857508ee3162084ccbf19822fe42ba84771985) (q (ReplayFast.packedGroup 6 0xc36481a704fa1c8c395805d925e0b1c6e3831a800701e45718a9d00062d1436d8bb900aa2e840e980ab176d000e02a800300560bd2001c00303062a7436d8bb916d601540a58ba080ab00c40238bb90b8618740018c051766002456b8a9d16d633fc9928a3f0cd5011e000919e808316fc012403d81820092013c4bf0049000e01386e30005009e0138079007a2afc51e8b4316d500f600186db115201e45718a59004e000c3ae8bb302f2405c19481471482023a001c07900062b8452b81c916862ee2001c003004e00c4314803d16d5000e0208031000618a452c40038006010601885c304321d9c1e8846e807b05a401e403fa4ba0092001c1c7000500f636e8b64807700047e34027a02a22a401d8971004d00ee013803b1772112c01d8bb9168a00f436d8bb2807b2a7403c88a115c500ee018802701f63f2a013c8a9202a01e40138ae2805f1b7c012402794b247e458c400fa39e0152002c6db1771000e36e8a528003000416180bc8003000437280028003003c012802f0a0e001400180810f661edc3c7803b0c2e00043be816f04ad0006007879b0f1e0014012802f0a0e00ec30b80010f3a240c3cf91f314c600f40bb859d032a045477d80271d8100f60078025005e1e3c00285070076185c2d380010a1a020460c8c130af64594689946f0d46034494b403b8002184460d402f81ae003a013c0810f6e428a007cbe3000a02043ce8027005e32ac66884d124061274308855f1806296c6188c21001e31d2017c0811956009c00186cb000a009c012850b19ce000c3088c310eda33bc19580410eba00bc2348ced02e200ea017c005004e00942858ce7000600bc3b68cef19c2166c24984b10f6e1624082861118620cac0208cb905720abc63a8c8b046208f462e812d226e075c624402f804a1e743cd87af0fa9009e012879d005e1344013402f99b61e743db802f004a141467380030eda33bc2ea80050b4e1e443d9879b11520b2402f87c50e621c043678c8b0d52069a013c35507d9001600180050eda21ca007c2ff01e10016007800517c5003e0028ce70006015404080030f661edc3be80050f1e142c0078cd0803b22a40d04005800a000c5f087b301021edc3be878f0dca009412b800f82de184a002c0050cc62f92002c0030a1e0152001c78f017a000c01381870c2a02f40018027030e05b40028081001e03ac1b58255003a00f40008ce7191630c43af8cef1e461f04663403d81020dac607806d18121f0405b402780fa03ac040800f06d6000c0b680770fe6214405e840b07f2001412a801d004e00fc01e80470ebe01741ae83270652323c64087c118bd01764548088808f007403e80bd00060fe4205800f004e00fc01e8081025e03ac1b5816d00ee1fcc42882551912018c193813106ba1e943d58088807f01f4040801d025e009c001800f01d60dac0b680770fda1fa43f5800500ba09541ab8047007e322409888b11a6900fe12a8005001e01f400180eb01020dac0b6807700ba1fac1a9803f0b760844128403f8f3601f40128081003a04bc36a800f0006095400280eb06d605b403b87ed0fd2009c02e87eb008e00fc03988a9034e313c032813080e70d5c135826d04820ec2023c353189a31cc235875f0192030a01ec79b0f3e22a456292b11601009e05e82b9001e01f4012800301d602041b5816d00ee1fac43680bd08160fe40028255003a1e743cd86d5007a22a40d38027189e313409880471aae0196007807d0006001412a87a50ebe03ac040836b02da01dc3f588610cea38044ea86aa808f1d7c6308c4d01021edc17b831b0a7e0b1c76a86750dea31645148696804f22a43cd81a70ebe02041b5816d00ee1fac43687b70f3e019401393bd286a0d5c2358aed008e0c6a032c8a90ebe1e6c3cf81a7004e4ef4a1a835715da02043db831b06860b1c33a878f0dea065c17284670416081c30a40478f6633241a28ed5271e330c3758a291c01009e040836b02da01dc3f581c503b6432c01392790cd2331a013c75f004e323c6408c7b0f82011c64640278f36069c3af883d00ba0c9c0648065004e030a032c0651929009e098802705f207f429f83910371019664f87c1193900f603e8081003a03ac007836b000605b403b87ed0fd21fac82b881b107a02f420583f9000a09546448c5b18e622a401e81c503b6432c66292791932531c3b0403d98e602043cd87b70f3e4ef41ab846b15da34d4662831b24f2311c0e59114800702f4002800f01d601f412a801d0f36000c03a82b9007a024462d403d81020dac01e80730fd601743cd879f0ebe03546278c4d064e04c41e0808b09c61ae4032817100d503563cd809182f601aa03ac0bd0572000c05e8005001e03ac03e8255003a303c60f808106d60174193806d181630348eb81310fd60f04064808b0f82308a032cc27186a03243e08c328007003c0018c1f04aa003c00e800319120c9c05e808101d60dac03e879b0f3e00f403987eb0fe60ae440d885118e6018c09883c10f4a079c271846908f2071410a8cc518020f0c0eb8c47025207bc13c81a50cfa17b43c5400380fa009436a8255000a1d7c05e8081001e03ac03e801d05720534001806d000233ba001c08106d601cc3f687f90fd6206c0018c0f18c602043cd87b70f3e227403281c522062fc408881d71876) (ReplayFast.packedGroup 6 0xaf498c931d28e601440d481ad0fb6240a043c07915d6012c018cb6f14c2020c0a38073153e00c406b8bc08063298403c8aeb028e012c0188bbf2486043c4814073a6164aaa038c003009601e45758b4b00e229840418d1880e32d2c03c8aeb009e044403880030096179c7b4864f00e6130c8d6407387920224805816b04d101c65a5807915d62efc0278a9f02221f3c09586cf010e069a025c07100e6012c0884071817a2d2c0398a9f00962f04234807915d62e940388bbf025e298404e921d1d7a14a412781991b4501c60398071132e13da05ec07301a201c420580c480e701cc040c0c9005700ac35e407380f22bac5a5838b00e601540da8a6080e72d2c0398a6100f22b6c57540738006012c5e0807915d61f444cb803b174a17040398bbf0be6093c0d3856b0132110c8e6809b1f26193c508819913f208b40ee40738fa203ba038c07114c211a409780b701862d2a038c079000e2bac0a08071115a2c82038c07915d62b9c094404b80e2012c4668191066a03c2038c3790e3e265c025853b0e8a005c76894770c36045415c813280972efc23486eb132e25141ea80e101be01c45a5804b061e04bc063905502cd01c622a80210572094a025c07915d62984375804b0006067475e8081153d012e4cb83d501be251403c80550bde196413f804b12da02f46d180ff1a71015603885d700aa2dbc03c8aeb132e20d432c904f23de2d2c0cc80c30522426490b843304b20b1c91687cb292a16bc50d407180aa2dbc03c8aeb106a19645a5829108664a6c027811080ab01c40398055022101c602a80c3169606c4096822903b50156064807915d62e9403885ef00aa2d2c0d8923d26f20ab41998a7480ab08a40408bc106e2102c2428ae50866427c02a819901320f9432540718bde001c5758145025206c491e937900e238ac1498eb2829b2e943178bbf049e3f140c5856a81870534061812c829b10544cb8469029a04bc09681698fa2102c7c48b0507ae116c22c82031d5905364cb82b281872a7c0e28b6f029a3874575838b21320fe406183ef08d905365b78b2100f22bac0a5cf37213104be0978b6e826b10cc9e6412f8fa201943938963025b04b450840c396de10d4590843314c22a7c09787cf17823d0410680c2825f2a7c5d28b6f086610543e28729026a04bc5e04135879240b45df86f7026904be1ab820e82232a7c03c8aeb178204b45088997025e29840938b4b07160ebc0a58b6f19fe3d0479b8433041a2c841fc80c397822a7c5b78357024e2d2c06181e103b6000c04c819903860c0c80d93f90dee193c088414b8452102c56a895c825f01e457581c5028e04bc04180d10fa22d2c6c08003101219645df86f700d104be03c8aeb028e2a7c5e081cf033204bc0688b4b026f3604098d04f000504be37d8b6e825b01e45158aea825342945a54127816e060a068c07915d62b9c59087d101224812061d04f05ee01e420a8aeb132e06640d78ebd242e2efc1638125174a4b841a08376816f016c54f80c30fa2370422883350f8a02dc3278bc10e52064c5d240c3906a000c03c8aeb01862f042cc8f691d8e011c389874301a2520c59086cf0e12069c2f3867325ed030e5b780c319fe10cc7a0842f041a0b1c4e140c396de01e4575819901862e942e081251696049c16382e5037a2a7a093c07915d64c64590925704b2049c54f8cff264a10cc49a872908561ed46854127826e0cea092c5c10dd6426490b90a5213e012419789350f6a44b416382fd264a15ac3948d3a818700c40cc8b6f00f22bac0618b4b2132013c67d8035153e3d0410d83b91421030e4cb81ad024a2a7c7a08cff041a10cc9708583117612bc2f880c30959049603c812715d504463e5872916de01e40188aeb26562e940888125024f24244538b20824b1f2c4cb81a9040602c45b78a9f1e8208340f0411183861852018cb6f00f22bac53080830df62a7c0888031023f19642f782b70c8d00c6530807915d6051c001803105ca3dac914842f0f2e09ba088ca61256a2dba087c07915d628ac508810f29f62c82087c6eb16de01e45758389021e06d4530890903061ac2087cba50b8205d40ab41058312149c012404fa1320964027400180020b4201bc001006d03fe00083bc81f7000425340ef800203ba078c0011bc903ae0008e6481af00045bf40d580021022068c00108310326000889e8187000477e40c18002295205ec001037502de000914e8123000443d408f80024532045c0010c85022600094a881030004a2a407d80024efa03bc001266501d6000934280e7000497d406d80023fea032c0010f71018e000879880632984041901f1695000e00186dd00c600c40e38b6480c74054001405f89fa009202ac1dd083e0c72018c0311196000a018c1c700620154503403180061f349cf803080ab1b74001c8a9000500163fc825a8007001402a8ba100062ecc260805f004a000c5d98e0102ad017e031800317662ee402a8ba1097a017c70f8127176d018e12c805f0e3e0dd4190809900aa2e840018bb3097a4f02002c005163201e492b8ae2800b01e45719099168a017c0028003176601546e18ba080bf01e457180551742000c5d98a9d04c60ebc3c384c10d3500164538bb68007000c3918055174200145db86850dbe3a0c36d802509620e6c5dc4005800a))) (q (ReplayFast.packedGroup 6 0xe608c800f01a600c401c8173000e000c0ae85c102124e0a01cc03902e620d403f8cf5253200920dfc21928b100e6007815d02e6046400380d3007200c2069c1d70e4605cc007815d0232001c13e85c1005e000c6f4934b0a520b1c069831f00fe02640e9402f896a00ba08cc1bf02321ca40e3c173001e4cac0ae41bf831e22bc0d381130bc63d4c0184119915e069c6ce803102320424700413d8b6e442a022c6d5034d00660df8045003202f640480028033057405e81a70392179c0a6804502ba49c4700826504ba12c425c801923d253ec70581408033179c0a6862f0dd6157c0c58dad044201fc0e38837027a484c32889910031088638b818b031e24743e486510402054c7dd862b0b6e171c2c0848d268106fe36a815d017b009405e925d02a502f6012815d0fa247cc3684045829a001c1108729008a1f447e587c5028210cc6d5404584420574003872f0e5a0bdc0df814d0abe062c0a9835706020c0c0228cff0df63d0421c821d0179088617b81bf000e05740a68221261a054a110c7d1272600c449781a700d21b1c327802523e640aa10ac9810049083e2e0817284171b2401842098e9e004201cc1a70e5600e20e9ccf51d52074a0e4c6df0061035e06b8170827322c40bc40d782c24acc74f84330391011e131930d0e5204e4a76400f8dc6011c06b86db006201e436781a7001e05cca208176801f1b6c01886cf001e069a103d1cf004906ce11981b31c5238fa07dc0fb09f1036606c932f0c1107fe1c58389023d06368f0818c83fb05cc131817683f716f401241f7874e18b20e4c1c908de05c20fac46f02a506de5158172835f06bc00140b9836e1c941388a1b017107c636d81e3a74600c20ebc6c9034d074e0178030809722a40254031915200c202cc8a900b1045e454811680c322a403041cf9152092a0c6c8a9031907264548336838f22a418a4035915200d206dc8a901b502b645480ac81cf22a407341c391520d42014c8a90051069e45481a6837f22a49f141bd91524bfa0ddc8a911d106e64548e3a834b22a41ac41a3915220b20d0c8a91d2d065e4548cf0832b22a414e419391524ef20c8c8a912f5063e4548916831722a448841899152249a0c3c8a911b1060645488de82ff22a44d7417b91522cc20bcc8a9162905de4548a9882e722a456c417191522d8a0b7c8a91759059e454897482c322a4528415b915229a20abc8a91441054e4548ac4829b22a455d414191522ac2099c8a9160104be4548aa4825b22a4544412991522d02093c8a914f904964548b50823f22a457c4115915224ea088c8a9126d03fe4548a7881bf22a452140dd915228e2063c8a914e101fe4548a2c804322a451940079152031c5ba807f169e008445480c716ea1f4441788a9000e065c01840c7915201e409180c701ba11741cf842d0332001c53382190cf1037645480790246001c1248a6681a322a41c493870061031e4548b4f00f2048c0038a670432346433c80b590ea000a03fc8a900f2048c0038adb14cd001e45480b516ea01e4091807f01a20d9c06e8a2b0062001ca7d80c6816b22a405a8bab0fa2037c07f8bc70b82043e1cb8b05069e36d451240ff92c6037e45480b500f2048c003809b0346000a05ac8a90fa201fc5a7807902462b5c01d8aa3114200c203fc8a9016a01fc0488bab178e170406f8b7508a237043e280e18c9e1ca40b040df915201fc03c8123106a000c05a818301c2179c391809117562f1c2e089a301be24d459388b124ae11bc107813f02920964108821d069e0d4c19086c90132069c90e92f70cfe14ba03fc8a9016a02445d588350006060c03c812313521b6c01884c10bce28ac7bc8601000e233c4cd894500fd02d64548835030601e409189a90f9e1f445e380e116ea03740048b2717560e242e083af04b202d41068a850dbe233a05ac1e10f62026405a856f11a63532070c8a9006222a400180790246037c59385e7018e17140ab40dd81ba000c06f80e081bb22a45488b4f01ba10cc07f8aa30db62f1c01fc6df007d03fe45480090db62eac5e385c10cb250843e540e18db622a431780e100122eac17b8b4f01ba10dc34a807902460e2c5e383af214a0124078912d242d03c60cc81df03b60264106921d0c625162070c8a9169e03742198aa30db62f1c1ab84f31e82001c10683f903b6070c1f382b10319037e4548079024628ac490800681bb105403c812301a322a41488b4e818f2e14012402d8e42132401640c58cb2000a061c98d000502f600280a080df3ef4037408b80c63a1c0a993d902a60b9404540b78c92000a04ec24d07f205ac45540898a52021e322800281070d4ca284071846e210202ac1bf0049014625d802480972bb49f1814702b623da018c12d009601e4575803100e22f040288ba5009601540018083169602dc5df84b5021e0092041c04b00a22e94038807915d62dbc02a80031782179c2e0814d024a06640ed81df041a026454280cf0add01c60388a6100aa000c2f387cf00a22e940418bbf049e12d47e780250c9e1b343e187291109020e0388a6100aa014403c8aeb016e0f247b48b4b08664b0c305407181ae01e45758051174a012c5b780dd153d0146028804b00aa020c5308079023e2baa028c04b00f22bac5b78997000601c404380b7024e1f9448484331642) (q (ReplayFast.packedGroup 6 0x35c429480bb0bce18d4327800b1006108c075400b800602ec2f380790306003c3648d710a52373ca738077001618ec0cc82eb0e9e0824345801f114a01ec2c192cd00c61cc467c82271f85007e00f800b0c6a18ec32781991006076c081806e80ef00c429486d5034a00740e0869c80bb069c3d2800f00f205741ab818b006235bc70092710c6a11d498683950726124c026859b043a0844399828480b7003c0018d21263a055403c818326320bac0cc839f259a117402d8a5f0e521c0c10180770bca017431d808d01820e6436f80a900d6298c2ec81a5036e38143b08565046a0572046c00308ba016c52f818300ba200c018807908ba0e6403581b70982069c700803080bb34841cf92cd04064c643829473011a02c400085870b1223f44d580be80b74c740aa819926c9000e001931d0332055498c82c7012e1ca49b28a5e8007000c02d805d0cba00c2001c00308a210cc02e805b00f200440078081017705540984081806202040bc83890bce372c0d386d5003a02be0fc8f6c810314c400a81cd00af130444740158a6240fc00a83c5034611bc3328f6c802b1cac44781a70daa0efa001c081000623e419680c30f95000e00a82e105ba23e402d86eb015e1c9405d895b0006041c065865f00ae1cf2083c0bb0e4a0b8447c91d9159a10a4000897e80af15fc0a785870066015a065cb670176077c0d489e70f95000e39282e105ba23e40aa842d23b213941d3814f05c6000a057c01505ba0b1c47c805b00f2004402e803101861f2c3e2873d018a1ed4057832104b2495c90a853102f1030e02e803100b619dc9c28014812f0174018939300b5005647c805d0062016c37581f7085e06640aa80c31bbe032c3da9495002a0c7412c8271015e0aac08387cb012e340425889db09da0072083c7bb020e0d3439e4107854a0a9c0c640cba6ca1f1a061c42f035223e406187b5020d030e007834f085e05540d488f900ba00c402d836514360dcc39e87cb0eb216bc06581a71c6a08f44ab816e80b7016c00340038186000c09e830c812f16bc0e9405d8e4601b446a809700ba057c13e81cf073e4af498c8a5f259a0b1c11881a70ffa1d62118c729125e001a0e7c8d500f21b6c0038011012e09f402e80090d92069c1188531039d08c636481a7001208c46f4816e84631b240d38723128e0b1c464831b069e08ea0b1c5d902c5073e0bc838926cd058e0d281cf1f3d057e39182cc80bb075c32788d5000e0f1446a80070db600240b7872b00b9025e0aa882f012e058c0af87bf11f210bc16e80f7015e077a04bc1550462030c00180970f2612ac119423d8e7a232411dc7290e564c540e6405d80121b6c391816f0d9209f402e81a684671c8c18682771f7a1a82118c155016d03a6310924281c703cc07180e909cd08b62988006845700846f5811e845322c401041f591622bea022c04509e901060ae804102e5073e7d286311e1107062b481fc81cf0d3c1ba837101cd06fe2d184de83371b1c018417d8276021a091c1cf016d02b602180c700fe08640078f4102b901f670081a6808707d4091807d0276010c0cc8002808707d40a9804300fe0044056812300fa04ec90c8099202e34cc1148433069e066c3e58e79108501f60a98011029a01fc0ce817d19f647b40e081411fce01f2091c00f02ba010c0b9807f03ea054c32781be815b01fc0218173024602b411680c5045508b6008814d033a3e4a115c011001e057402181730d9200c409d82290a520424447422998960742056c00f02ba010c0b981a7015a4caa0fac04303ea05cc007815d018a08964278a2483eb00440a6807f033a1f44021817301de0f1a021c0c9008604c40bec153001e0574008814d00fe437c0ce921919f602640a084e329f60fe40be8d0504423c22021c55f019200440a6800f02ba01fc8f6819905ee062c0a9894b0432486402181f51a66020c21c835b210e16ec337864f0ca204ec30a40258a0e0092111c4b3004908862e1802483f3187401241d38c5e15620e0c62f0381000e323800283a3193400141cf8a96000a0d8c551000506ae0d580028337154c00141638cae000a0afc65b000505560d88002827b17d4001413b8bde000a08cc6dd039d042e07a810a822730fc08940d38e4204ea05fc82909a102e6007815480f707e437e40458d2a0f4a01cc06b23d225ba008c18f0072004401d865923de396c82792c10a8e02e2008c0390232003c0ae818f002247cc8f4804500f650b471a84c7099a172c2e9896b114a118c1214045800600448f491f30bce003c0ae8119000e105417b818b00fe0c8c0a98219017e18dc31a866f0332066c29985c7263a0504022934b1b9611d41c98844817f00e4001800f02ba046400891e9064601fc0a9821923e6001c0c7864f0cc601ec069863103a2026405f84f101c305d40d340bf8c32184c0af816325761e5c2f88431061a0b7426680be81a7484c6f48199034e1b1c278861300621e5c518921480f7001c2948de90089004600185e70072003c0ae8119031e034c03f80110b6e170c01280e102a64a7430086030c9e12c4271813d0a52400490985270c32184c0cc807b02be12ac18640e19b820c8c327902700d5004603f800f02ba47940a9801101c23702069c0390232001c004803101761c94069858d0ce1034e2db8adf0b15) (ReplayFast.packedGroup 6 0x22c36f803104be53ec57d81a11f7253746e680150bed022e0018079001e05741c59387039101de003853100060b3c2208fc90f0a1ca44c28a24802301e4007808b02a5000e0018029002101cea208030806701e403d40118006003c03c81250252053409380110066037403b81e2806701e40a680110066026c035403380e604543e881290022102c7c48b050e92116c01987c280ef01dc116931680e7000c0078125024e05ec989812880270e1c86e40118252000c0938079029a003c09285c1002207fc08f83af022e079400381d70e564d2c17c87648023003c09285c1022a0acc0bd8cff264a10cc00840038026000c094800f000e04942e080e1000e1b2496580308057026420740038056000a036c00f03e9004639480c50f95000e0018011253e02b2017c19b034d004609d80ae800701e40088003000e00bc29880bf01ae01b2017c00300f200440398031233a00bc0364073801e1a5481f92150e520b1c98c8081086610ac21787cb074e0814a56406d817e04e2009c0130e32000403c801100da01ca009c00f002604a4092871900b6072402bc4c109ba223c6ba81a68027015c34286df0d923a0c0099165015b04ec062861280af00c4056812900ae13740d340578e3200c40568129001e04946b8852900ad02b638c800100e701e4453801100624e8412c8f8b069e039c03988b1262205e2039d311017d004e0d88012801b00340018182804b00947954029815a003c060802915f602ec0dc88b08053030405d83ab00e606ec0f8802880e7030405d800f01aa04bc0ad81cd032e01ca060c0bb07560304490806b09c603a2060c0c1018603fc01086fb0265030e05d80c301760e2406081b501be0d5c1c4846d270e10cc01886df019707e41108084818706ec45840c1818202ec45883b524864d2436f8034818302ec1d5830909c502fe0a38160817701e403d80bb041a0bd205dc07b08aa3704327866d081647a2058c221025d02be0628086815b00340c1407d80621b5403e40a99c3e00c2052c1af0745025e3e887c30eae27e2045c01902e6057498980c68033031c20a80188073003c0628041015a00e40458141012b04ec91f408fa3e601443004017801e057438c80f1242614a46b881a709ba00c436f91f3002d022e098819902aa33ec0a6400d801a1c54000407b815a054a03bc0a504b24c5c07292d680eb3d04093931f0cf101be0a380dc80db1a140458b1102a10196035800f00f2026c0a980410071016e02880ae80671ca43ac8203034e2324003401780a23db2006c01700f2000c0c180010e26016c005800d006600c2031c2590062017693881a680b7003c03c80030062069c33a800b00b606f40d1869a80b7005c0d3800b00620034a208153262605ca020c20f02b9005e0058079008201ac001818300b6018c8f4801700b9018e03c804100d6018c02dc0310212051402d406380623b6c006405d83b63db40aa405b801a00c477d81088083000c0c188b909ed00ce9d1815d02a61b54019403782e607f41d7403380823eea011c5c5034d007e0018717030500360018001023a05dc0c187150062003c0ca80790f6a130445180d9164a4d4c207400b81221ed4000c0bb0006179c005805b0306007c29480010f2e1e541d287090e1e023c39482c7012a10a4036803300de008c4bf800d1f7a1622019c003001e060c00f852900021e54387806d0e1210a401980950eaa1d4c3cb808f0dbe00dc06988a50992025a01bc1f90bce003c0e285d9034a00dc0ee93f70ce219ac3188f011a7a3c348658602806f08344b38a630ce100ce00787090eaa241c7ee81d8800301b40018183003e14a42f3800b00b60004216843300c6069c0078079131e1c240188673006601ec93880350b8a01740634033825a51040a94001801e000c0c1803305d64b346f6801f0a52179c0cc92770c6e193c3e587530406019405880370b0e162400085b301a64a9c05f40658006016c00585e7001e00cc163818305d649dc0cc86370c9e1f2c394806f0e0637b496682030ea606b4a398065039a05c4052807504e90196001800f00f237b403a897f015201dc986815d1456103c0354033803e14a400185e70016069c03c805b0306003c8c1870f0e1a39742158431006219cc39487bd0866066404881c7006618da00fc01f0006179c0c1863b033210bc21887950e16018e3de80648067171403d8132803f000c2f38183001e18d43278dc10c76066400f80630d1e13ac384872900461b7c019869f0572058c04bc5810f021782019c02d0d42069425887610ad205ba011c729004600cc001818305d6025416385e70016069c02d800f006201bc0a18203259a0e1c6b787a5006a49c2031c0030bce18d4327863b0332007c6e0805b00163edca3980950306003c04b8795114a1c24272875300c5025e03c80030bce18d4327863b0332007c6e0800b034e016c0c1800f085a10cc03287bd131e1c24339807b02664bdc0a9407b8062069c046927100f600d497b80c6811b2bec0ae81bd24ad01eea0b86671f7501de09781950ec101be0d3800f00f200c40e385c501fe00d457d8fb50265018e0ed87e71fba259c0f382c4803f002c001818328e602540078ed50e0e1f2c230842301d6007c2a292ed01ed007e26f81bf01c648e43f38fbd0209002e001818329ce)))) (q (q (ReplayFast.packedGroup 6 0x140a6817b003a007c3f2843307f238b40048031034e1204938401f80f2049c1ab814d0abe33fc7a08015007e045a00ac1e9076a0c041838149065e03f4050844910a61fda009c17b029a1c5c3928721000e049c018811719fe2a6c21981a700260eba002c079001e00140a9800d090200240189271034e1b548f9803c801b01e400c4005a1320004007804f003a000c002800d29f602c4760866b002a1d94327892908d9003612c82631e8200c410681db03c2066490b8ebd058e001c01b9182800b013c001812d04c600c436f93b7044219c410682b50109000e0078079002205740058125009e003c03c815d2132003c03c815d07161054097801d0022000412c81bd00620fe436f81f9000616dc338866b041a193ca46811b0bc2042c2d480071b521f2a001c02d02fe242c49e800309623db4052816b082d000e39086c90dbe00b41fc86a127fe017c46982b11525000600680030002003c0088005039a2bec00f8031045e0eac046401f95f607340088009029604ba002c0010022000c002801f009e04b200fc001000a04cc06880050006000400f800700221b7c0118259048a12c49db8f6d0179008e00090990005007e02c812d07ba069c972820a800b000400181ff003e179c00280350046011e6e581a70d9200c436a80271c3d008e07f82cf00463ed201ac0110012016c018402385ee0f740eb8034800b179c00080110abe071400380230312011c163921722ee06640f784370092016407f835704c20c0c7dd930d020202842ca800480b3013c00840499f6a1d3407f40478022426412c899301fe084c01a40238022001c38b843524ae3ee4458808319fe0124163912d29ce008a00fc0010006004400f8059086a45cc92b8fb9116211b423788d1104249fa00fc003008e069c10580010006016c4fb801e80b719dc5418010808f00441ee801f0e4a00244ab8030803f03fc06d80b522e5000e000800f02f6049408f80030756007c0938047000e495c08b86c915fa069a023c12700221c5c02d80470415016e09381a7288200c436f82210ecd007e4848010800700441a78357024e4b4c4ad400180b6000403c814c8003016c000801f0005016e03c8153028210d48b981991f720b1c02d801123b2377c106847080b7054c0a0800f02ba10d467f80c680af037c56d802902f5010684c803980de0ed201bc577048900ce062813b189604c2015c093030204540a38136803b28ac0354017818a04c447887c6802301e4007802b02ba005c00887d1003a1ce41bd806b024200c40a281a30c110076007802b00f200740ae402f95b6056a015c01700221f44077802f006600c401b80070b82000c00884c101164e0c0154037800600443e88191118a01ac1eb8487084a1ce452687350b5e05842198deb02f900ce1bd8010805f01e4021817300221f44017864f12fa1ce48f4402f80f205cc1128010802f01e4008800f002e05740b980c7044a004403c818f001e05740b98003005e001c10080f9031611a432780c5203625f4a2c91cd033e067431091e9043e14ac03f8239104605041288391059610fc20d402f800600443e882cf00d2193c1e280c4805704ec06280b8802f000c56d8016803b06e48528002802f00443e88003082a00ac00b819102c200740bb402b8006105400887d1001e05fc0ad812f003b23140358b05056605a43e38135000d005e0018011002e055c0c088c500d6007427b8006803b000c00887d10dd64f342198077018a1f1a00bc0110b82000c462806b0fa2043a00ac671041a11ac4ae4011803a005400380110dbe02a2008c01d0392005c0088003071601e41d88015000e426409f8149036e01ac0b88167003a003c34a825f097208dc40f94fb02f233ec6e684350102234200ac0170022000c1c580790762426409f8149002a05c40418167003a1b7c01580310972033c01b825f04ce029c38c81cb086610e404285bb04b500ae36f807c802f00ac001801107160ec400b80150b8200740178007015600c49c380570f6a1c6449a8291037500ae00b80150b8200740158007005f4e0c29884c11bd200ba015c0030022426400a80ab0062015c13187190259005e0018011003a005400b8033118a01ac0988199213e10cc09d80c50c26021c3e584ef0a524a7c3aa802b243900ce008800300f2064c8524017816a000c0088a2b00d6005c00a85c1213e33ec01994590cf2193c04a8020806710cc00a846b018a03b200bc0c500060044515806b082a005409d8131247e021c0cc81ab0a52485c67d860f2626487416380ff0f6a026423f831e802301e4008810900621b7c00e4011800601e4019800f008205cc01c9383000e005c008403980f200e40a9401d80f2005400e8173011e016c02885e5018a0224447401d802a003c0d28065003a001a045c05b03f20144542897d0c1250ec447856f0c0207ac07e864f029214a429686550bca21fc0e887f903323af404f401d83f200740ba81d680cb000c1c5800f034a005403283b1213207e405f8259003a022c0f6401d80620074441408b801e06940fc8671041a0e741224065802a000c055800f0006005400e888f0dd214a4492854f12a9005603c8003082a003c0ae8015145601ac09880c50276066484f923f0341005603c800f02ba000c1c58415039a0ebc0b7805b00ca) (q (ReplayFast.packedGroup 5 0x143ae807900220064014814c8003000406480108007000c000800d0016045427b801c80070004002800b001a000c0938007023200c408a8011003a2b443928008801700a4005800106460072001c2f70052000c006800b0071000e1d5800d0006045a006c00b0756003427190a4801b002c20a80010022003400987250056198432f89bf00820964190831b0166006c39a401380021f4400b800d0c9e000400585e70c6a20dc294818102ae102c56a838b22ee357c163800712aa460c03981a6801b00040028a250e52003401886df0429003600087d10f8e10cc8bb82c7001a0dc4008800125061c9418d8893012e096402e400d801600043e887c7086645dc163909f0332386c0088415001a001c0338123034e179c2e2822a801b002c00087d10f8e10cc84f819922ee2894394841507561bac33b812b207e012c0ab85291b0202da005c00500021f4400e8b05072e05645124005801e00040088005001601e40ae801d064600a2002c247024a00bc0928011000a013c1234005800600c4092807902ba06f484c400380022b5c0084001801e000c1238001001e000c0ad81cd03724294092894b03324c74036400380060014006800100ad001600683ab0002000c0c98005214a05ec45388b10265000e0008003001a00442af801302ae0d5c67f8f41002a098c01f8030802b426492b80148027004400280130bc622bc08980628027000c0008011001a001438b801d0756037403081cb086610d40e194fb0195000e00280110abe00340a390f1214a12c41da81b504b201341c7838d00060914018810d0972004c0c28111046e1fec05192aa802700a4093400d80f2000403d40058002003c03c8011000a010c00680bb0299001600380050cee00c433d81d6800b001c00285e50f12179c2f485eb076200040a38149030e0ebc01980c5082a00a404382f70a521be43798331003d001600e8001000e004c00280211242070a010c389008d007e11f807105a900160008147027e052400e80050022010401980dd003e008421a814b02ae1c940e5401f81ba020c0c38165078205b41fc94fb013a07e41108601014e19c433582230422194414f8285047e3aaa009c01d0002004c11490a512420372009c0790002001430188b1003a00440fc801f076a00cc12c92ab0432437c04c811f02d6004c59e8074803f001c00880290e4a1b7c36a80310013255c0d3400580f200040a980df0842001403c800102a6037c00487890369002603c800102a6007406f8f9103f21b540d3892125ee04ca002c0790002054c0c990a502f5000e1ad821708e90006008800b000600041e081c500f2) (ReplayFast.packedGroup 4 0x283c01391a9287627144dc895b13fa0052000c00d001e001c0208009002e002c0008023000a088400c84d10bb200b47d740018016002400b800514120024008801713ba088400a8039000200d44e040158012005c26885d9008a3eba006c00703f1002e007801700a6004c0018011000e00346c3821b001600a407d8015019a373455c40158052088402b803d002a1784012400b800e005c6c3800900620084002804f0122088426885d900163eba010c00700a900360048021001a005c02986210012220c010405780622c343e34035829607ca014c01101ea03cc0148034809f00240078ae880270b0c009404d857e004a025c2b90025012673d82e51e2e1a3200bc017002500460088012808707ec02140198002231400c404780620a22021c221152d01060138e00804b35240128f30805b009c028802c800b00140d9403f800a12a2000c4cf000100f600289b480731dc40004037800a4ed201ad391000100ce712800080631f34000402f800a2d82016c00516bd00ae0028b6c805300142334023800a27aa010c0051581007e00289ec803b001457f401b800a2a1a00cc0051659005e2088000802b00148984013a2660002008c3fb0001003600380268017075436040098dba0002003c6e70001001680a800080071b4c000c0010006))) (q (ReplayFast.packedGroup 2 0xa2401592e30076006a006c00b000a0004006800f000e00240098ba3028a014430440138002003c33a801311c200ba009c00b25c6001c00484d1001a003c0009373000a004c0268011002e1a8c2ec821b1f5e04147948e1f040e010c01f80371752012407d400580020034025804d001e001c00480170016) (q (ReplayFast.packedGroup 1 0x40058033002e00749be801e80030024008800b0062001c0078001000a2c7c33a802711c246a4589803b14ed00160028001001e00c4004800b001a) (ReplayFast.packedGroup 0 0xe01e40048003000a000400b8055008e2832002c0030062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38466 : (runProg 6 (evenMask 217) (s38466,get4 s38466 0) p38466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h48 h54 h58 h61 h64 h74 h84 h94 h107 h108 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u106 := (R u42 Z2136 42)
  have u43 := (R u107 Z2189 107)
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
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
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
  have good : Claims4 f s38466 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z742 71),Z4853,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1432,Z6082,Z1432,Z1432⟩,⟨(R (R (R (R u42 Z2157 42) u46 46) u58 58) u170 170),Z7021,(R (R (R (R u42 Z2157 42) u46 46) u58 58) u170 170),(R (R (R (R u42 Z2157 42) u46 46) u58 58) u170 170)⟩⟩,⟨⟨(R u84 Z186 84),Z3753,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z905 84),Z5239,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1650,Z6414,Z1650,Z1650⟩,⟨(R u57 Z2524 57),Z7182,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4284,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5441,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1822,Z6728,Z1822,Z1822⟩,⟨Z2757,Z7348,Z2757,Z2757⟩⟩,⟨⟨Z564,Z4636,Z564,Z564⟩,⟨(R u84 Z1227 84),Z5660,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z1971 u110 110),(R Z6884 u74 74),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2940 57),(R Z7678 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3446,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z785,Z4935,Z785,Z785⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z6154 u74 74) u108 108),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u48 (R u42 Z2255 42) 48),(R Z7057 u74 74),(R u48 (R u42 Z2255 42) 48),(R u48 (R u42 Z2255 42) 48)⟩⟩,⟨⟨Z269,Z3976,Z269,Z269⟩,⟨Z969,Z5305,Z969,Z969⟩,⟨(R u65 Z1694 65),(R Z6494 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z7221,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z370 71),Z4340,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1128 u94 94),Z5497,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1857,Z6752,Z1857,Z1857⟩,⟨(R u126 Z2815 126),(R Z7419 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z618,Z4711,Z618,Z618⟩,⟨(R u121 Z1276 121),Z5730,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1997 7),Z6901,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),(R (R Z7755 u28 28) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z819 1),Z4988,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1565,Z6262,Z1565,Z1565⟩,⟨Z2336,(R Z7079 u74 74),Z2336,Z2336⟩⟩,⟨⟨Z296,Z4044,Z296,Z296⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5346,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u42 Z1729 42),Z6574,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2658,(R (R Z7253 u28 28) u108 108),Z2658,Z2658⟩⟩,⟨⟨Z452,Z4427,Z452,Z452⟩,⟨(R u71 Z1167 71),Z5540,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1898,Z6778,Z1898,Z1898⟩,⟨Z2852,(R Z7548 u108 108),Z2852,Z2852⟩⟩,⟨⟨Z650,Z4778,Z650,Z650⟩,⟨Z1341,Z5860,Z1341,Z1341⟩,⟨(R u48 Z2044 48),Z6927,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3642,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z881,Z5045,Z881,Z881⟩,⟨(R u127 Z1595 127),Z6346,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z7123 u74 74),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4192,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1054,Z5394,Z1054,Z1054⟩,⟨(R Z1787 u43 43),(R Z6658 u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2709 116),Z7320,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z525,Z4504,Z525,Z525⟩,⟨(R Z1207 u20 20),Z5605,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1925,Z6838,Z1925,Z1925⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7594 u28 28),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4814,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R Z1389 u123 123),Z6010,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2081 u112 112),Z6977,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3386,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z749 71),Z4880,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1436,(R Z6102 u74 74),Z1436,Z1436⟩,⟨(R (R (R (R u42 Z2162 42) u46 46) u58 58) u170 170),(R Z7038 u74 74),(R (R (R (R u42 Z2162 42) u46 46) u58 58) u170 170),(R (R (R (R u42 Z2162 42) u46 46) u58 58) u170 170)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3818,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z909,Z5245,Z909,Z909⟩,⟨(R Z1655 u94 94),Z6430,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2542 121),Z7191,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4295,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1103,Z5449,Z1103,Z1103⟩,⟨Z1829,(R Z6733 u74 74),Z1829,Z1829⟩,⟨(R Z2766 u125 125),(R Z7357 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z580,Z4644,Z580,Z580⟩,⟨(R u57 Z1239 57),Z5683,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1975 u110 110),(R Z6888 u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2947 57),(R Z7719 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3488,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z796,Z4948,Z796,Z796⟩,⟨Z1490,Z6178,Z1490,Z1490⟩,⟨(R u48 Z2259 48),(R Z7062 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩⟩,⟨⟨Z284,Z3988,Z284,Z284⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5316,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u65 Z1701 65),Z6514,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z7227,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z392 1),Z4362,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),Z5506,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1871,Z6759,Z1871,Z1871⟩,⟨Z2825,(R Z7464 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z628,Z4716,Z628,Z628⟩,⟨Z1282,Z5747,Z1282,Z1282⟩,⟨(R u71 Z2013 71),Z6910,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7778 u108 108),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),Z4996,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1579 u63 63),(R Z6278 u108 108),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7088 u74 74),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4068,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1024,Z5355,Z1024,Z1024⟩,⟨Z1744,Z6598,Z1744,Z1744⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7278,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u42 Z460 42),Z4451,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u71 Z1174 71),Z5574,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1903,Z6788,Z1903,Z1903⟩,⟨(R u127 Z2856 127),Z7577,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z654,Z4786,Z654,Z654⟩,⟨Z1359,Z5954,Z1359,Z1359⟩,⟨Z2053,(R Z6936 u28 28),Z2053,Z2053⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3649,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z885 u20 20),Z5054,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1606,(R Z6362 u28 28),Z1606,Z1606⟩,⟨(R u48 Z2472 48),(R (R Z7132 u28 28) u74 74),(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u71 Z326 71),Z4231,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1064,Z5405,Z1064,Z1064⟩,⟨(R Z1791 u43 43),Z6678,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2713 116),Z7326,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u107 Z538 107),Z4508,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1212,Z5629,Z1212,Z1212⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z6844 u28 28) u108 108),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2905 116),(R Z7614 u108 108),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z713 7),Z4830,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1393 u123 123),(R Z6030 u74 74),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6986,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3422,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u48 Z768 48),Z4892,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u84 Z1440 84),(R Z6122 u74 74),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u107 Z2233 107),(R Z7042 u74 74),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3825,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z938 u20 20),Z5253,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1663 1),Z6450,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),Z7203,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4305,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1112,Z5459,Z1112,Z1112⟩,⟨(R (R Z1844 u52 52) u164 164),(R (R Z6738 u28 28) u74 74),(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨(R Z2771 u125 125),Z7376,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4685,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨(R u57 Z1248 57),Z5694,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1984 7),(R Z6892 u74 74),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),(R (R Z7737 u28 28) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z806 u112 112),Z4962,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6218 u108 108),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2310,(R Z7068 u74 74),Z2310,Z2310⟩⟩,⟨⟨Z288,Z4020,Z288,Z288⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5325,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1712,(R Z6538 u28 28),Z1712,Z1712⟩,⟨(R u116 Z2640 116),(R Z7234 u108 108),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4379,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1145 7),Z5519,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1879,Z6765,Z1879,Z1879⟩,⟨Z2831,(R Z7479 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z635,Z4735,Z635,Z635⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5825,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u71 Z2021 71),Z6917,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7823 u108 108),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3550,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z853 65),Z5010,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 Z1583 127),Z6302,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u48 Z2403 48),(R (R Z7097 u28 28) u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u7 Z312 7),Z4100,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1038,Z5360,Z1038,Z1038⟩,⟨(R Z1759 u106 106),(R Z6614 u108 108),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u116 Z2700 116),Z7296,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z505,Z4463,Z505,Z505⟩,⟨Z1184,Z5584,Z1184,Z1184⟩,⟨Z1911,Z6805,Z1911,Z1911⟩,⟨Z2863,(R Z7584 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4793,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5974,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2068,(R Z6955 u108 108),Z2068,Z2068⟩,(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨⟨Z163,Z3665,Z163,Z163⟩,⟨(R u84 Z891 84),Z5206,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6378,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R Z7154 u74 74) u108 108),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z330 71),Z4246,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1073,Z5412,Z1073,Z1073⟩,⟨(R u107 Z1799 107),(R Z6713 u74 74),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2735,Z7332,Z2735,Z2735⟩⟩,⟨⟨Z548,Z4539,Z548,Z548⟩,⟨(R u84 Z1219 84),Z5644,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1951,Z6858,Z1951,Z1951⟩,⟨Z2914,Z7638,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z720 7),Z4836,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1424,Z6050,Z1424,Z1424⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6993 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3428,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u48 Z774 48),Z4901,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1464,(R Z6138 u74 74),Z1464,Z1464⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R Z7049 u74 74) u108 108),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩⟩,⟨⟨Z247,Z3895,Z247,Z247⟩,⟨(R u84 Z945 84),Z5266,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u1 Z1677 1),Z6474,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7211 u108 108),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z366 71),Z4316,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1123 u94 94),Z5486,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u116 Z1850 116),(R Z6747 u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u126 Z2807 126),Z7387,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z599,Z4695,Z599,Z599⟩,⟨(R u121 Z1268 121),Z5699,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1992 7),(R Z6896 u74 74),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z7744 u28 28) u108 108),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨Z35,Z3505,Z35,Z35⟩,⟨(R Z810 u112 112),Z4977,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1556,Z6238,Z1556,Z1556⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z7072 u28 28) u74 74),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z292,Z4036,Z292,Z292⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5337,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u42 Z1720 42),(R (R Z6554 u28 28) u108 108),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u116 Z2646 116),Z7243,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z436 u74 74),Z4415,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u71 Z1158 71),Z5527,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1894,Z6771,Z1894,Z1894⟩,⟨Z2848,(R Z7518 u108 108),Z2848,Z2848⟩⟩,⟨⟨Z644,Z4748,Z644,Z644⟩,⟨(R Z1336 u94 94),Z5835,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2031,Z6921,Z2031,Z2031⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3611,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z864,Z5034,Z864,Z864⟩,⟨(R u127 Z1588 127),Z6326,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z7113 u74 74),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4113,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1047,Z5371,Z1047,Z1047⟩,⟨(R Z1763 u106 106),Z6634,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2704 116),Z7308,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R Z518 u43 43),Z4489,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1198,Z5595,Z1198,Z1198⟩,⟨Z1921,Z6818,Z1921,Z1921⟩,⟨(R u127 Z2869 127),(R Z7590 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4797,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1375,Z5994,Z1375,Z1375⟩,⟨(R Z2077 u112 112),Z6966,(R Z2077 u112 112),(R Z2077 u112 112)⟩,Z3317⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3690,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z901 84),Z5220,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1638,Z6398,Z1638,Z1638⟩,⟨(R u57 Z2515 57),(R Z7166 u74 74),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z334,Z4260,Z334,Z334⟩,⟨Z1077,Z5429,Z1077,Z1077⟩,⟨Z1814,Z6719,Z1814,Z1814⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7339 u108 108),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z555,Z4547,Z555,Z555⟩,⟨Z1223,Z5655,Z1223,Z1223⟩,⟨Z1960,Z6869,Z1960,Z1960⟩,⟨(R u116 Z2923 116),Z7660,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z733 71),Z4844,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1428 84),Z6066,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u42 Z2138 42),(R (R Z6997 u28 28) u108 108),(R u42 Z2138 42),(R u42 Z2138 42)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z745 71),Z4856,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1433,(R Z6086 u108 108),Z1433,Z1433⟩,⟨(R (R (R (R u42 Z2159 42) u46 46) u58 58) u170 170),Z7026,(R (R (R (R u42 Z2159 42) u46 46) u58 58) u170 170),(R (R (R (R u42 Z2159 42) u46 46) u58 58) u170 170)⟩⟩,⟨⟨(R u84 Z187 84),Z3754,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z906 84),Z5241,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1652,Z6418,Z1652,Z1652⟩,⟨(R u121 Z2535 121),Z7183,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4290,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5443,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1823,Z6730,Z1823,Z1823⟩,⟨Z2758,(R Z7349 u108 108),Z2758,Z2758⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4641,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1228,Z5661,Z1228,Z1228⟩,⟨(R Z1972 u110 110),(R Z6885 u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2941 57),(R (R Z7693 u28 28) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3469,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z787,Z4940,Z787,Z787⟩,⟨Z1484,(R Z6158 u74 74),Z1484,Z1484⟩,⟨(R u42 Z2256 42),(R (R Z7058 u28 28) u74 74),(R u42 Z2256 42),(R u42 Z2256 42)⟩⟩,⟨⟨Z270,Z3982,Z270,Z270⟩,⟨(R u84 Z997 84),Z5308,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1695 65),Z6502,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z7222,Z2613,Z2613⟩⟩,⟨⟨Z386,Z4346,Z386,Z386⟩,⟨Z1129,Z5501,Z1129,Z1129⟩,⟨(R u116 Z1860 116),Z6753,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2816 126),(R Z7430 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z620,Z4713,Z620,Z620⟩,⟨(R u121 Z1277 121),Z5740,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2007 71),Z6904,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),(R (R Z7759 u28 28) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z4989,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1574,Z6266,Z1574,Z1574⟩,⟨Z2339,(R Z7082 u74 74),Z2339,Z2339⟩⟩,⟨⟨Z297,Z4058,Z297,Z297⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5348,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u42 Z1730 42),Z6578,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R Z2665 u123 123),Z7267,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u42 Z453 42),Z4440,(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R u71 Z1169 71),Z5562,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1899,Z6779,Z1899,Z1899⟩,⟨(R u127 Z2853 127),(R Z7557 u108 108),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z651,Z4780,Z651,Z651⟩,⟨Z1352,Z5864,Z1352,Z1352⟩,⟨(R u48 Z2047 48),(R Z6928 u108 108),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3644,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z5048,Z882,Z882⟩,⟨(R u127 Z1597 127),Z6350,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u48 Z2459 48),(R (R Z7124 u74 74) u108 108),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u71 Z322 71),Z4194,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1056,Z5395,Z1056,Z1056⟩,⟨Z1788,Z6662,Z1788,Z1788⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7321,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u107 Z526 107),Z4505,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1208 u20 20),Z5606,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z1928,(R Z6840 u28 28),Z1928,Z1928⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7596 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z705,Z4823,Z705,Z705⟩,⟨(R Z1390 u123 123),(R Z6014 u108 108),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2082 u112 112),(R Z6978 u108 108),(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3388,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z751 71),Z4881,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u84 Z1437 84),(R Z6110 u74 74),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u107 Z2226 107),(R Z7039 u74 74),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3820,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z915,Z5247,Z915,Z915⟩,⟨(R Z1656 u94 94),(R Z6434 u108 108),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2544 121),(R Z7192 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4298,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1105,Z5450,Z1105,Z1105⟩,⟨Z1831,(R Z6734 u74 74),Z1831,Z1831⟩,⟨(R Z2767 u125 125),(R (R Z7358 u28 28) u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z589,Z4675,Z589,Z589⟩,⟨(R u57 Z1242 57),Z5684,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1976 u110 110),(R Z6889 u74 74),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7723 u108 108),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z798,Z4949,Z798,Z798⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6194 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u48 Z2260 48),(R Z7063 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩⟩,⟨⟨Z285,Z3990,Z285,Z285⟩,⟨(R u84 Z1001 84),Z5319,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1703 65),(R Z6518 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z7228 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u1 Z396 1),Z4363,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1139 7),Z5509,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1873,(R Z6760 u108 108),Z1873,Z1873⟩,⟨Z2826,Z7469,Z2826,Z2826⟩⟩,⟨⟨Z629,Z4722,Z629,Z629⟩,⟨Z1288,Z5748,Z1288,Z1288⟩,⟨(R u71 Z2016 71),Z6911,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7798,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),Z4997,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1580,Z6290,Z1580,Z1580⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7089 u74 74),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4072,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1025,Z5357,Z1025,Z1025⟩,⟨Z1750,Z6602,Z1750,Z1750⟩,⟨(R u116 Z2697 116),(R Z7283 u108 108),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z461,Z4454,Z461,Z461⟩,⟨(R u71 Z1175 71),Z5575,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1905,(R Z6789 u108 108),Z1905,Z1905⟩,⟨(R u127 Z2859 127),(R Z7578 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z657,Z4787,Z657,Z657⟩,⟨Z1361,(R Z5958 u74 74),Z1361,Z1361⟩,⟨Z2057,Z6937,Z2057,Z2057⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3651,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z886 u20 20),Z5196,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1614,Z6366,Z1614,Z1614⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R Z7133 u28 28) u74 74) u108 108),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z327 71),Z4239,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1067,Z5406,Z1067,Z1067⟩,⟨Z1792,Z6686,Z1792,Z1792⟩,⟨Z2719,Z7327,Z2719,Z2719⟩⟩,⟨⟨Z540,Z4530,Z540,Z540⟩,⟨(R u84 Z1213 84),Z5630,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6847 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2909 116),(R Z7623 u108 108),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u7 Z714 7),Z4832,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1421,Z6038,Z1421,Z1421⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6987,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z770,Z4896,Z770,Z770⟩,⟨Z1443,(R Z6126 u74 74),Z1443,Z1443⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R Z7043 u28 28) u74 74),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3854,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z940 u20 20),Z5255,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1666 1),(R Z6454 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2556,Z7204,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z363 71),Z4306,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,Z5461,Z1114,Z1114⟩,⟨Z1845,(R Z6742 u74 74),Z1845,Z1845⟩,⟨(R u126 Z2800 126),(R Z7379 u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4686,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨(R u57 Z1250 57),Z5695,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u7 Z1986 7),(R Z6893 u74 74),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R Z7741 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z807 u112 112),Z4964,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1553,Z6222,Z1553,Z1553⟩,⟨Z2313,(R Z7069 u74 74),Z2313,Z2313⟩⟩,⟨⟨Z289,Z4026,Z289,Z289⟩,⟨(R u84 Z1007 84),Z5328,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u42 Z1714 42),(R Z6542 u28 28),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u116 Z2642 116),Z7240,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4399,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1146 7),Z5521,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1885,Z6766,Z1885,Z1885⟩,⟨Z2832,(R Z7491 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z637,Z4739,Z637,Z637⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5826,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u71 Z2022 71),Z6918,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3200 126),Z7836,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3606,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),Z5030,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1584,(R Z6310 u28 28),Z1584,Z1584⟩,⟨(R u48 Z2405 48),(R (R Z7103 u74 74) u108 108),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u7 Z314 7),Z4103,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1041,Z5361,Z1041,Z1041⟩,⟨(R Z1760 u106 106),Z6618,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7297 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z514,Z4464,Z514,Z514⟩,⟨Z1191,Z5587,Z1191,Z1191⟩,⟨Z1914,Z6807,Z1914,Z1914⟩,⟨(R u127 Z2865 127),Z7587,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4794,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1370,Z5978,Z1370,Z1370⟩,⟨Z2069,Z6959,Z2069,Z2069⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3668,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z892 84),Z5210,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z6382,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨Z2507,(R Z7158 u74 74),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z331 71),Z4247,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1074,Z5413,Z1074,Z1074⟩,⟨(R u107 Z1802 107),Z6714,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7335,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z550,Z4543,Z550,Z550⟩,⟨(R u84 Z1220 84),Z5645,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1953,(R Z6859 u108 108),Z1953,Z1953⟩,⟨(R u116 Z2916 116),(R Z7639 u108 108),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 Z722 7),Z4838,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1425 84),Z6054,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6994 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3441,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u48 Z777 48),Z4925,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6142 u74 74),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7054 u74 74),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩⟩,⟨⟨Z262,Z3927,Z262,Z262⟩,⟨(R u84 Z948 84),Z5289,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1680 u161 161),(R Z6478 u108 108),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7216,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z367 71),Z4321,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1124 u94 94),Z5494,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1851,Z6748,Z1851,Z1851⟩,⟨(R u126 Z2809 126),Z7391,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z603,Z4699,Z603,Z603⟩,⟨(R u121 Z1270 121),Z5700,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1993 7),(R (R Z6897 u74 74) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7749 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z811,Z4979,Z811,Z811⟩,⟨Z1558,Z6242,Z1558,Z1558⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7073 u74 74),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z293,Z4038,Z293,Z293⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5338,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u42 Z1723 42),(R Z6558 u28 28),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u116 Z2649 116),(R Z7244 u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z446,Z4416,Z446,Z446⟩,⟨(R u71 Z1161 71),Z5528,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1895,Z6773,Z1895,Z1895⟩,⟨(R Z2849 u63 63),(R Z7523 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z646,Z4749,Z646,Z646⟩,⟨(R (R Z1337 u74 74) u94 94),Z5854,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u48 Z2038 48),(R Z6922 u28 28),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u127 Z3245 127)⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨Z869,Z5042,Z869,Z869⟩,⟨(R u127 Z1589 127),Z6330,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u107 Z2440 107),(R (R Z7114 u74 74) u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u71 Z318 71),Z4114,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1049,Z5391,Z1049,Z1049⟩,⟨(R Z1764 u106 106),(R Z6638 u108 108),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7309,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R Z519 u43 43),Z4490,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1202,Z5596,Z1202,Z1202⟩,⟨Z1922,Z6824,Z1922,Z1922⟩,⟨Z2874,(R Z7591 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z4801,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1379,Z5998,Z1379,Z1379⟩,⟨(R Z2078 u112 112),(R Z6967 u108 108),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3318⟩⟩,⟨⟨⟨Z182,Z3691,Z182,Z182⟩,⟨(R u84 Z902 84),Z5223,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1640,Z6402,Z1640,Z1640⟩,⟨(R u57 Z2518 57),Z7174,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4266,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,Z5431,Z1079,Z1079⟩,⟨Z1818,Z6720,Z1818,Z1818⟩,⟨Z2748,Z7342,Z2748,Z2748⟩⟩,⟨⟨Z557,Z4548,Z557,Z557⟩,⟨Z1224,Z5657,Z1224,Z1224⟩,⟨Z1963,(R Z6870 u108 108),Z1963,Z1963⟩,⟨Z2924,(R Z7663 u108 108),Z2924,Z2924⟩⟩,⟨⟨(R u71 Z736 71),Z4845,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u84 Z1429 84),Z6070,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u42 Z2140 42),(R Z7000 u28 28),(R u42 Z2140 42),(R u42 Z2140 42)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3384,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z4857,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u84 Z1434 84),Z6090,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R u42 Z2160 42) u58 58) u170 170),(R Z7027 u108 108),(R (R (R u42 Z2160 42) u58 58) u170 170),(R (R (R u42 Z2160 42) u58 58) u170 170)⟩⟩,⟨⟨Z189,Z3756,Z189,Z189⟩,⟨Z907,Z5243,Z907,Z907⟩,⟨(R Z1653 u94 94),Z6422,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2538 121),Z7187,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4291,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5446,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1825,(R Z6731 u74 74),Z1825,Z1825⟩,⟨Z2761,Z7352,Z2761,Z2761⟩⟩,⟨⟨Z577,Z4642,Z577,Z577⟩,⟨Z1232,Z5681,Z1232,Z1232⟩,⟨Z1973,(R Z6886 u74 74),Z1973,Z1973⟩,⟨(R u57 Z2945 57),Z7707,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3471,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z790,Z4946,Z790,Z790⟩,⟨Z1485,(R Z6166 u74 74),Z1485,Z1485⟩,⟨(R u42 Z2257 42),(R Z7059 u74 74),(R u42 Z2257 42),(R u42 Z2257 42)⟩⟩,⟨⟨Z271,Z3984,Z271,Z271⟩,⟨(R u84 Z998 84),Z5310,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1698 65),Z6506,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2626,(R Z7223 u108 108),Z2626,Z2626⟩⟩,⟨⟨Z387,Z4350,Z387,Z387⟩,⟨(R u7 Z1132 7),Z5503,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u116 Z1863 116),(R Z6754 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 Z2818 126),(R Z7440 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z621,Z4714,Z621,Z621⟩,⟨(R u121 Z1279 121),Z5741,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2010 71),Z6905,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),(R Z7760 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),Z4991,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1577 u63 63),Z6270,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7083 u74 74),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z298,Z4060,Z298,Z298⟩,⟨(R u84 Z1017 84),Z5350,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1735,Z6582,Z1735,Z1735⟩,⟨(R u116 Z2693 116),(R Z7268 u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u42 Z456 42),Z4446,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u71 Z1171 71),Z5564,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1900,Z6782,Z1900,Z1900⟩,⟨Z2854,(R Z7568 u28 28),Z2854,Z2854⟩⟩,⟨⟨Z652,Z4781,Z652,Z652⟩,⟨Z1355,Z5866,Z1355,Z1355⟩,⟨(R u48 Z2048 48),Z6931,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3645,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z883,Z5049,Z883,Z883⟩,⟨(R u127 Z1598 127),Z6354,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u48 Z2461 48),(R Z7127 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u71 Z324 71),Z4196,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1058,Z5403,Z1058,Z1058⟩,⟨(R Z1789 u43 43),Z6670,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7322 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u107 Z529 107),Z4506,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u84 Z1209 84),Z5626,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1931,(R Z6841 u28 28),Z1931,Z1931⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7608 u108 108),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z707 7),Z4824,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1391 u123 123),Z6018,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2083,Z6981,Z2083,Z2083⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3390,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,Z4889,Z758,Z758⟩,⟨(R u84 Z1438 84),(R Z6114 u74 74),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2228 107),(R Z7040 u74 74),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z917,Z5250,Z917,Z917⟩,⟨(R Z1658 u94 94),Z6438,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2547 121),(R Z7198 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4299,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1108,Z5451,Z1108,Z1108⟩,⟨Z1833,(R Z6736 u74 74),Z1833,Z1833⟩,⟨(R Z2769 u125 125),Z7365,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z593 u74 74),Z4679,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R u57 Z1244 57),Z5685,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1977,(R Z6890 u74 74),Z1977,Z1977⟩,⟨(R u121 Z2951 121),Z7726,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z801,Z4950,Z801,Z801⟩,⟨(R (R Z1496 u94 94) u125 125),Z6202,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u48 Z2261 48),(R (R Z7064 u74 74) u108 108),(R u48 Z2261 48),(R u48 Z2261 48)⟩⟩,⟨⟨Z286,Z3996,Z286,Z286⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5323,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u65 Z1704 65),Z6530,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2635 u52 52) u179 179),Z7230,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u1 Z398 1),Z4364,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),Z5515,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1874,Z6763,Z1874,Z1874⟩,⟨Z2828,(R Z7470 u108 108),Z2828,Z2828⟩⟩,⟨⟨Z631,Z4723,Z631,Z631⟩,⟨Z1296,Z5750,Z1296,Z1296⟩,⟨(R u71 Z2018 71),Z6912,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7799 u108 108),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),Z4999,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1581,Z6294,Z1581,Z1581⟩,⟨(R Z2347 u125 125),(R (R Z7091 u74 74) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z4092,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1030,Z5358,Z1030,Z1030⟩,⟨Z1751,Z6606,Z1751,Z1751⟩,⟨(R u116 Z2698 116),Z7293,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z493,Z4456,Z493,Z493⟩,⟨Z1177,Z5579,Z1177,Z1177⟩,⟨Z1908,Z6801,Z1908,Z1908⟩,⟨(R u127 Z2860 127),Z7580,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z663,Z4788,Z663,Z663⟩,⟨(R (R Z1363 u28 28) u155 155),Z5966,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2059,(R Z6942 u108 108),Z2059,Z2059⟩,(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨⟨Z141,Z3661,Z141,Z141⟩,⟨(R Z887 u20 20),Z5202,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6370,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R Z7141 u74 74) u108 108),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z328 71),Z4243,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1070,Z5408,Z1070,Z1070⟩,⟨(R u107 Z1793 107),(R Z6690 u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2731,(R Z7328 u108 108),Z2731,Z2731⟩⟩,⟨⟨Z546,Z4531,Z546,Z546⟩,⟨(R u84 Z1215 84),Z5640,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6856,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2910 116),(R Z7629 u108 108),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z716 7),Z4833,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1422 84),Z6042,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2100 57),(R Z6988 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u48 Z771 48),Z4898,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1447,(R (R Z6130 u28 28) u74 74),Z1447,Z1447⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z7045 u74 74),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z942 u20 20),Z5256,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u1 Z1672 1),Z6458,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z7209,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z364 71),Z4307,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1118,Z5462,Z1118,Z1118⟩,⟨(R u116 Z1847 116),(R Z6743 u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 Z2803 126),Z7383,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z597 u108 108),Z4687,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u57 Z1251 57),Z5696,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u7 Z1987 7),(R Z6894 u74 74),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R Z7742 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3501,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z808 u112 112),Z4973,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1554,Z6230,Z1554,Z1554⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7070 u74 74),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z290,Z4028,Z290,Z290⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5334,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u42 Z1717 42),(R Z6546 u28 28),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R u116 Z2643 116),Z7241,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4403,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1148 7),Z5524,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1888,Z6767,Z1888,Z1888⟩,⟨Z2837,(R Z7502 u28 28),Z2837,Z2837⟩⟩,⟨⟨Z638,Z4745,Z638,Z638⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5830,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u71 Z2023 71),Z6919,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3609,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),Z5032,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1585,Z6318,Z1585,Z1585⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z7107 u74 74),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4106,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1044,Z5367,Z1044,Z1044⟩,⟨Z1761,Z6626,Z1761,Z1761⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7298,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R Z515 u43 43),Z4470,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1196,Z5590,Z1196,Z1196⟩,⟨Z1919,(R Z6808 u28 28),Z1919,Z1919⟩,⟨(R u127 Z2866 127),(R Z7588 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4795,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1372,Z5986,Z1372,Z1372⟩,⟨Z2072,Z6960,Z2072,Z2072⟩,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3670,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z894 84),Z5211,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6386 u108 108),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2509 57),(R (R Z7159 u74 74) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4248,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1075,Z5415,Z1075,Z1075⟩,⟨(R u107 Z1805 107),Z6715,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7337,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z551,Z4545,Z551,Z551⟩,⟨(R u84 Z1221 84),Z5648,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1954,Z6864,Z1954,Z1954⟩,⟨Z2920,(R Z7647 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z723 7),Z4841,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1426,Z6058,Z1426,Z1426⟩,⟨(R u121 Z2126 121),(R Z6995 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3443,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u48 Z778 48),Z4932,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6146 u74 74),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u48 (R u42 Z2253 42) 48),(R Z7055 u74 74),(R u48 (R u42 Z2253 42) 48),(R u48 (R u42 Z2253 42) 48)⟩⟩,⟨⟨Z267,Z3966,Z267,Z267⟩,⟨(R u84 Z950 84),Z5290,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1689 65),Z6482,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7217 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z368 71),Z4322,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1126 u94 94),Z5495,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u116 Z1854 116),Z6750,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u126 Z2812 126),(R Z7394 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z609,Z4702,Z609,Z609⟩,⟨(R u121 Z1271 121),Z5703,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1995 7),(R Z6898 u74 74),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7750 u28 28) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),Z4983,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1559,Z6250,Z1559,Z1559⟩,⟨Z2332,(R Z7075 u74 74),Z2332,Z2332⟩⟩,⟨⟨Z294,Z4041,Z294,Z294⟩,⟨(R u84 Z1013 84),Z5340,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1724,(R Z6566 u28 28),Z1724,Z1724⟩,⟨Z2651,Z7247,Z2651,Z2651⟩⟩,⟨⟨(R u42 Z447 42),Z4421,(R u42 Z447 42),(R u42 Z447 42)⟩,⟨(R u71 Z1163 71),Z5529,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1896,Z6774,Z1896,Z1896⟩,⟨(R Z2850 u63 63),(R (R Z7527 u28 28) u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z647,Z4768,Z647,Z647⟩,⟨(R (R Z1339 u74 74) u94 94),Z5855,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u48 Z2041 48),Z6923,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3632,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z871,Z5043,Z871,Z871⟩,⟨(R u127 Z1592 127),(R Z6334 u108 108),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2441 127),(R Z7117 u74 74),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4115,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1051,Z5392,Z1051,Z1051⟩,⟨Z1765,Z6650,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7316 u108 108),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z522,Z4491,Z522,Z522⟩,⟨(R Z1203 u20 20),Z5600,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1923,Z6828,Z1923,Z1923⟩,⟨Z2878,(R Z7592 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4807,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1381,Z6002,Z1381,Z1381⟩,⟨Z2079,Z6971,Z2079,Z2079⟩,Z3319⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3696,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z903 84),Z5233,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1642,Z6406,Z1642,Z1642⟩,⟨(R u57 Z2521 57),Z7176,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4271,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,Z5432,Z1082,Z1082⟩,⟨Z1819,Z6725,Z1819,Z1819⟩,⟨Z2749,Z7345,Z2749,Z2749⟩⟩,⟨⟨Z559,Z4628,Z559,Z559⟩,⟨(R u84 Z1225 84),Z5658,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1966,(R Z6874 u108 108),Z1966,Z1966⟩,⟨Z2928,Z7666,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z739 71),Z4846,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1430,Z6074,Z1430,Z1430⟩,⟨(R u42 Z2145 42),(R Z7005 u108 108),(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3385,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z748 71),Z4877,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u84 Z1435 84),Z6098,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R (R u42 Z2161 42) u46 46) u58 58) u170 170),Z7030,(R (R (R (R u42 Z2161 42) u46 46) u58 58) u170 170),(R (R (R (R u42 Z2161 42) u46 46) u58 58) u170 170)⟩⟩,⟨⟨Z194,Z3757,Z194,Z194⟩,⟨Z908,Z5244,Z908,Z908⟩,⟨(R Z1654 u94 94),Z6426,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2541 121),Z7190,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4294,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5448,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1827,(R Z6732 u74 74),Z1827,Z1827⟩,⟨Z2764,(R Z7353 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z578,Z4643,Z578,Z578⟩,⟨Z1235,Z5682,Z1235,Z1235⟩,⟨(R Z1974 u110 110),(R Z6887 u74 74),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2946 57),(R Z7708 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3472,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z795,Z4947,Z795,Z795⟩,⟨Z1487,Z6174,Z1487,Z1487⟩,⟨(R u42 Z2258 42),(R Z7060 u74 74),(R u42 Z2258 42),(R u42 Z2258 42)⟩⟩,⟨⟨Z272,Z3986,Z272,Z272⟩,⟨(R u84 Z999 84),Z5315,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u65 Z1700 65),Z6510,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2630,Z7226,Z2630,Z2630⟩⟩,⟨⟨(R u1 Z389 1),Z4361,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),Z5504,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1866 u108 108),Z6758,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2821,(R (R Z7449 u28 28) u108 108),Z2821,Z2821⟩⟩,⟨⟨Z625,Z4715,Z625,Z625⟩,⟨(R u121 Z1280 121),Z5745,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2012 71),Z6906,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,(R (R Z7765 u28 28) u108 108),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z4994,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1578 u63 63),Z6274,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7084 u74 74),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4064,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,Z5352,Z1023,Z1023⟩,⟨Z1739,(R Z6586 u108 108),Z1739,Z1739⟩,⟨(R u116 Z2695 116),(R Z7274 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u42 Z459 42),Z4447,(R u42 Z459 42),(R u42 Z459 42)⟩,⟨(R u71 Z1172 71),Z5572,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1902,(R Z6783 u28 28),Z1902,Z1902⟩,⟨Z2855,Z7570,Z2855,Z2855⟩⟩,⟨⟨Z653,Z4782,Z653,Z653⟩,⟨Z1358,Z5869,Z1358,Z1358⟩,⟨(R u48 Z2050 48),Z6934,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3647,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z884,Z5052,Z884,Z884⟩,⟨Z1600,Z6358,Z1600,Z1600⟩,⟨(R u48 Z2463 48),(R (R Z7129 u28 28) u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u71 Z325 71),Z4211,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1060,Z5404,Z1060,Z1060⟩,⟨(R Z1790 u43 43),(R Z6674 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7324,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u107 Z535 107),Z4507,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1210,Z5628,Z1210,Z1210⟩,⟨Z1937,(R Z6843 u28 28),Z1937,Z1937⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7611,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z710 7),Z4826,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1392 u123 123),Z6026,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6984,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3413,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z761,Z4891,Z761,Z761⟩,⟨Z1439,(R Z6118 u74 74),Z1439,Z1439⟩,⟨(R u107 Z2230 107),(R Z7041 u74 74),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z935,Z5252,Z935,Z935⟩,⟨Z1659,Z6446,Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z7202,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4303,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1109,Z5452,Z1109,Z1109⟩,⟨Z1836,(R Z6737 u74 74),Z1836,Z1836⟩,⟨(R Z2770 u125 125),(R Z7366 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4683,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨(R u57 Z1245 57),Z5693,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1981 7),(R (R Z6891 u28 28) u74 74),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),(R Z7729 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z805,Z4954,Z805,Z805⟩,⟨(R (R Z1497 u94 94) u125 125),Z6214,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2295,(R Z7067 u74 74),Z2295,Z2295⟩⟩,⟨⟨Z287,Z4002,Z287,Z287⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5324,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1706,(R Z6534 u28 28),Z1706,Z1706⟩,⟨(R (R Z2637 u52 52) u179 179),Z7233,(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩⟩,⟨⟨(R u65 Z424 65),Z4372,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1143 7),Z5517,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1876,Z6764,Z1876,Z1876⟩,⟨Z2829,(R Z7475 u108 108),Z2829,Z2829⟩⟩,⟨⟨Z632,Z4724,Z632,Z632⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5823,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u71 Z2019 71),Z6916,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7808 u108 108),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3548,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),Z5000,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1582,Z6298,Z1582,Z1582⟩,⟨Z2401,(R Z7094 u74 74),Z2401,Z2401⟩⟩,⟨⟨(R u7 Z309 7),Z4098,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1032,Z5359,Z1032,Z1032⟩,⟨Z1757,Z6610,Z1757,Z1757⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7295,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z499,Z4462,Z499,Z499⟩,⟨Z1182,Z5582,Z1182,Z1182⟩,⟨Z1909,(R Z6802 u108 108),Z1909,Z1909⟩,⟨(R u127 Z2862 127),Z7583,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4791,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5970,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2062,Z6948,Z2062,Z2062⟩,(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3663,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z890 u20 20),Z5204,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6374,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R Z7148 u74 74) u108 108),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z329 71),Z4245,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1072,Z5410,Z1072,Z1072⟩,⟨(R u107 Z1796 107),(R Z6698 u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2732,Z7331,Z2732,Z2732⟩⟩,⟨⟨Z547,Z4535,Z547,Z547⟩,⟨Z1217,Z5641,Z1217,Z1217⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6857,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2911 116),(R Z7633 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z719 7),Z4835,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1423,Z6046,Z1423,Z1423⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6991,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3427,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z772,Z4899,Z772,Z772⟩,⟨Z1461,(R Z6134 u74 74),Z1461,Z1461⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z7048 u74 74),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z943,Z5265,Z943,Z943⟩,⟨(R u1 Z1675 1),Z6462,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7210,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z365 71),Z4308,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1121,Z5484,Z1121,Z1121⟩,⟨Z1848,(R (R Z6744 u74 74) u108 108),Z1848,Z1848⟩,⟨(R u126 Z2806 126),(R Z7384 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z4688,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨(R u121 Z1265 121),Z5698,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1990 7),(R Z6895 u74 74),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R Z7743 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z809 u112 112),Z4975,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1555,Z6234,Z1555,Z1555⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7071 u74 74),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z291,Z4030,Z291,Z291⟩,⟨(R u84 Z1010 84),Z5336,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1718,(R Z6550 u28 28),Z1718,Z1718⟩,⟨(R u116 Z2645 116),Z7242,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4413,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1149 7),Z5526,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1893,Z6768,Z1893,Z1893⟩,⟨Z2838,(R Z7508 u108 108),Z2838,Z2838⟩⟩,⟨⟨Z641,Z4746,Z641,Z641⟩,⟨Z1316,Z5833,Z1316,Z1316⟩,⟨Z2030,Z6920,Z2030,Z2030⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3610,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z859,Z5033,Z859,Z859⟩,⟨(R u127 Z1586 127),Z6322,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u107 Z2438 107),(R Z7112 u74 74),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u7 Z316 7),Z4108,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1046,Z5369,Z1046,Z1046⟩,⟨(R Z1762 u106 106),Z6630,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2703 116),(R Z7303 u108 108),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R Z517 u43 43),Z4482,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1197,Z5592,Z1197,Z1197⟩,⟨Z1920,(R Z6814 u108 108),Z1920,Z1920⟩,⟨(R u127 Z2868 127),(R Z7589 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z680,Z4796,Z680,Z680⟩,⟨Z1373,(R Z5990 u28 28),Z1373,Z1373⟩,⟨Z2075,(R Z6961 u28 28),Z2075,Z2075⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3689,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z897,Z5219,Z897,Z897⟩,⟨Z1637,Z6390,Z1637,Z1637⟩,⟨(R u57 Z2512 57),(R Z7162 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4256,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1076,Z5419,Z1076,Z1076⟩,⟨(R u107 Z1808 107),Z6718,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7338,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z553,Z4546,Z553,Z553⟩,⟨Z1222,Z5650,Z1222,Z1222⟩,⟨Z1957,(R Z6865 u108 108),Z1957,Z1957⟩,⟨(R u116 Z2921 116),(R (R Z7648 u28 28) u108 108),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u7 Z725 7),Z4843,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1427,(R Z6062 u28 28),Z1427,Z1427⟩,⟨(R u121 Z2128 121),(R Z6996 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3445,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z779,Z4933,Z779,Z779⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6150 u74 74),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u48 (R u42 Z2254 42) 48),(R Z7056 u74 74),(R u48 (R u42 Z2254 42) 48),(R u48 (R u42 Z2254 42) 48)⟩⟩,⟨⟨Z268,Z3974,Z268,Z268⟩,⟨(R u84 Z952 84),Z5301,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1692 65),Z6490,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2602 116),Z7219,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4323,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1127 u94 94),Z5496,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u116 Z1856 116),Z6751,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u126 Z2813 126),(R Z7413 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z615,Z4704,Z615,Z615⟩,⟨(R u121 Z1274 121),Z5705,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1996 7),(R Z6900 u74 74),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7754 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),Z4985,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1564,(R Z6254 u28 28),Z1564,Z1564⟩,⟨Z2334,(R (R Z7078 u74 74) u108 108),Z2334,Z2334⟩⟩,⟨⟨Z295,Z4042,Z295,Z295⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5344,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u42 Z1726 42),Z6570,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2652,(R Z7252 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u42 Z450 42),Z4422,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u71 Z1165 71),Z5530,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1897,(R Z6775 u108 108),Z1897,Z1897⟩,⟨(R Z2851 u63 63),(R Z7542 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z649,Z4772,Z649,Z649⟩,⟨(R (R Z1340 u74 74) u94 94),Z5858,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2042,Z6926,Z2042,Z2042⟩,(R u127 Z3247 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3635,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,Z5044,Z873,Z873⟩,⟨(R u127 Z1594 127),Z6338,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z7122 u74 74),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4116,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1053,Z5393,Z1053,Z1053⟩,⟨Z1771,Z6654,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7319,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u107 Z523 107),Z4494,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1205 u20 20),Z5602,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1924,Z6834,Z1924,Z1924⟩,⟨Z2888,(R (R Z7593 u28 28) u108 108),Z2888,Z2888⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4811,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1384,Z6006,Z1384,Z1384⟩,⟨(R Z2080 u112 112),(R Z6972 u28 28),(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3321⟩⟩,⟨⟨⟨Z185,Z3752,Z185,Z185⟩,⟨(R u84 Z904 84),Z5235,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1649,(R Z6410 u28 28),Z1649,Z1649⟩,⟨(R u57 Z2522 57),Z7177,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4282,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1088,Z5438,Z1088,Z1088⟩,⟨Z1820,Z6726,Z1820,Z1820⟩,⟨Z2751,Z7347,Z2751,Z2751⟩⟩,⟨⟨Z561,Z4631,Z561,Z561⟩,⟨(R u84 Z1226 84),Z5659,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1969,Z6877,Z1969,Z1969⟩,⟨(R u57 Z2939 57),(R Z7674 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4847,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u84 Z1431 84),Z6078,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u42 Z2151 42),(R Z7018 u108 108),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38466 ok38466)
