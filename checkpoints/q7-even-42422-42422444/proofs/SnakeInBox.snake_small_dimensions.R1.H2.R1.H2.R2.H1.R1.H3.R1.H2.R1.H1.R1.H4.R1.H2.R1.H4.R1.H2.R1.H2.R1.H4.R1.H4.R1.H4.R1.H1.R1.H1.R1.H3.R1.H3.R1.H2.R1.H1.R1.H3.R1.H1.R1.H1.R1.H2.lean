import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s18033 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 1080963974583681078) (lf 1138821) (lf 1138821)) (node (lf 105015642742935) (lf 765702105733611556) (lf 105015642742935) (lf 105015642742935)) (lf 7986798679) (lf 1035945572240769110)) (node (node (lf 10268876947) (lf 105561572606016) (lf 10268876947) (lf 10268876947)) (node (lf 15235326147) (lf 909831590682116158) (lf 15235326147) (lf 15235326147)) (lf 3227973) (lf 7379562406379015110684)) (node (node (lf 12013838499) (lf 123151745499212) (lf 12013838499) (lf 12013838499)) (lf 66526963769417) (lf 85771235967004) (lf 900814488306401324)) (node (node (lf 8707709976289488486540) (lf 8855464099248444571744) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1892581) (lf 125353654730852) (lf 900818889976905780))) (node (node (node (lf 11074117765) (lf 1035937872303685690) (lf 11074117765) (lf 11074117765)) (node (lf 12953526453) (lf 855760899175350284) (lf 12953526453) (lf 12953526453)) (lf 2105581) (lf 1035953268822163556)) (node (node (lf 100615985504407) (lf 1035933474525855808) (lf 100615985504407) (lf 100615985504407)) (lf 181425459003467) (lf 3441003) (lf 900805695837372444)) (node (node (lf 11611185285) (lf 125352782102604) (lf 11611185285) (lf 11611185285)) (lf 69825364451415) (lf 12080627764) (lf 900814491930394668)) (node (node (lf 167130062790700) (lf 126452293779558) (lf 167130062790700) (lf 167130062790700)) (lf 16175177901) (lf 94568201273388) (lf 1080962874132348980))) (node (node (node (lf 95118293049477) (lf 7114276922) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953559197) (lf 855765298966937620) (lf 12953559197) (lf 12953559197)) (lf 3449251) (lf 8855211860285916020764)) (node (node (lf 1269787) (lf 963880279876485192) (lf 1269787) (lf 1269787)) (lf 62128917192781) (lf 3473785) (lf 1026906483659063324)) (node (node (lf 11879637129) (lf 8412724221582542372950) (lf 11879637129) (lf 11879637129)) (lf 6510223393) (lf 105562445021248) (lf 8855446056262632734764)) (node (node (lf 3959857203) (lf 2056328) (lf 3959857203) (lf 3959857203)) (lf 16175194321) (lf 100065759707190) (lf 8412580088802280210486))) (node (node (node (lf 9731940489) (lf 900825483691229248) (lf 9731940489) (lf 9731940489)) (node (lf 1581121) (lf 104459510726688) (lf 1581121) (lf 1581121)) (lf 3424565) (lf 819740900128636956)) (node (node (lf 86321998758028) (lf 1035937872572366920) (lf 86321998758028) (lf 86321998758028)) (lf 14430134467) (lf 1245274) (lf 1080949680932519964)) (node (node (lf 58827831877675) (lf 125351439925338) (lf 58827831877675) (lf 58827831877675)) (lf 1876069) (lf 136348770959436) (lf 98961147248692)) (node (node (lf 103915996881045) (lf 1130534359763107882) (lf 103915996881045) (lf 103915996881045)) (lf 2023603) (lf 1008916277895102536) (lf 963870384271835190)))) (node (node (node (node (lf 1204363) (lf 105559156588602) (lf 1204363) (lf 1204363)) (node (lf 9076626847213796245654) (lf 1507464) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16577781975) (lf 117657945751638)) (node (node (lf 86321931657349) (lf 8855401031261475225664) (lf 86321931657349) (lf 86321931657349)) (node (lf 13490495683) (lf 15973417070) (lf 13490495683) (lf 13490495683)) (lf 3359063) (lf 8265006121918684200988)) (node (node (lf 12013887651) (lf 131948912263244) (lf 12013887651) (lf 12013887651)) (lf 52232909840411) (lf 11543199788) (lf 94565114003500)) (node (node (lf 11879702695) (lf 1035951068054077536) (lf 11879702695) (lf 11879702695)) (lf 1974501) (lf 1117024658312331376) (lf 1026919677798481972))) (node (node (node (lf 13221798021) (lf 109959619084346) (lf 13221798021) (lf 13221798021)) (node (lf 16711622837) (lf 7453250294686092181516) (lf 16711622837) (lf 16711622837)) (lf 69826438225983) (lf 126454038610022)) (node (node (lf 819742003801809042) (lf 109957203198024) (lf 819742003801809042) (lf 819742003801809042)) (lf 113263322349706) (lf 3408241) (lf 1026906483658948636)) (node (node (lf 15369281669) (lf 126452293746764) (lf 15369281669) (lf 15369281669)) (lf 123160269340830) (lf 100064886997046) (lf 1026915279751970860)) (node (node (lf 132504104607919) (lf 131949851967594) (lf 132504104607919) (lf 132504104607919)) (lf 69826572574827) (lf 94568201568300) (lf 9150593965840568942644))) (node (node (node (lf 774704907278172292) (lf 1026943867054456890) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1564735) (lf 765696601867157530) (lf 1564735) (lf 1564735)) (lf 3195149) (lf 7084360458003596869660)) (node (node (lf 86871888846986) (lf 109958277054536) (lf 86871888846986) (lf 86871888846986)) (lf 132506252353737) (lf 3416479) (lf 1116978477548650524)) (node (node (lf 1368201) (lf 1008923972731666518) (lf 1368201) (lf 1368201)) (lf 17181712606) (lf 1080969473014235200) (lf 1026915281496997932)) (node (node (lf 12148170899) (lf 138004682309742) (lf 12148170899) (lf 12148170899)) (lf 16175177905) (lf 117657945423930) (lf 7896107283534492270646))) (node (node (node (lf 14026940553) (lf 8412616123096857378880) (lf 14026940553) (lf 14026940553)) (node (lf 1441187619047604256) (lf 765702102512386084) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 3424567) (lf 8855256896282189807644)) (node (node (lf 103364630315148) (lf 109959619362888) (lf 103364630315148) (lf 103364630315148)) (lf 14094467220) (lf 10201686122) (lf 810742496966901804)) (node (node (lf 94569476931722) (lf 126450951569498) (lf 94569476931722) (lf 94569476931722)) (lf 15369789637) (lf 125353654517850) (lf 7379562419573154644020)) (node (node (lf 846776247694688404) (lf 138002266783818) (lf 846776247694688404) (lf 846776247694688404)) (lf 1859795) (lf 109961364357192) (lf 1080963973643976758)))) (node (node (node (node (lf 1597587) (lf 105560230330426) (lf 1597587) (lf 1597587)) (node (lf 101717107974297) (lf 1071971069651173456) (lf 101717107974297) (lf 101717107974297)) (lf 206716307161176) (lf 131951596798042)) (node (node (lf 10268876933) (lf 1035933474257322048) (lf 10268876933) (lf 10268876933)) (node (lf 15369543813) (lf 999903577189843006) (lf 15369543813) (lf 15369543813)) (lf 3424613) (lf 8855301932278463594524)) (node (node (lf 55528894341157) (lf 1035951066443415628) (lf 55528894341157) (lf 55528894341157)) (lf 794701) (lf 1080958477897957420) (lf 864785691555921964)) (node (node (lf 12819226795) (lf 1035953265735155812) (lf 12819226795) (lf 12819226795)) (lf 2040049) (lf 900805697582202908) (lf 1116991671688069172))) (node (node (node (lf 1155211) (lf 126450682921018) (lf 1155211) (lf 1155211)) (node (lf 16711622809) (lf 101164465717260) (lf 16711622809) (lf 16711622809)) (lf 17249018097) (lf 131951596912752)) (node (node (lf 963870386419851410) (lf 109958276939848) (lf 963870386419851410) (lf 963870386419851410)) (lf 14966989007) (lf 3359091) (lf 1116978477548535836)) (node (node (lf 125906229436549) (lf 1117024657037197388) (lf 125906229436549) (lf 125906229436549)) (lf 1843297) (lf 100064887291958) (lf 94566456328236)) (node (node (lf 106114751766673) (lf 16845553800) (lf 106114751766673) (lf 106114751766673)) (lf 131957436235950) (lf 100065759150134) (lf 1116991672091082804))) (node (node (node (lf 1695889) (lf 125352782102586) (lf 1695889) (lf 1695889)) (node (lf 69823216705591) (lf 855785094605422618) (lf 69823216705591) (lf 69823216705591)) (lf 3277089) (lf 8855247889082935050268)) (node (node (lf 18143888236565) (lf 8412724213885960978504) (lf 18143888236565) (lf 18143888236565)) (lf 1080978823360086160) (lf 3441023) (lf 8855446047466539712540)) (node (node (lf 1515685) (lf 1080981565830152278) (lf 1515685) (lf 1515685)) (lf 6913040483) (lf 737356) (lf 94566456573996)) (node (node (lf 1482805) (lf 1130534358689366042) (lf 1482805) (lf 1482805)) (lf 974947) (lf 10201579578) (lf 8855337975369133785142))) (node (node (node (lf 14161191059) (lf 963875879145537600) (lf 14161191059) (lf 14161191059)) (node (lf 869299194305118384) (lf 828759099868315690) (lf 869299194305118384) (lf 869299194305118384)) (lf 3473723) (lf 900805692213379100)) (node (node (lf 12819095703) (lf 117653784674380) (lf 12819095703) (lf 12819095703)) (lf 135254830145746) (lf 864776899690758172) (lf 7084369473998944649260)) (node (node (lf 26941055131661) (lf 131948912394330) (lf 26941055131661) (lf 26941055131661)) (lf 1892455) (lf 131950724382810) (lf 8486367063997741006900)) (node (node (lf 1396180759832092722) (lf 16846274670) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 2023543) (lf 125354526933068) (lf 1008906379203444790)))) (node (node (node (node (lf 10000343173) (lf 109956263641146) (lf 10000343173) (lf 10000343173)) (node (lf 136902151184567) (lf 6272586616372495335436) (lf 136902151184567) (lf 136902151184567)) (lf 140754200477880) (lf 1035951069798908000)) (node (node (lf 12147925125) (lf 105561572720704) (lf 12147925125) (lf 12147925125)) (node (lf 114912455598217) (lf 999913472794493008) (lf 114912455598217) (lf 114912455598217)) (lf 3408231) (lf 8265042150715703230492)) (node (node (lf 99517413499043) (lf 123153758814284) (lf 99517413499043) (lf 99517413499043)) (lf 1826911) (lf 98965375254580) (lf 900814489514475564)) (node (node (lf 16040583343) (lf 125352782151780) (lf 16040583343) (lf 16040583343)) (lf 61030076604459) (lf 1116978479696379932) (lf 1008905279020679220))) (node (node (node (lf 1155085) (lf 8456339514) (lf 1155085) (lf 1155085)) (node (lf 1414164371814629402) (lf 84672327663636) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 17248952513) (lf 774704902915325980)) (node (node (lf 84122707067016) (lf 963880277460566088) (lf 84122707067016) (lf 84122707067016)) (lf 16040845519) (lf 3375481) (lf 8486466129995403804700)) (node (node (lf 15503646887) (lf 1035945568885227606) (lf 15503646887) (lf 15503646887)) (lf 53332690018385) (lf 9329000506) (lf 94565114265644)) (node (node (lf 132504104607889) (lf 138000118906922) (lf 132504104607889) (lf 132504104607889)) (lf 62129856716849) (lf 963870386016665654) (lf 1026920777309962294))) (node (node (node (lf 1433759) (lf 131948912394298) (lf 1433759) (lf 1433759)) (node (lf 105565935550638) (lf 8781505947684724785178) (lf 105565935550638) (lf 105565935550638)) (lf 3260721) (lf 7084369465202851627036)) (node (node (lf 18143888187405) (lf 1008916276150272072) (lf 18143888187405) (lf 18143888187405)) (lf 6107619411) (lf 10201686074) (lf 8855473069064303984668)) (node (node (lf 1450121) (lf 123152416637018) (lf 1450121) (lf 1450121)) (lf 15369789603) (lf 125353654517836) (lf 819754094268170292)) (node (node (lf 169328347742228) (lf 2056358) (lf 169328347742228) (lf 169328347742228)) (lf 1666396739890462770) (lf 105563317846080) (lf 1026920777310109750))) (node (node (node (lf 14161240211) (lf 1035933474257207360) (lf 14161240211) (lf 14161240211)) (node (lf 1153027620231119024) (lf 8781505956480817807402) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 3440961) (lf 1026906483658801180)) (node (node (lf 158333969637404) (lf 117654858416204) (lf 158333969637404) (lf 158333969637404)) (lf 135254830145686) (lf 123155772080156) (lf 819749697295401004)) (node (node (lf 97318390243469) (lf 131949851967578) (lf 97318390243469) (lf 97318390243469)) (lf 196820501119079) (lf 123154631311456) (lf 900818887560986676)) (node (node (lf 105015777091735) (lf 9933226004) (lf 105015777091735) (lf 105015777091735)) (lf 8121147447) (lf 10201579596) (lf 1026920779055136822))))) (node (node (node (node (node (lf 1204357) (lf 1116992771602710582) (lf 1204357) (lf 1204357)) (node (lf 135802505322647) (lf 792723703497883684) (lf 135802505322647) (lf 135802505322647)) (lf 7986798647) (lf 117657945587798)) (node (node (lf 99516339626131) (lf 8265105220901695832128) (lf 99516339626131) (lf 99516339626131)) (node (lf 1613893) (lf 936853188446388286) (lf 1613893) (lf 1613893)) (lf 3457353) (lf 864776895462899740)) (node (node (lf 15235063971) (lf 125351037190220) (lf 15235063971) (lf 15235063971)) (lf 6376087627) (lf 1080949681804935196) (lf 94563100737580)) (node (node (lf 8707709974640019669132) (lf 9150612004428334268512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1974503) (lf 1117019160754192486) (lf 963869282075770932))) (node (node (node (lf 13221601413) (lf 109958276907066) (lf 13221601413) (lf 13221601413)) (node (lf 106115288703129) (lf 9395503116) (lf 106115288703129) (lf 106115288703129)) (lf 2105533) (lf 125354526982244)) (node (node (lf 118209782161559) (lf 1080969471202246720) (lf 118209782161559) (lf 118209782161559)) (lf 113263322349706) (lf 3457387) (lf 963856087936237596)) (node (node (lf 15369347237) (lf 126450951569484) (lf 15369347237) (lf 15369347237)) (lf 123710025162959) (lf 98965375664180) (lf 963864884029259820)) (node (node (lf 167133284139057) (lf 9150666050922397696102) (lf 167133284139057) (lf 167133284139057)) (lf 15906676909) (lf 1008900884732313644) (lf 1116991671688183860))) (node (node (node (lf 702640716170477700) (lf 131948912263226) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12685058221) (lf 101166882144304) (lf 12685058221) (lf 12685058221)) (lf 3482023) (lf 774704906270769180)) (node (node (lf 50031738724379) (lf 1008916274136957000) (lf 50031738724379) (lf 50031738724379)) (lf 62128917192777) (lf 3539321) (lf 1035913683048022044)) (node (node (lf 1450151) (lf 8486511197877514797142) (lf 1450151) (lf 1450151)) (lf 53332287299617) (lf 105562445135936) (lf 1008900882987483180)) (node (node (lf 3959873587) (lf 138002266390602) (lf 3959873587) (lf 3959873587)) (lf 16175194289) (lf 105563317338170) (lf 864791191127326774))) (node (node (node (lf 11879456909) (lf 7896107289032050409536) (lf 11879456909) (lf 11879456909)) (node (lf 35738356162593) (lf 999903577189629984) (lf 35738356162593) (lf 35738356162593)) (lf 3473717) (lf 8264961085922410414108)) (node (node (lf 103364630364308) (lf 8855473093253559795784) (lf 103364630364308) (lf 103364630364308)) (lf 14161584277) (lf 10201686106) (lf 1116978477951549468)) (node (node (lf 163831125213227) (lf 1080989262411497562) (lf 163831125213227) (lf 163831125213227)) (lf 195719848542276) (lf 117657073336406) (lf 98962086772788)) (node (node (lf 846777897163571364) (lf 1130514568956166192) (lf 846777897163571364) (lf 846777897163571364)) (lf 2056419) (lf 1026930676404617288) (lf 1008906378532306998)))) (node (node (node (node (lf 1335435) (lf 1008911876090232890) (lf 1335435) (lf 1335435)) (node (lf 9076653869361651826838) (lf 12349145176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16577781943) (lf 123155503644762)) (node (node (lf 99516339658901) (lf 963875881829974080) (lf 99516339658901) (lf 99516339658901)) (node (lf 15369543875) (lf 122058139484248) (lf 15369543875) (lf 15369543875)) (lf 3178845) (lf 8412580074508629049372)) (node (node (lf 15235113123) (lf 136347495645260) (lf 15235113123) (lf 15235113123)) (lf 794715) (lf 864785695783780396) (lf 1080958476085575724)) (node (node (lf 12819243183) (lf 1080987063388291168) (lf 12819243183) (lf 12819243183)) (lf 2040037) (lf 136348771008632) (lf 1035926877187440692))) (node (node (node (lf 9731907717) (lf 6040420410) (lf 9731907717) (lf 9731907717)) (node (lf 12953526425) (lf 765688908372852748) (lf 12953526425) (lf 12953526425)) (lf 1720444884563640414) (lf 136349643374698)) (node (node (lf 963857191877664914) (lf 1008916274136842312) (lf 963857191877664914) (lf 963857191877664914)) (lf 44535388921925) (lf 3441009) (lf 1035913683047907356)) (node (node (lf 99517413499013) (lf 131948912394316) (lf 99517413499013) (lf 99517413499013)) (lf 123160269275294) (lf 1008906381418037302) (lf 1035922479140929580)) (node (node (lf 12953460909) (lf 136347898544234) (lf 12953460909) (lf 12953460909)) (lf 69826572574823) (lf 900818891721736244) (lf 1008905281033994292))) (node (node (node (lf 1187979) (lf 123152416636986) (lf 1187979) (lf 1187979)) (node (lf 35738356244535) (lf 855768595756744730) (lf 35738356244535) (lf 35738356244535)) (lf 3227925) (lf 810733699934355484)) (node (node (lf 85772310036618) (lf 1080973869248626760) (lf 85772310036618) (lf 85772310036618)) (lf 123709085524113) (lf 3359103) (lf 85770363420700)) (node (node (lf 11879620745) (lf 8855464093750886432854) (lf 11879620745) (lf 11879620745)) (lf 140752589668560) (lf 105562445430848) (lf 1035922479409578028)) (node (node (lf 12282388643) (lf 16845832342) (lf 12282388643) (lf 12282388643)) (lf 132507057660081) (lf 10201284666) (lf 8265042165009354391606))) (node (node (node (lf 14027202705) (lf 8486403099391829803072) (lf 14027202705) (lf 14027202705)) (node (lf 175926222913568) (lf 792723700276658212) (lf 175926222913568) (lf 175926222913568)) (lf 3522871) (lf 9150404801462079504412)) (node (node (lf 10671579287) (lf 9150666034429723279432) (lf 10671579287) (lf 10671579287)) (lf 1605780) (lf 810733704162213916) (lf 8486313016404165951532)) (node (node (lf 95668988559498) (lf 1080990361923141722) (lf 95668988559498) (lf 95668988559498)) (lf 125909316706469) (lf 126453166162010) (lf 864790089602433076)) (node (node (lf 846777897163456660) (lf 16845832280) (lf 846777897163456660) (lf 846777897163456660)) (lf 1859763) (lf 117657945423948) (lf 1116992771199811638)))) (node (node (node (node (lf 1597603) (lf 1080969471201902650) (lf 1597603) (lf 1597603)) (node (lf 136901614297269) (lf 6272559594774731063308) (lf 136901614297269) (lf 136901614297269)) (lf 25233924214) (lf 136349643374682)) (node (node (lf 12147957909) (lf 105560230543424) (lf 12147957909) (lf 12147957909)) (node (lf 1026930679425286276) (lf 8781650082664010203198) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 3457381) (lf 864776898818342940)) (node (node (lf 11611185315) (lf 123152416637004) (lf 11611185315) (lf 11611185315)) (lf 794653) (lf 1116987274916986924) (lf 864785692495446060)) (node (node (lf 16040452267) (lf 8855473108646722584676) (lf 16040452267) (lf 16040452267)) (lf 1974473) (lf 85772108136476) (lf 98964502839348))) (node (node (node (lf 1269899) (lf 7114162234) (lf 1269899) (lf 1269899)) (node (lf 9150449853405433594008) (lf 855760900920426508) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 17249018081) (lf 136349643423864)) (node (node (lf 84122774184073) (lf 1080973869248512072) (lf 84122774184073) (lf 84122774184073)) (lf 16040730831) (lf 3391859) (lf 85770363306012)) (node (node (lf 8412526040113556504708) (lf 131949851967564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6510338137) (lf 105562444922938) (lf 8412679162496524402732)) (node (node (lf 132504104607917) (lf 137999045165082) (lf 132504104607917) (lf 132504104607917)) (lf 131957436039342) (lf 864791194214334518) (lf 900819985864540214))) (node (node (node (lf 1302667) (lf 126450951569466) (lf 1302667) (lf 1302667)) (node (lf 106115691372719) (lf 7453340374375221149722) (lf 106115691372719) (lf 106115691372719)) (lf 3293473) (lf 9150395794262824747036)) (node (node (lf 18143888236557) (lf 8486511190180933402696) (lf 18143888236557) (lf 18143888236557)) (lf 8855446076609906933904) (lf 3539327) (lf 9150593952646429409308)) (node (node (lf 1351817) (lf 1080981566769725526) (lf 1351817) (lf 1351817)) (lf 7181475939) (lf 9328869452) (lf 1080958477025542188)) (node (node (lf 169328347856932) (lf 138002265882656) (lf 169328347856932) (lf 169328347856932)) (lf 974899) (lf 900825488791502912) (lf 900819989488533558))) (node (node (node (lf 10403111059) (lf 105559156686912) (lf 10403111059) (lf 10403111059)) (node (lf 9445602264933595545776) (lf 792726998811541546) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 3522875) (lf 85767007715356)) (node (node (lf 14966579351) (lf 1008923970718318668) (lf 14966579351) (lf 14966579351)) (lf 122060220809366) (lf 85771235721244) (lf 7379517379178834346028)) (node (node (lf 24741897609229) (lf 136347495776346) (lf 24741897609229) (lf 24741897609229)) (lf 1612353545167495266) (lf 136348770959450) (lf 8855301945472603127860)) (node (node (lf 170432221601842) (lf 1130525565817438282) (lf 170432221601842) (lf 170432221601842)) (lf 8523817079) (lf 10201415756) (lf 8855446061760190873654)))) (node (node (node (node (lf 11074084997) (lf 963880277192015930) (lf 11074084997) (lf 11074084997)) (node (lf 12416639129) (lf 7010456379322219577356) (lf 12416639129) (lf 12416639129)) (lf 2105595) (lf 1080987066072694880)) (node (node (lf 6641530511650192507012) (lf 1008911876761583680) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 13490495625) (lf 3424615) (lf 8486403079600620503068)) (node (node (lf 125905692565667) (lf 125351439925324) (lf 125905692565667) (lf 125905692565667)) (lf 53332690034775) (lf 98965375369268) (lf 8265042159511796252716)) (node (node (lf 8781505959783715651750) (lf 1080989263351119972) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1630363545429098570) (lf 85772108546076) (lf 1026919677798596660))) (node (node (node (lf 42334217805837) (lf 1080981565829988410) (lf 42334217805837) (lf 42334217805837)) (node (lf 1414162721943142426) (lf 765693303332274196) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 17248821441) (lf 774704903854850076)) (node (node (lf 101165338640532) (lf 8265105225299742343240) (lf 101165338640532) (lf 101165338640532)) (lf 1712209) (lf 3408249) (lf 963856089278496796)) (node (node (lf 1035927981531652258) (lf 1080981565830021206) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 53332690018337) (lf 131950724382778) (lf 1080958476085837868)) (node (node (lf 8855301943827497320592) (lf 138000521560112) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 202317723713616) (lf 100065759412278) (lf 100062672142390))) (node (node (node (lf 1695903) (lf 136347495776314) (lf 1695903) (lf 1695903)) (node (lf 105565935550622) (lf 104465953177632) (lf 105565935550622) (lf 105565935550622)) (lf 3309873) (lf 7379517370382741323804)) (node (node (lf 2214830101) (lf 8855464086054305038408) (lf 2214830101) (lf 2214830101)) (lf 1761491) (lf 109961364463688) (lf 1035913684658733084)) (node (node (lf 1515657) (lf 1080987063388209242) (lf 1515657) (lf 1515657)) (lf 15504007363) (lf 868428) (lf 8264961099116549947444)) (node (node (lf 101716973740181) (lf 138002266636362) (lf 101716973740181) (lf 101716973740181)) (lf 2056439) (lf 109961363947592) (lf 100062672289846))) (node (node (node (lf 7748434236364146507923) (lf 105560230428736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1153027620096901296) (lf 855785096081817648) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 3473729) (lf 85769020981276)) (node (node (lf 158336117375009) (lf 1080981565829988428) (lf 158336117375009) (lf 158336117375009)) (lf 53332287348809) (lf 1008892087766876188) (lf 8855256905078282829868)) (node (node (lf 6936768500368374268044) (lf 136347898544218) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16040911015) (lf 1080987065200279648) (lf 8265042163909842763828)) (node (node (lf 135802505339063) (lf 84672462782490) (lf 135802505339063) (lf 135802505339063)) (lf 8523800679) (lf 117657945456726) (lf 1035927978309894198))))) (node (node (node (node (node (lf 1335429) (lf 900825483422728250) (lf 1335429) (lf 1335429)) (node (lf 7010591510958326464662) (lf 792727002032767018) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16712130775) (lf 1080981568514555990)) (node (node (lf 10537312403) (lf 8486466149786613104704) (lf 10537312403) (lf 10537312403)) (node (lf 55530505183301) (lf 1071961177267748926) (lf 55530505183301) (lf 55530505183301)) (lf 3162443) (lf 7896071240443822080028)) (node (node (lf 11476983971) (lf 126450683035724) (lf 11476983971) (lf 11476983971)) (lf 6376087579) (lf 1116978478823964700) (lf 94564040261676)) (node (node (lf 8707709976289488437388) (lf 1026943868799320160) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 2040039) (lf 131950724382826) (lf 98962086920244))) (node (node (node (lf 11074183301) (lf 1080973869248479290) (lf 11074183301) (lf 11074183301)) (node (lf 136902151184565) (lf 738667310608580620) (lf 136902151184565) (lf 136902151184565)) (lf 1941693) (lf 1080989265095950436)) (node (node (lf 118209782145171) (lf 105561572851776) (lf 118209782145171) (lf 118209782145171)) (lf 13826089098) (lf 3285391) (lf 85767947386908)) (node (node (lf 12148056197) (lf 1080990361923141708) (lf 12148056197) (lf 12148056197)) (lf 123710025162911) (lf 864791193341919286) (lf 94564040409132)) (node (node (lf 11879702701) (lf 1117019159881777254) (lf 11879702701) (lf 11879702701)) (lf 131957302001836) (lf 1026915283241828396) (lf 98964502954036))) (node (node (node (lf 774698310208405636) (lf 136347495645242) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12685058205) (lf 12349259864) (lf 12685058205) (lf 12685058205)) (lf 3547567) (lf 6715425576528734748700)) (node (node (lf 711654513434574986) (lf 1026930672914874440) (lf 711654513434574986) (lf 711654513434574986)) (lf 123709085573321) (lf 3187075) (lf 85769021243420)) (node (node (lf 12416508041) (lf 1008923971389489238) (lf 12416508041) (lf 12416508041)) (lf 140752589668560) (lf 1008911878976176192) (lf 1026915280154820652)) (node (node (lf 12282405043) (lf 138002669043792) (lf 12282405043) (lf 12282405043)) (lf 132507191877809) (lf 109961363914810) (lf 9150449851752004452406))) (node (node (node (lf 14026940557) (lf 900825484630753344) (lf 14026940557) (lf 14026940557)) (node (lf 175926223028272) (lf 1071961172301299744) (lf 175926223028272) (lf 175926223028272)) (lf 3522869) (lf 8412535038512355262492)) (node (node (lf 103364630364300) (lf 1035937873914544200) (lf 103364630364300) (lf 103364630364300)) (lf 1720516) (lf 123155503997024) (lf 7379508371979579588652)) (node (node (lf 783720904639398026) (lf 1117018059967332442) (lf 783720904639398026) (lf 783720904639398026)) (lf 195719848542244) (lf 15033172058) (lf 1008905279020417076)) (node (node (lf 846777897163571348) (lf 1130534360165761072) (lf 846777897163571348) (lf 846777897163571348)) (lf 2056403) (lf 1080973871933161544) (lf 1026920777310224438)))) (node (node (node (node (lf 1597579) (lf 1026926274868150330) (lf 1597579) (lf 1597579)) (node (lf 106115288719541) (lf 122058139828318) (lf 106115288719541) (lf 106115288719541)) (lf 16577650871) (lf 125354526933082)) (node (node (lf 10537345173) (lf 1008911876090445888) (lf 10537345173) (lf 10537345173)) (node (lf 15369576645) (lf 936853182003937342) (lf 15369576645) (lf 15369576645)) (lf 3375461) (lf 8486367050803601473564)) (node (node (lf 8338730055520019054755) (lf 8456454220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 745549) (lf 11543461932) (lf 94566456180780)) (node (node (lf 16040468655) (lf 9150666047623862812768) (lf 16040468655) (lf 16040468655)) (lf 1876169) (lf 774704908015599644) (lf 98963160662068))) (node (node (node (lf 13490135177) (lf 123151745384506) (lf 13490135177) (lf 13490135177)) (node (lf 16711688377) (lf 792710506137124876) (lf 16711688377) (lf 16711688377)) (lf 1720444884563640382) (lf 10201579626)) (node (node (lf 963870386017198226) (lf 1026930672914759752) (lf 963870386017198226) (lf 963870386017198226)) (lf 5436448843) (lf 3457393) (lf 85769021128732)) (node (node (lf 125906229502117) (lf 136347495776332) (lf 125906229502117) (lf 125906229502117)) (lf 1008928926440472734) (lf 100064887128118) (lf 94565114150956)) (node (node (lf 11879686289) (lf 1117024657439916144) (lf 11879686289) (lf 11879686289)) (lf 69826438324327) (lf 98966247669812) (lf 8855473082258443518004))) (node (node (node (lf 1302673) (lf 1080987063388209210) (lf 1302673) (lf 1302673)) (node (lf 69823350956091) (lf 10335027226) (lf 69823350956091) (lf 69823350956091)) (lf 3211553) (lf 810733700873879580)) (node (node (lf 86871821664394) (lf 1117002666804461640) (lf 86871821664394) (lf 86871821664394)) (lf 132506252353681) (lf 3383707) (lf 8412724189696705167388)) (node (node (lf 1450149) (lf 1026938371241181270) (lf 1450149) (lf 1450149)) (lf 17181712592) (lf 117661166649416) (lf 1035922480751755308)) (node (node (lf 12282388627) (lf 138004682424430) (lf 12282388627) (lf 12282388627)) (lf 141303419117745) (lf 123155503644730) (lf 8412616117599299239990))) (node (node (node (lf 10134659219) (lf 900825485704495168) (lf 10134659219) (lf 10134659219)) (node (lf 106115691421873) (lf 1507494) (lf 106115691421873) (lf 106115691421873)) (lf 3359035) (lf 819740902544556060)) (node (node (lf 12819095707) (lf 1080973870188331080) (lf 12819095707) (lf 12819095707)) (lf 12618104422856315822162) (lf 819740903416971292) (lf 810742499382820908)) (node (node (lf 1417261) (lf 1117019159478976602) (lf 1417261) (lf 1417261)) (lf 15369543845) (lf 9329000538) (lf 7896071253637961613364)) (node (node (lf 1499191) (lf 138004682702958) (lf 1499191) (lf 1499191)) (lf 1728691) (lf 10201284684) (lf 100064014581814)))) (node (node (node (node (lf 873787397950750852) (lf 1116998268757737530) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12953526455) (lf 7010429357724455305228) (lf 12953526455) (lf 12953526455)) (lf 206716307161176) (lf 10201579610)) (node (node (lf 10537312389) (lf 1080969471202115648) (lf 10537312389) (lf 10537312389)) (node (lf 1477229061658452036) (lf 13959364688) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 3539301) (lf 900805692481929244)) (node (node (lf 12148056227) (lf 1080987063388209228) (lf 12148056227) (lf 12148056227)) (lf 630813) (lf 819754097556504628) (lf 864785694911365164)) (node (node (lf 12819226791) (lf 1035953267077333092) (lf 12819226791) (lf 12819226791)) (lf 2040009) (lf 85772108251164) (lf 8265105214304626065460))) (node (node (node (lf 1400971) (lf 131948912148538) (lf 1400971) (lf 1400971)) (node (lf 34638576050203) (lf 6272586620770541846548) (lf 34638576050203) (lf 34638576050203)) (lf 17249018049) (lf 6715389547731715719196)) (node (node (lf 101715094462613) (lf 1117002666804346952) (lf 101715094462613) (lf 101715094462613)) (lf 14966972619) (lf 3424627) (lf 963856088204754972)) (node (node (lf 12282290339) (lf 136347898544204) (lf 12282290339) (lf 12282290339)) (lf 6510338129) (lf 9328869434) (lf 1008900880974168108)) (node (node (lf 12953460881) (lf 16845439008) (lf 12953460881) (lf 12953460881)) (lf 131407076245678) (lf 900819991233364022) (lf 100061598400566))) (node (node (node (lf 1433739) (lf 1080990361923141690) (lf 1433739) (lf 1433739)) (node (lf 106115691372703) (lf 855768597501820954) (lf 106115691372703) (lf 106115691372703)) (lf 3195179) (lf 810733703289798684)) (node (node (lf 2214830107) (lf 1008916274808094792) (lf 2214830107) (lf 2214830107)) (lf 1080987069898621072) (lf 1138764) (lf 1008892086894460956)) (node (node (lf 12416589961) (lf 1026943867054456922) (lf 12416589961) (lf 12416589961)) (lf 7181492323) (lf 15033172044) (lf 7379517383576880857140)) (node (node (lf 169328347856916) (lf 138001058660388) (lf 169328347856916) (lf 169328347856916)) (lf 811059) (lf 963875883574804544) (lf 100061598548022))) (node (node (node (lf 12013723795) (lf 1008911876090331200) (lf 12013723795) (lf 12013723795)) (node (lf 1153027620231151800) (lf 855785095679164458) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 3375425) (lf 85767947239452)) (node (node (lf 14966841503) (lf 1026938369496236108) (lf 14966841503) (lf 14966841503)) (lf 1108007568553951382) (lf 963856091493089308) (lf 819749695282135084)) (node (node (lf 26941055082509) (lf 8456585306) (lf 26941055082509) (lf 26941055082509)) (lf 1612353545167495266) (lf 1032282) (lf 900818886621462580)) (node (node (lf 101717107957911) (lf 1130534361910591562) (lf 101717107957911) (lf 101717107957911)) (lf 8121147495) (lf 131951596798028) (lf 8486529194683838267446)))) (node (node (node (node (lf 13221568645) (lf 1008916274136809530) (lf 13221568645) (lf 13221568645)) (node (lf 16711622839) (lf 84671790792716) (lf 16711622839) (lf 16711622839)) (lf 2056429) (lf 1117015863091724384)) (node (node (lf 100615582834835) (lf 8855464081656258527296) (lf 100615582834835) (lf 100615582834835)) (lf 1663051) (lf 3457383) (lf 900805694495195164)) (node (node (lf 125906229436579) (lf 1080989262411497548) (lf 125906229436579) (lf 125906229436579)) (lf 69825498701915) (lf 123157382692916) (lf 8412616112101741101100)) (node (node (lf 1450033) (lf 1080990361923174502) (lf 1450033) (lf 1450033)) (lf 1630363545429098538) (lf 900814493675225132) (lf 1035926877187555380))) (node (node (node (lf 147337511141389) (lf 123151745499194) (lf 147337511141389) (lf 147337511141389)) (node (lf 12953559221) (lf 855765297221861396) (lf 12953559221) (lf 12953559221)) (lf 1157561459784024256) (lf 8412490002516081475612)) (node (node (lf 101165338640520) (lf 8486466154184659615816) (lf 101165338640520) (lf 101165338640520)) (lf 53331750395977) (lf 3424633) (lf 963856090620674076)) (node (node (lf 11208532105) (lf 1117010363385856086) (lf 11208532105) (lf 11208532105)) (lf 53332689952801) (lf 136348770959418) (lf 1116987273641672748)) (node (node (lf 1466419) (lf 16845832328) (lf 1466419) (lf 1466419)) (lf 202317723713584) (lf 1026920780799967286) (lf 1116992771199549494))) (node (node (node (lf 1695919) (lf 8456585274) (lf 1695919) (lf 1695919)) (node (lf 105565935485086) (lf 114361557975072) (lf 105565935485086) (lf 105565935485086)) (lf 3375413) (lf 819740899189112860)) (node (node (lf 2214830093) (lf 9150611991234194735176) (lf 2214830093) (lf 2214830093)) (lf 1728707) (lf 10201686092) (lf 1080949679992946716)) (node (node (lf 828759099600830600) (lf 1117015860944044122) (lf 828759099600830600) (lf 828759099600830600)) (lf 15504007331) (lf 9329000524) (lf 819754096684089396)) (node (node (lf 99517816152213) (lf 138004682555502) (lf 99517816152213) (lf 99517816152213)) (lf 2023651) (lf 963880281621315656) (lf 963870381855916086))) (node (node (node (lf 1220629) (lf 1080969471202000960) (lf 1220629) (lf 1220629)) (node (lf 13624713411) (lf 936849889374634032) (lf 13624713411) (lf 13624713411)) (lf 3522881) (lf 1080949679992553500)) (node (node (lf 1297089473536073756) (lf 1117010363385823308) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 66526963769431) (lf 1026906486276390940) (lf 819749698637578284)) (node (node (lf 8707709976289488486564) (lf 8486529217773582450784) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1108016365720846502) (lf 123154631475296) (lf 8412616116499787612212)) (node (node (lf 101717107859607) (lf 96767090688048) (lf 101717107859607) (lf 101717107859607)) (lf 8523800663) (lf 1008923974476496982) (lf 1080963973644107830))))) (node (node (node (node (node (lf 1597573) (lf 105558217064506) (lf 1597573) (lf 1597573)) (node (lf 9076653869361651925158) (lf 104465953783870) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16712130743) (lf 1117010365533585494)) (node (node (lf 12147925139) (lf 963875880487796800) (lf 12147925139) (lf 12147925139)) (node (lf 178125984563269) (lf 1507416) (lf 178125984563269) (lf 178125984563269)) (lf 3244363) (lf 864776896402423836)) (node (node (lf 15235080355) (lf 7114276940) (lf 15235080355) (lf 15235080355)) (lf 6107521051) (lf 85771236130844) (lf 1008900880973905964)) (node (node (lf 11879702699) (lf 8855473106447699329120) (lf 11879702699) (lf 11879702699)) (lf 1892553) (lf 136348770959466) (lf 1008905279020564532))) (node (node (node (lf 13221666949) (lf 1117002666804314170) (lf 13221666949) (lf 13221666949)) (node (lf 12416622745) (lf 828755799320117260) (lf 12416622745) (lf 12416622745)) (lf 140754267504828) (lf 125354527146084)) (node (node (lf 118209782210711) (lf 1116998269160849472) (lf 118209782210711) (lf 118209782210711)) (lf 13624688778) (lf 3375473) (lf 1008892084881031196)) (node (node (lf 15369412773) (lf 1117019159478976588) (lf 15369412773) (lf 15369412773)) (lf 123160269340878) (lf 109963377180726) (lf 1008900880974053420)) (node (node (lf 12953460911) (lf 1117024657037197418) (lf 12953460911) (lf 12953460911)) (lf 62129856929895) (lf 1116987275789402156) (lf 8412724202890844700724))) (node (node (node (lf 774704907479523466) (lf 8456454202) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12684992669) (lf 12751913022) (lf 12684992669) (lf 12684992669)) (lf 3383707) (lf 810733698726395932)) (node (node (lf 711654513434574986) (lf 1035937872303833160) (lf 711654513434574986) (lf 711654513434574986)) (lf 132506252353743) (lf 3219847) (lf 1080949679992815644)) (node (node (lf 1515687) (lf 8855446079352376918102) (lf 1515687) (lf 1515687)) (lf 15101313232) (lf 105562445267008) (lf 8855464070661142249516)) (node (node (lf 12148170915) (lf 138003608567902) (lf 12148170915) (lf 12148170915)) (lf 16175177937) (lf 10201169978) (lf 900819986133090358))) (node (node (node (lf 11879456905) (lf 8265042170506912530496) (lf 11879456905) (lf 11879456905)) (node (lf 175926223028256) (lf 828755800930730020) (lf 175926223028256) (lf 175926223028256)) (lf 3359031) (lf 819740901202378780)) (node (node (lf 846763051944411276) (lf 1080973869248757832) (lf 846763051944411276) (lf 846763051944411276)) (lf 1720468) (lf 125354527252580) (lf 810742496027377708)) (node (node (lf 95669055742090) (lf 125352782102618) (lf 95669055742090) (lf 95669055742090)) (lf 195719848296484) (lf 123154631229530) (lf 1116991671687921716)) (node (node (lf 828761849185206420) (lf 138001461477438) (lf 828761849185206420) (lf 828761849185206420)) (lf 2056371) (lf 1117002668952191048) (lf 1035927976699183158)))) (node (node (node (node (lf 1335443) (lf 1035933474257109050) (lf 1335443) (lf 1335443)) (node (lf 12416639157) (lf 12751798334) (lf 12416639157) (lf 12416639157)) (lf 2039929) (lf 10201415770)) (node (node (lf 99516071190661) (lf 1026926274868363328) (lf 99516071190661) (lf 99516071190661)) (node (lf 13490495621) (lf 8191291221909447508030) (lf 13490495621) (lf 13490495621)) (lf 3391845) (lf 864776897476165660)) (node (node (lf 1351717) (lf 1026943867054456908) (lf 1351717) (lf 1351717)) (lf 745501) (lf 123156845821996) (lf 7379562415175108132908)) (node (node (lf 11745452199) (lf 1080987064327864416) (lf 11745452199) (lf 11745452199)) (lf 16712081609) (lf 85772107989020) (lf 1080962874132234292))) (node (node (node (lf 900803498022609028) (lf 125351037075514) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 136902151184537) (lf 855785093665898508) (lf 136902151184537) (lf 136902151184537)) (lf 1720444884563509310) (lf 1117024659184746608)) (node (node (lf 963870386419859607) (lf 1035937872303718472) (lf 963870386419859607) (lf 963870386419859607)) (lf 14027448523) (lf 3482023) (lf 1080949679992700956)) (node (node (lf 125905692565637) (lf 8456585292) (lf 125905692565637) (lf 125905692565637)) (lf 122609909481630) (lf 1080963975456096310) (lf 1116987273641558060)) (node (node (lf 16174686381) (lf 137998105640972) (lf 16174686381) (lf 16174686381)) (lf 131957436235982) (lf 98966247784500) (lf 1035926878798266420))) (node (node (node (lf 1433745) (lf 1080989262411497530) (lf 1433745) (lf 1433745)) (node (lf 69823350956087) (lf 7010528444612839030810) (lf 69823350956087) (lf 69823350956087)) (lf 3244321) (lf 8264952078723155656732)) (node (node (lf 1286173) (lf 109959619231816) (lf 1286173) (lf 1286173)) (lf 1080987069898670280) (lf 3408255) (lf 1008892085552283676)) (node (node (lf 12416491657) (lf 1035945570495938646) (lf 12416491657) (lf 12416491657)) (lf 1859683) (lf 1026930675532202056) (lf 1080958476085968940)) (node (node (lf 819754100241744018) (lf 138001058578458) (lf 819754100241744018) (lf 819754100241744018)) (lf 9445818464107209818288) (lf 125354526933050) (lf 900819988146356278))) (node (node (node (lf 10403094675) (lf 900825487046672448) (lf 10403094675) (lf 10403094675)) (node (lf 106115691389105) (lf 12349390936) (lf 106115691389105) (lf 106115691389105)) (lf 3391803) (lf 864776894657544220)) (node (node (lf 14966579355) (lf 1117002667207360584) (lf 14966579355) (lf 14966579355)) (lf 135804653068439) (lf 85771235573788) (lf 819749694074175532)) (node (node (lf 26941055131685) (lf 126452293746778) (lf 26941055131685) (lf 26941055131685)) (lf 1062975421309026468) (lf 16107044954) (lf 864790090541957172)) (node (node (lf 1396180759832092722) (lf 1130534361105285182) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 1126035161941164210) (lf 123155503644748) (lf 8412724203990356328502)))) (node (node (node (node (lf 9463472261) (lf 105561572507706) (lf 9463472261) (lf 9463472261)) (node (lf 106115288719513) (lf 81373255860236) (lf 106115288719513) (lf 106115288719513)) (lf 25233924184) (lf 1026943870544150624)) (node (node (lf 12147990677) (lf 1116998268757950528) (lf 12147990677) (lf 12147990677)) (node (lf 14027399365) (lf 14898937944) (lf 14027399365) (lf 14027399365)) (lf 3359079) (lf 900805693421453340)) (node (node (lf 15369281699) (lf 1117015860944044108) (lf 15369281699) (lf 15369281699)) (lf 1567305452923486236) (lf 109963242962996) (lf 900814488574951468)) (node (node (lf 16040452263) (lf 1080989262411546724) (lf 16040452263) (lf 16040452263)) (lf 1117024664420122824) (lf 85772108382236) (lf 8412679166894570913844))) (node (node (node (lf 1663115) (lf 136347495530554) (lf 1663115) (lf 1663115)) (node (lf 1414164371814629418) (lf 7010456383720266088468) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 17248952545) (lf 7379472334386467536924)) (node (node (lf 828746454143238280) (lf 109959619117128) (lf 828746454143238280) (lf 828746454143238280)) (lf 16040714443) (lf 3252619) (lf 8412679153700431380508)) (node (node (lf 12282355879) (lf 1026938369496268886) (lf 12282355879) (lf 12282355879)) (lf 6510338081) (lf 125353654517818) (lf 1026915279752085548)) (node (node (lf 16174817457) (lf 16845684872) (lf 16174817457) (lf 16174817457)) (lf 1974385) (lf 100065759297590) (lf 1008906378532044854))) (node (node (node (lf 1695883) (lf 1117019159478976570) (lf 1695883) (lf 1695883)) (node (lf 864796144030826654) (lf 8191210137324945391642) (lf 864796144030826654) (lf 864796144030826654)) (lf 3211569) (lf 819740897981153308)) (node (node (lf 15944730714125) (lf 9150593976835685220424) (lf 15944730714125) (lf 15944730714125)) (lf 1728595) (lf 85772108652572) (lf 1026906485403975708)) (node (node (lf 1515697) (lf 1035951066443415642) (lf 1515697) (lf 1515697)) (lf 15369789635) (lf 123154631229516) (lf 819754093328646196)) (node (node (lf 1387137825643986964) (lf 1130534359360454692) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 679987) (lf 1116998270905679936) (lf 1008906378532192310))) (node (node (node (lf 14161207443) (lf 1026926274868248640) (lf 14161207443) (lf 14161207443)) (node (lf 1153027620231151792) (lf 101166478983210) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 3408193) (lf 1008892084880883740)) (node (node (lf 53330676293661) (lf 1035945568885194828) (lf 53330676293661) (lf 53330676293661)) (lf 135254360342678) (lf 85771235835932) (lf 8264961094718503436332)) (node (node (lf 97318390292621) (lf 1117024657037197402) (lf 97318390292621) (lf 97318390292621)) (lf 196820501061730) (lf 9329164378) (lf 7896107282434980642868)) (node (node (lf 105015777091751) (lf 1130534363252768862) (lf 105015777091751) (lf 105015777091751)) (lf 8121147479) (lf 136349643374668) (lf 8855464076158700388406)))) (node (node (node (node (lf 10000375941) (lf 1026930672914726970) (lf 10000375941) (lf 10000375941)) (node (lf 136901614297241) (lf 765688905285763084) (lf 136901614297241) (lf 136901614297241)) (lf 2056381) (lf 123155503890528)) (node (node (lf 118207768879251) (lf 1026926276613275712) (lf 118207768879251) (lf 118207768879251)) (lf 58829979623499) (lf 3391851) (lf 9150485866255372320796)) (node (node (lf 12148121765) (lf 1117018059967332428) (lf 12148121765) (lf 12148121765)) (lf 69825498701911) (lf 1026919680415924276) (lf 900814490588217388)) (node (node (lf 62126769446957) (lf 1117019159479009382) (lf 62126769446957) (lf 62126769446957)) (lf 16175177957) (lf 963864888458526764) (lf 98963160776756))) (node (node (node (lf 95118293082253) (lf 125351037190202) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953559213) (lf 9932374036) (lf 12953559213) (lf 12953559213)) (lf 3318163) (lf 774704904928591900)) (node (node (lf 101165338624136) (lf 963880278534307912) (lf 101165338624136) (lf 101165338624136)) (lf 62127843418185) (lf 3449251) (lf 1008892084881145884)) (node (node (lf 1368229) (lf 117656200626262) (lf 1368229) (lf 1368229)) (lf 6510288929) (lf 9329164346) (lf 8412724198492798189612)) (node (node (lf 3691421747) (lf 138001461084222) (lf 3691421747) (lf 3691421747)) (lf 202317723467824) (lf 100065759543350) (lf 7379562420672666271798))) (node (node (node (lf 927837191354318986) (lf 136347898544186) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 105015575691422) (lf 936853181466918944) (lf 105015575691422) (lf 105015575691422)) (lf 3391797) (lf 7896026204447548293148)) (node (node (lf 86322065875085) (lf 1026930674659786824) (lf 86322065875085) (lf 86322065875085)) (lf 1728659) (lf 117657945858134) (lf 85770363551772)) (node (node (lf 1400875) (lf 123153758814298) (lf 1400875) (lf 1400875)) (lf 1035953273856082082) (lf 131950724382796) (lf 900818886352912436)) (node (node (lf 103916265447573) (lf 1130514568553513002) (lf 103916265447573) (lf 103916265447573)) (lf 2023635) (lf 109961364062280) (lf 8412679167994082541622))) (node (node (node (lf 18522275861) (lf 1116998268757835840) (lf 18522275861) (lf 18522275861)) (node (lf 14161584323) (lf 101166881636400) (lf 14161584323) (lf 14161584323)) (lf 3547567) (lf 85770363158556)) (node (node (lf 11476967587) (lf 117656200593484) (lf 11476967587) (lf 11476967587)) (lf 66526426882121) (lf 1035913685531148316) (lf 864785690750566444)) (node (node (lf 8707655931444491223180) (lf 1026943867457142880) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16711999717) (lf 1117018061242564708) (lf 8486403092794760036404)) (node (node (lf 100617327796375) (lf 91270472073252) (lf 100617327796375) (lf 100617327796375)) (lf 8523800631) (lf 1026938372986011734) (lf 100064014712886))))))
set_option maxRecDepth 524288 in
private def p18033 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10524e1c191161d26e60648a56936302d405448178046096a409c35f07dd203e0c581ba901709140f1480785b60b92266c1c503c5131605a809a879b03cc05443cb879a0f2c213417980c600840bc825a897f062c07a89ee896b03d425a44b780da02c225ac199157d12ce0e0823680ff035c03f44b183a6117c23b8264895f013c026825c894b004c149417f80da02a20bdc17f084a05ea251c19904b901d6007807503ca04ca24ec01f009109fe140827f07dd126e233845c892f02ac105c40d040d081610283e10415124e1fc8b04892312fc25a448b897e126a234c4bf08d1121625f8490889712dc225447f898a121223ec47f08f911ce23f847288cb11fc2324483895e128a22bc4af09391156257848288a312bc24943c3899a0f0a1ecc4cd092d0f162528450878712c41ec431789160c5a184cb0915f10a9e202841882cb00d40b240498062012214ec037054d05ae01a816a82cf00d40b34279806a2ada0b4c03502d1011e0188046818f00cc06340c580660312065c0330195062614e818884e302d4592426f803e010a131c45708a908d613c842304e1065e1d58968831305640aac9bd028209bc0aa89b0828305045858189139506360ba803c831306240a04145938605144ed418982b62c2c4d8414193b205044d98145139d050658c841b083e050413b89d9020a06244f189d313be098c11a88171022201c0cb89f507520eb44098383101d06264ec81410836107c13b8149020a26e44dd83c5136905064ec880b13b20c240c489d9028204144e489b9073208d4259418993b206240c682b9078506364ec818d101705044df418d93b20634184c141138506364ec818d02820c220c6c9d9020a06340a089b9046a271200ec01d1579201e4048817083627cc18e834910150f1611a82631022202414f88068653005c030825a8613107c4e48329138e26d41e289b902ee039418489ae938b106c1a58329138e27144da833d107927be035866f8562017a264c657049e19ba159c1a700bd0636159818c88530a5c16843c5846a10a4423418d831a0f12184c0d306110aa601b82a8832f0ae40cb437b85620cba0cbc19706f505de0c38176829f053c4f7430988520c2436544b3860e21021dac4c909660f621bdc37b076909be0fc826e890312dc24040ff81fe0602592c06d15f905de018817702cd0f0e1e183b2820b00d40824b2383160972590c9f700de03a258fc24d04c911be264846e963b12f423c4105820a063c0b543c5878a0eca137c26f04b112f625f84bc963707040ea4b1993ce056c4df4b1783aa2b7e03e82e688db099456f846c962b2b9c0e94b1387fa0c7c2174b118382074a587c0ed04bd2c361f98412961703ac0664b09831607da583c1c304a208e2265c4cd09962baa582c1c1047211b426684b90825273602689cc86530ca44d94b0380de2bfa57ec0f115f92c060ce81f695fb07e40544afb899a11b257cc25d042a097a578c05b04bd2ba65738412898f2ba42094449898e1122022c03100892796554848c93c30f6457d848c93bb0a0c172404580ca0112152c037054907de0fb89d888b70a6c1724457898e115a21fc43f08b5096e018804483ef065420f841b04b6097412f81f704f5275e1d686ea84b703c40a389ca829f107c20e825b13ae00c40a789dd032a27840be810502d527864ee89ed04de07dc12c40438062010a0a7c9c9029e27b24ebcafd04b6275c0c58af904b9275e20f841d0302061401a819101fe05aa12dc25b13d9273620f841b15e1032601980c884b7096c4f2826f04b207e44e6425b88d6278412d816f13ae053c4e44aff81da27da57ec0f11399096e12d850c95f713342584af984de27b257ac21504f511ae01a8af484b72734235825b032a277212dc25b04bd2b0601b8ac095ef133c24fc4c9093d2bd60c88166819b00cc03980cc95e70134256c04f04bd110e22184ac95e3013c033827b04b92ab61f98447085927de01980cc93a30fcc556425b83f227b212cc25b00b20962235c0f501da27dc18289d0888b11142354ad195a211b2577cadb088f111c2654aed81460822575c3f3085d2b36566846c95d30754573c4bb08bf132422f4441897a110423c8264888f111c25c841485db10041764ae5838a0792571c07d03a90866203843504321062570c3f308292b7e223847495bb0b6c56c4adb87fe10ba56cc09705cd119e266846695af0b6c56ac08d05cd2b4e2658ad1899a1172567c1bf03a91ca639f83110e5118f6189863c896b12d41ec4acd899a12e2244c2cd069911862668488837312fc23041a9837206a402f4acb801e00441af41658322059216ac42b0776132c26684a6859f0b3c02882d495930884563c23d03c52b1611f84269587040408183ee95830ad41544abf8572017a17cc2b105a50bce17c83df05e50ca64e18309138d0a8e01b827d05450c9e194805b064d2af60348299005d0a8e15782a2826304c408e80149577091c2134ab98482109a55bc10502c92ad62098365156712ec247c4c9091d2ac61f683df043604e41044aaf858a0b2c02f4aad882610b4555c4b9155313342654aa78866087c20c40c780f2031a552c3f908292a8e16e82df00292a860cf83be953f070c1258236953b04140c7813a9107220c17e82ff10cd220e431830111052a6e15f82c3122d) (ReplayFast.packedGroup 6 0x2bba03ac06d00e92dfe1fd8b7e96cf10e45b34223847a088a5d3c24f15b52d7e0328b5e8193032c00880c900b60aa40768140974b03bc03c4a278486289a13cc433054d031e07780c6831f063c13c4ba380260aa25d0c4bd08252e7e50982e4973b0fb410440af815e12dc05f4a5580ca011a295c52b14a92e6e20083f707fa26925cccb3d06ca0d4c4914b97972a23941d388e8972b0eac1d488e0972703bc062435d86ba0052223c3f3088d2e4621c83ce80f301e44fb4b73848e26c621b8b72876301b40fa89b0875f0ebc02e83b096770d4459e83ab1675296e1fa835114b6104a5c7ca1d08252e362198348888f111c2154b8b80fa0baa5c4c19f04d52e1e1f482e8970b2d341dd4b838982105a5c0c161153d2dfe1d5837296fb108c1a44b7b88760d225bcc11103b22dde2b6836696c310345b04b7589962c325b9c3a1084d2dc61fc8a4d95d22b3a500c17102ea2802502c1731409077e0ef8426944712ec22f8ace943b0f0c25c40d987d20f7417b40d781b2293406b8a2281b303640688a1c96df0fcc2154aeb849a2baa5b6c45f03a52dae1a8836296cf08fc0d9827a96cb0e8c21344b1837e12c2596c56d06c52ca65178b3c96430fec1d582d4958b0994549c47d09a5005e00b8061005d121e003800d0026120655182e8850f0aac15082870902121a540c27d05510d16557834494cb2c840724a5b8976123c1b14a5987ea104252bc2db14a710341f74a5188762b12527c2eb05ba0a4a525c4071493087420c4a4186a60d8a17ac40d05e928f61428362947710341784a3786a62cb41cd4a358392021c0f44a33874e0d541cd44ab890a12aa517cb290929289e0188035074604b40c14a21823e05ea50fc11f03d5286e0ba8a26942b0afc1dd4a1387be10624dcc32b0af213de27b830d09e515f601680bc8af72aa42164579862a0c3c2a9457785ae27722b6c45108c5152e018803301cd14c620482f689bb0c4426e452984a2274228ac4bb08be2c42277c161006a14c427780d301ae28ea277c531006200d450980d1143d13ae0b0839c8657090429a422f865601540298b6509d614a412f800900a602a4058822f146e14140188033145e2942117c22f0a2a1412195c52909d62d94277800900a602a4058805504ae0cac28a82310a090cae19584fb8a0a0c3c2b9439981862942195c05700aa014c153843308620cac1d983990a9613dc27d85070a06140418e83a91525152e061854a873300dc01a8033149e294c52a8a571496296419d83990af1152e2bb85430ace15c42b683a901ee299228ac0b50a29151611882a68a5313bc2948b65061e1512241c443077511c624184708a8b15142764531806200d40198a191492036451a45258a9614c412685248a97092c128854a8a5315dc12885288a470d4c1b24515806200cc291851489d7014c00480b109d62afa296c3f9088914ae52080d71465148e50a8a3d01ae288228aca1b149511160f88415088a130a275c05300aa097c03e84ef0a2a13ac2948523047a2dac28d44eb96ca14ac28a800900a602a405a8b6509de0c3c03e852d09e208f42758b670a8b0944283452d806e00cc1258a51060e2a0228ac51516ca002402980a9016a01f427782750a46024c295830f09d613c41258b668a570c3c27645238012014c05480b516ca14a429584f68a2b002402980a9016a2d9428a85230a52159c27b843b0a57296c2a145238012014c05480b516ca13bc02b80550a56148c27d843b086e13c41d985070a06092c54283a90a01148e02b80550066296c061852d087210ec2bd83b30afa094429185788a5b015c02a80330a8a10dc2a583b30a92094452c83a90a8d14ae02b8055006613b429580c3087610dc29283b30a6214bc126852d0a470ea452c45158012014c05480930662014c5b284ef00ae2db428a851b09d6030c291832b04a20c744dc4b6d80fa13bc185852916d72d9c128857696cb00240298b6501512da612080e496cf0fe40e181d5093607c229ac03100660392277c00900a602a429a84ef16cb2b5c05844918922134259bc23f166d2d8e14688068a6b0c3c29a4a37880a10d420c4a1b946e036450d4a1581a2034c50a4a5b80622d945b18a2f945e034c52d4b65806629445b1c24b049e14fa5b0c0a31691042e20d81098212042c1f74b5f808a091c0214b5d87f610b25adcaa304c52d6600d802e8997132c25c4b5786a62ad25aac36716a72acc2094b5193920e725a7c3bd169b110c2604b4b93b22a925a4c2db05ed2d1e01a819100bd2d16014801484c70d6c20583ee82c706841318162968703ac03980b09683071412281e488f303b40c882568427101c1098418837306e423c4a7982c20ea453c4aef84a22bba59fc27b097f12fc1a64b3d86a20d9259dc37516730f642464b37835609ea59ac11f03c5088e049822303c92cce21a8426818b01bc0624b31875210b2597c435045e1062596c363090a1282595c431084d2ca623281d2964f04b40f44b2585b60ba258cc28d05d52c3e21d8344960b10dc21342c9886e0b241a64af9837e093c0f84abf85b60b9a55ec23d084d2ade0e281e693eb08f40f249f3887206dc13d49e3897610524efc09505d1276e1ac83570029276658e826693a7025c0f449cf824e078a4e5c1c10475272625e84a0938f06ac13949c5897a)) (q (ReplayFast.packedGroup 6 0x3c4fb8aff00b60aa6154814098ff082410380f1015530ee0268c3a95832b041784af987fe2be2401c85f0496200a637c24d04cd294e0e28a52892f125c102449b97a6126c57c42af855e0a923e2cc6f0f89217612687b28bbb092c42e43438bba0d0a63ec20900ee0fba63dc1c70392005240ac1cb102931e607980bc902b073400a47c5902a09443e2485b946a07a40e3801490af216c1d6885698ef025c0f542ed85b20c841764c759546005404282e695db10345764c73811607aa14ac2bf0529308e12585d08bfb308c30583210bf931c630a831b0c1131be127824d0f7911a623484d098db14545864c6b849a2d72634c03f01c92dbe1fa894e897b12f45b742d587520b52445c95305fe23b22bec86f05fe222a10dc0a3043615f2633c2bb06992fce5f982ea98cb167c17f859c98c70fb41724c61968602e25bbcb7703a5317e18688b498bb0bdc1e682f08e331c5c1868718919322c418688c88ef31de4186877498b70d4c51e4c599266315e186897890030fcc1fc88008f3f1e84186878e8f1b1e34186879e98ab1e94186879298a710cc52546138c260c342fb492d92e60c344964c51826a08221cdc3530735313e11089f2989b10ec1d28abc98970c645d34c4987f22d4a623cc3103c531161278264969f0ea45a78ae098870e9c1b94c41843a09e261fc045069930f60cf8ac4987701441974c3985fa17fa61bc3110f11309e1858c2687a70f4c1b24c3588120fbc1aec35b06b92f7e25e8c0689970fcc2654ab395660d924e2c43917bd0d0658989c509a109ae0cf8aa1068209aa619c28305d530c608a8125002930be11589f285c30b841ad8bc497070b84131491f861a247a559c451170512162428c2093c70fe44f1457b88222acc29144a78af6129a5eec24f07522f72616c30d11e5304e1908ba6930f261c609898e965304445944c2b8182038a614c9e50a452cbe59783df15a9309e1888724984b0c7418f893a98470c7418f85fa98430d4c1ce4c1f89560efa60ec1b903a9306e13f8292965306fc594441587ee1052196c051065911ee221847a97ff0ea46014ba197fe2e82073c02301cd30661d48bba982f067c1de4c1587b2129a609c3a713113046210827a96a308ac05f4a9187520eea546cb51082528761fa8355143a2962540c1bf07f207ba20ac355074e10523fdc3f307f20fd43fd4a6386b2045c1b742b5856a2a023bbc2fd0eed29861aa83a70739297e04b82ea8f0f297c3c344478752111a52fc31106161e122eec2fd060217721a1c5e105fe17f219cc339151e0d0c531433986760ce452f433d94c22a3419e8a90981f0d640864c0d86220c2c3ea4c0b861a256a604c60b061a17ba603c3a916dd2e165c28ae095c7023407443d785ae0f5c571439f873e2caa562cac50859120e26082bf090530161908b6e98072d3c5864c0187560eea5ffcb0d09722aa41818be697fb0c842154ae395c60ba239ac08d16311c9e39a830d0e4d2fee3f1830d0fad2fe616183fb07560c7c16a4ab582220fcc55a4b6d84fa0a7255acb0d145f2ad425d83d516d90f4e1e98a2e92b32564188830b120d25664ac830d12252f2604682ea8d9f2f243674be9862222c25e4c31317d11b3e48983150d9d22fe17e8301117d260e18e8bc892bf0c44185890292bb1e8c1868790922f2574186830b122d25764ae831112151e664b2830b13051e1e3c3830d0f31246648c830b062224323f2c7ef06161f9248cc919061a257a43acbf910ea0c344464bf986160c444394bf7921e0c344aa4bf595460b924a0c32112812fce1418b5297e32acc2084bd1804e0a4a5d0cba117a12f1620483ee95b701f417446d395b61ac418886d295b70c541898916867f093c5e2833f0666099c5498ada978b093c5528bc509720cdc5548ada8d9b1b3418883130d511a265f78875062a1a225f7c31106261a0a366c90f062a1b3236acbef12320c5436a4bef86220c4c3594bed930a0c44490464f97da1e1c18a864e97db0c44189864a97d700a401282e8975f0e845d744418882104a258c24f09612d4e5a98a4095ef2f4457b8be697d30c2c3624be7875a0fec21549e3837e0ed44f14be3863e10aa20ac2ff17c610525f2c3d909712f8e260845706e52f861aa83ad06e52f7e0db827297bb2b145dd4bdb8816082258ac111162a2a925ecc3930f01275e4eb86ec97af0fd42094bd5804201225e9c1bf03a52f461aa83ad073515b62b681d680cb019402142b7875a10b2157c2af056e0f3a5e7c12302f92c560df8b14979b10241be4b95847e2e525e5c6170602178a5e4c31f126d27161f989c49667085410244a1847e2cca242c4a1090a29024a2c30105fe25125a5c24b16952f1e07b8bc5849e2d2a5d1c05900b62e8a5e1c0ed04b92f0600789f6977f10cc2134bbd85c200525ddc3ff049e10b25c7c35507ea2e3a5dcc24d161a2b342594ae796362b9c5864ba3974605aa25ec4bd09a12e861f98ba109412ede1fd83ab0855238e1d483ad11c5261e1d483ad130d250e1908942955b0eb45564ad1886e0d2a057c0af017906c60d881849397272c5688b108997132c20a4b9583560612473cb9511cd2ed61d48aac9447288c5524bb388ca2b3a5d8c12f06dd12f625e8b0c96bb0eac5ae4baf83662e425d6c46516352eae01680b897530ea42944aef87fe) (ReplayFast.packedGroup 6 0x16ca2acc75b0dee04443f74547849a093c3db454380d200622a0c24f10b914ce61881e68a331f1c18a865a8a172fbc43344f785b62f12041c0830a1513c65528acd153d020e27885470a861504299803b82c200dc0188035006600ec5148a19053e030c29c400180620034000800b0af2146404184f68aaf156418685688a37146c2ab830b0aa5146e18683110acd146628d830d0a3115c61f682e68a97091404b854a89fb15a418784fc8a0715c41878502940300c401a84210846060a06ec16101b9035e0e08a7e818f035c063425780aa014c4dc825693ff10e455e49fd80aa014c12e417582c205d24e3c00d00020a4a2c2c23f138d1446288858502c214ea4fdc0130022073a4fcc11f183927861d08b2a93b30fdc41ecbf1148119de33b883d062619d233bc30f061619da4d9c3a305222ec231dc1830bfb018c02144f58486047c0be43d587f22ba45e941d387aa074a266c9e106c5129609d815c88db0c941a444598af213d21a2c3f913b102e605c815b01750c8e1918344889f17f4638861e847707040b0823a889b30a4598444b86aa0e9c5464449845a271a21fc353082612ec25c83cd96a60f1e1418c8e878b04441e943bf800a12920ebcadb03ad0dae60f836685df0c3435142e385b62afc172802706d50ae655f82a3804e0b9214bc251038608da0fdc3a90739064e0b18c20807b0ae401e418d841e13320b4c0e116be038a0b2c1e5083e0fba07ec19302d5037654f824b08d9031e50b8a3f01a628e203fcb4d077d00f60cc83b280730f1422c401d803a031c0aa82711376007406e807f007a098419880fd089a11240aa803903f610ec1a68349056206341388027157a29440b28c950136163400784531402280a0b2c1fb14a210ec55e801d00fe00f40aa803904e2009c0b2822b0136003c0b44165817a08d404d800f02c909c621d834d00d60d241588cbe831b06340358cbe831b06344fe41fb82aa00f403f843b069210941a682b1083a10fc13b827b05c60f1c15881fb05a1080e186863a83f7013c07a8c3b04be07ec17b403988760d2401c824116d203bc53241558876033614b834c818f10ec151834c807b10ec03f834901ba007401c8261066203f42268449007a03cc0368027016a0f34106809b019a2da201ec43b069a0d240368027007a09d4120823d013608d407982b1065e028c11781a713dd00f621d834d018e0d2403682e3004e0554120823d047e09b404d820305de26e41388253032a03ec00a8ac313fe0634502803c84e310ec1a480f3069a0ac402f8c871875055621d834d06920ac413d8297087d031e20f82a3028209c40aa827a80ff007406e8039146227e41988261016210ec07e844f089601fc1a480c7136627ea4fcc01d13f126ce55f80f305ce0b7c05544c585020a4a229c36d196d0bbe0848164840703d410182ef015d031e1a480c705cd032606489b2887f0f2c03582d086d701b42624299809a016c16840b1957e10ec05f834901720b9c10b80f300ef01dc0584201838608e20fec20103fa08d200ec43b003a01a41a6416f86d632da0b1c16f02c5068e14980fb802600440e7827e81671984186865c803b10ec00e8261066203ec229843f069a0d246608abf01660a6411582b104c20b441db81b70346290a660c43b003a0d341a48cc10456330c11a4cc188760d346608348998703d41bd4cc185620a6465fc1b705a1007600e834c867b1a8434c831d0d2d0ce6219834c81d70ce419e407380e603aa65ec01702b932ee03680ac9973028c05e4a2f812607aa1e9ca2f07a20f4a517ca2f082530be1208c2e996f00a40994cb580fa2afa1a0c2fd068132ce04b8b4088570fd41d6842a892312442174cb1857e0a14255c3bb09560d8a657c84904a21fba656c9d118e6300a655c4bb16190aae1d48b5307360aac1dd4c73849231ca654c2550469300615f8c00993f08f464f4ca796ba279459e4ca5886a09ea651c217046932861068ae4993f08342664c898752322413b819d1805327611f81b3087209da24dc3ff093519be03480f50cdd326e04d8abe9933093c5ba4ad395a62c6a64bc1c10471325611580bc969b2d342094c9387d60f741044c9183820f0a647c45f03820f5c1e14c8d8386322e12581ee98e706741394b8787462e1c1b74c4f821205aa59dc3fb167530761228c72973708f46274aa7880e2a9a5adc01316b5006600c802e966b090c59a4b6f80d200b416849d993b2104a134c19f04d12c0633383150fb529fe60e8c6e836300fc0d84a77849a2b12539c0a505ed027604e820880f70f7c1f0807a93e709044f94a71849a1d7a535c4e50602136a534c3e905c9299e18685729463090407448a786320d222d8c24d0b61200e40188a6945b2e6c5b74a25811a0d240708ba505cd020e12280e901ca020c5124a2b82de0992243c28b090d20b6515883d061a20b2515c30b062220aa259c16f0965289601980149437108c074417594e2286c533417194ee29fc0b88a3082e705d45398a2d02e629aa0baca2502de05d45154a25944a05c453446ef849e093437749bb93762c040a04187830e059a644c24913a103ae07580aa990f02f405180f104bd3206075807301512c0e07280e9006632040378b03004e050413e8014990b0a741ab827d06dd320e0d98184832306440b54c818026))) (q (q (ReplayFast.packedGroup 6 0x2e2c58d4cb590c20c444334c99812e0b9c57d82eb05ba32d246ec1a305c91dde3bb877a91b732644694869916a0c4446b47758ef60c443ba4441903e237446d88690f9a11043be4cb780ce00ba65ac02905251d9e04b876699530fa41be4ba581da038a512c54b012e1d6417342b3944a2b5404682eb069a0d240118ba502d1018e0da82b2808f018c0234499893e12621a5c29906951c760e1824b0a59110612583f90382131c249844100fa03040cf893f0e3928de14f8a36918b0c3446248a9862a0c3c4544ca18952305a64cc311115d321e11582348907120c2084c8380da02aa621c3551885312e403832e97a710ec13d4bbb80fa0b5c1734b9388760d325bec57103c92ce621d824104f52c7618c8b7a953f2a7c0f44aab812e2aaa57dc0970ae2170a57cc57103d112160b0848495a70e9c60b4aab8b862a7e1f682e895070e8c55d4a2b849628ac54f4a61848e05f252ccadf159d287e1418bc893a7091c1d18bbe93930d441b18b3916fd039e01380e68447024c2b88222934b0c4440c40b5968602d23f0c3f70fc1112e1fa844a930f0c4427cc31509f11b4617f8604859b0b341e7467f9302252c18f899a8cb3090c50f446b930e262a0c7c18f08d6081a169c6d10d5e0c4c48a405b809a016c16941218242196433f4941928226124cfcaa515562eea423ca59139229823dac3430bcd1e964cf89a48ecf083c5a0475987da0b7416f8c310b851b265d28b9305cd132618686c885c7091c17184c90da6091c211824305b62b4a371c40517a5195e1c286d28993091c26486538626194a264c6570992070465a82e3048e131c4e980a28d0f0c3c46146838a8220a2335c10902f5195e17182470486193a329c30b06221a92264c2470cee0b8e65a84c90d06195c12581c305c6091c121866b0ca6075422e846715f6080457c86e28cd7132434186570846091c121866b07f2092c20984bb09720d242378aa906320804575865501861e92335c3f9108d195e264842305c61a0c1238243196a195c34383490632326232bc85f0ece2b3c322c45d06922aa462544c98d06090c3da824705c6195c2648b7d0632191465a86f10cd60c3c3f542e384f21014123824305b60b8a322c759061e1912423c1c3098d0bd619282f48fdb00c40bd47b596c21ed2133c267163a2c323dac24704861852329c7a3061e194a30ac40d05722afc04d806d1691166e30a859a8d0f211c187867e8d0708fc123866d8cda1a1c18686828cdb0c3c18a88728caf1ed4187865689931fb4187866c8243196426441138226048400a465995061a4c12886588c2b0c3c30a4899861e2262368c311062a1b42637c24b04012a0e126824b0cd929ee07b8c6e87732a0c53d83b9150931f60a1810502f52b4e20282a705c70b8c17b46f195a62baa068c0d118dd1bbe37786f098e3093464b4c2987c20f9c1f68c4e9627094458947e187f20fcc3f04c238102024400a4be387fa2f8a224c23f089106c612081b087d7090c1f549f9844e27e20b7c10302dd307e10b8ca8945b103c5164bf187422fc215cc2db05712d6e0068b5a983b073463e4b03883e2c0a03ac00300e928b61f98a2c97e308fc64148b99172233c18f88c2973b0f7c5ce4bef812a02141ae4bd781262afa5e9c0a9054d2f3e1d08aba978b024414782e8977b10cc20c407780ee12dc1734b3f8876090459f890296670a241724a3d80fa30aa4d6c1391665129e1d583fb094d26ae1a88a3c934f0e8c11f81ab179d268e1fa8a5b05062f5c25d8c8f09711b8e4bd80c30dc5267e4cf89a3075a269a4cfc3a90756267a4d2c9a5135a0e9c4d54bb188762af2253c4a7077512ae1d584aa96ef0bdc0368c5c832b0864387413b82ba065409d43b5886a08f411283b183c60bc61f0841883bf0f7c1f281df083102d619480b681530b6c55f82e5004e0a4c008828104fa0bc417b80f3016a2bf405483b10282295a1b2c1c30769074e088848f08be074c1b24337849a2b8426584c3066e11f463745158a2a2b825afcad50462284a5a6c24d162523be47788d905fa2302070c07901c106a60d484390f812d160da827a9657177c18685da964f285c1af8acb000a026a574c1c116ed2b6e1d48c20959b092c128886e9563039400f80e2951b0584530407180e22ef253fc227012614ce173847187da0b7416f8532873b0e7423882369487276c096880280cb007c0324a3f85820eea108c23d193e0094650408f838a084404781e6927f091c07140a387ee0fd41fc83f307e224fc3f6896f0c2a028c55882f6947307141088aec9453090c5934a198486047c0c646bf8d7e0c54480447b85760d1a134c19f04d211ec1de4a178022001c04d49538636254a502c939063e255a4bcc95b184a25e2501c30b13a70c3c27c49038876090413a44ab86a212aa42ec3a707752036584825c90070e8c1b747c585160b922e1c24513a516ce0b0829687d704ac04c81e887bb0fac1ee82068acf159c2d9824f04a2170a3e0c24104ed1ee611e8ca08f6f03d4197471584fe2d12062c2e715aa031237fc30f12051bc63fc889f04962142377c6ef0f82094440646ef849e09343dc465b8cb61bc437f82510e29196e37786fd04961c322d9c567184617622b3c5670b8116c63e288028b47168418585a285eb029c17a45698c1a0c342f845678b62) (ReplayFast.packedGroup 6 0x260e33486dd0c821a445c0867c8aef15dc37fc3150dfd1a9e18586a690cf219c3c44955847e06ac0f4494380fa288a4a0c3a91329234655188d090b704641478289023e216a49cc8df18e923be55188d101360054144848091a3234417348df85122fd2468cb3318451e9e4c187a68feb0fe41fa87f4919f281418e894290c7218c3fc48cd851e0a2463d48c3811a02fa3ebc73106221d0a0e4c3ed039231720d4c04f009a014412f81a88cc71f5c32e83110cc522fe186831112ad22ee02788ba852f0a5c48c4131812e121c57d82e705be04c205ac22b0169227655f8a170b55213e20780c28d5f213c357830d0d8d213e18a830f12111fde43e83150d211d1e4cb87f70e8e213c278889c9177097c66b48b98516071c2ce40b584822b5c04680e9016a038a154c2a9160922de325830d0c9922c618a830f0fa91f5e18987d689f30c0427c85ee8faf0c543eb48a988120b6c44fcb77157d219e186879a8f931f2442446658cca0c543ec4865849e31145498b3090c7227c4cc874910a213c60b084f0904b0a2c63a402180420094074482385220a2c40fc81514ae0b6c28a89da903b23dc18689388d7323dc18a86b8903710ec55c47d3824e06323e8c1ab16711f3e1d18a508d332a8c34c44bf84ea12fc1a446a1861e0c5448242f585b60bd20c4c18913d10d161a286a08a2b103453944b395c2130c23e84bb08de093428a84b3163d1f36186896e8f9710dc159460185fa180215bcaa9056d1f26188882e8f8f04d463a47bf8006096a3d5c24115c51e9e4a089548efb2ac412d8b688ef722fc46a432d809a0cb2378c79306221eaa354c2e303051a7e0038b5a8d3b07140fc80ab00da07921adc3e906b60b9c2cec0990b391a6661182e685470a8c173468b85ce0b9450b8bd08d0f182417e861e8ce30c4c35e45e3986e1e9a2f0caaf0699177e1908aea8ba70c3c308420d841a32ca2dac28f13bd16ae15c8293100d167604380148aef1b0418686a88a5b1a2c187888e813b073404e41b9962206e458f450b805a02345a8449b86222472249c3110be111ee60e8c7e811f049404743c3863211ea19ec8b1062a1a7219dcbe911a9099e2bb83c2840306ac66b8249159907c61d48a3e83d308ac5e9412b881202a206bc0c310d2030c34f80c303d210dc15985e6818722a40f480d7018607c410086710256094421c86868403035c2a741f181ae1462061c0d703d2150428c854f092607c4664850b0402099c07b80c3160e11bc66f40c38186230a100c69904ce0cec5ba41f195c2132c0f884bb098611bc23e8201067a030c4328a7b1185124e2a084370d0d0d1618988d883e320143388bc71039035e06b824103d207c41a28493011a331a249c30b0bbd0d1640e88d1068a1dec4d1838311a50d1611185e083e3035c0f4834503e22b32220c3bf05c90d1621c844083e309240db8cd681af15040f481f1092614b424d80d710ce0d044318ad70ba5035e1a280d715ae2dd445c831d064222ea06bc7b5157e01f404b85e10b561bc419d80d6893707c40f485410926096421b82b30ba610dc2f18a250466279c5e785ab0b3a044424d452d83d215040f884930a5a20741a0881b15ae1712296c43705661712249c82911be124c29688ef15ae17a2296caa5097611bc2f48201011a0304071893f048a1c8458a8780892710dc220c2b30bd10d160e1852c83e315040f487d303e21f2c1a085b515ae1f220f8c437056616d20f4c1e9119a317c0f4c1e9103214643be854e83d307a40f883450882124c31b877d84a2070c1fc8cd30f7d18de45b830d119d124e3e987d1092609243aa8ab50de606ac66b87c689271f4c4e883a90f9d110612088df0f9a1df41288493147a2b9a1a2c81f104a1ecc3af8829156a1c0441181ab0492335c4d241f183d2150422087bf0972119c1a2863707f2070c0f846378f7e12ec23787d30eaa2ad45738c970de601f4060893e868b1efc25c84670a821ecc540875e83d3336c5128ccd03d20d14128854e868b153c31b8acd06891a1e4538b748c6f0fe420884cb097611bc100830511521a5a2a7c6a1061e233a0f4ccdb144a33342a0854f19ba15040f48093161a2dd425d846f04020c142ef41e98a8207a21a2cb7506661a1c19e41e985ce0bac1f6828307f22c345aa84bb0986043c237868108fa07a410083451456090c06a863699bb337466fc4bb0f7d153e2a78a7f0bc5337623782010d4221bc06a834499b7289428c4cd982c22b6a666c8190f660fe4666881e99af10ec3e04823961a12e455483f91662208a66ac2210cb1333604b8afb05d6043c666444584a2070c1f9844499a712e423381ee967f0ca405f4b1d86562cfc5bd4acd963a2dd23dfc413161a0fe43e94683833e31122a0c5410f7e150456688048a831a0c12585410fa51a56454869493470d444d14cd186261782667c161184133361418b54986b0b6c61a4ccb95460b9a34ac697061a1a52664c67106262072455c12b062a0c4c455412b8d320c4434a411984860ba454f82df05ba04ac08c8014903319c418a88188d3f22d418a869e8d031a0418a8860998f0b9c17582dd0526331601180e899872bfc3e04cc193ee2da265fc8b5061a2332465c8af061a231a459c8cb061a22ca462c28307ae278a456c8c511591f1e3e583110f8d26964d2881c9717)) (q (ReplayFast.packedGroup 6 0xeea279c76506221d82276c685062a21c2274c4e9062a0c3c2f644e98b2a0c342c944e789ce0c5418788f089cf0bbc35a44cb8b960c3c2c744a38f2e316c3c1445982fa061454e8cbc889b1db43b8837d0ee5036e06d8b8888931a9c35241f3837e07ca1f5c243146a0fac04c8a9e859b10dc1664445847e31a2098c54b0261100621a8448818b107c20e8074817708c405d407980f203121f5ca2714850df62008c4286b70c344ba433f857e2a8212bc4170976117c2478353118a2902125c6490ca2265432a4227986629020edc283028d072662d864b02570c3c3c240d78f1e1dac3ab89950f2500f617f86028033006401e80d5844e090c08f8a2e818717cc18a8596807b006401e838700cb06ac66a8221048602640328105182213d203ac185030606940b5403d803201d459a8a19007a01c61f081c8807b006450c87e100ea196404c811f01aa0e041c3840f0706035c01e8065033a01c436882ff018616e42ea88650c05019659a811f02ba005c0178a21009e30a201ec019143201d432c811f01aa0e1c63e81050286019427a8421007a0d341a1403d869a00f203ac381070e04ac03a414792b2290430b409d942e1ab203ac019023e051c1c0838314320e1c20780d70fc2104c25d848f15f6095c0ed82e507d628ac2bb824b07d22a8c142807505fe17aa03ac10d02be1abc3f084130976127c2478a2b0aee0a1419f8adb0bf101c63f08411013a130c23e807500e21fdc5a7844510210cfe4978833088a1f6a12bc28302561f8420984bb091e28aa125c4ed0aae15e414284f283b70fb40ed82e880330e0400c4211940a0b92061c0c30a9d082617f85d481870bfc304409d8cca027432f86670cba0a144ec409d862a16da03ac56704c901c644c8692807b1b543318689088a0cfc2e6401987060064111803d013a006201ec01904460064038822714fe00d42a4852f0a76144412b824b14e9006603880c30816071409c820f0412006411e8c9f00ea0714205820f0272081c10480f1047a1a743b385030079006606181c50816083c09c8207041203c44068019033302ac1ad847a80330e1c00c40c39152084403888010186104425d846f0332113404b85d306f9113611085c913e906664dc86df03320c4c56c837d8cfa1b7433486410b661b82061c40f0da20e1c061421180e2200420784130976123c454838701ae1b443a3837d0a96025c3ac82e90506290410887fc86fb200420984bb08de174c4c142119352111442c41998e82262c3f9898f0b66213206ac24518ed01c606a807104460276107840b0272071410389fd041e07142058139040e0824078809d011e0d74251837c80e303540e2840b041e04e4104838708b2066411e8c9f00ea327c08781c50816083c09c8207041203c411e869d07e6092401e84e9089a139a01ecc9f022a08443dc807104220714205820f0272081c1ae8a3b007a2f3200cc1c50816083c09c8207041203c44068b23095e097400c805503f511660e2840b041e04e4103820901e2066411e869d15ba166a0ccc1c50816083c09c8207041203c44068b23095e097402a8199003207ec34e8ca903c20b9a0fdc1c50816083c09c8209014a2e0c6184019841e2adc00c815c81ab0e1c20780d70d06035411181fb08b2196c12c809314fe00cc018854b0a721494295850088b30bfc53f854b08b107ee11181fb04b2024c53f80330062152c283853f0a4a14aa0fdc2ff0ac629fa06ac683070e035420780d70fc207ec20884bb08de16fc2e8823d044210ec58e85dd0c5a132c580462d8cf60c5441944cb84a22c1c26583050c1d17765da8c73169d17463f08411098611f432d86350fc21044261847d088a20442ee87088b7f1f840fd85bf0c5a189c2bd810f159217261f38c4c8b7f1f842e084110b521b5c2ec84f10ba107ee17f86090b9216e42cf85ff0c06070c128816107520d4c1ce40d5870e1a0c1a180d50b7e09844dc86df05ce025c0fd45bf8fc21044261847d09722aa432d85bf0dde226c4438b1310211bbe222833f0bba1c1a06ac0d513721b7c17380970da903563f0841110c603543ff86d7914a130c23e85dd0b5103562bd810f15f60352341cbd71151196e57084bb093e0fcc5da83a9169e1bbc32d8c210af6067c0b081628c6b1eec3e186f883f71b3c33b86830daa2b840fd84bb0c6a127c66c46838fca0fe455284b90d062aa442486d68c7f1b543318689132a18fa1adc00f06b529ce092802703d5035634486770d9e105c25d846f01aa198a37bc59d186207aa31ac63506261bda3e1c7c3147f067c58f45dd833e099462285dc8e5b09345da41fb87f2104425d849f0af60d4c5da8b4f03f609440b146df844208f41f682df0d1f0b7462346838cee2ea4367463f8e5a0c54333863f0d1e1a0c36f472d90f624bc39686830fb528ae2bb8a411447285c362830d0d59285e1878315120d13b62ab85790a0231242764a05851e1636144859d199503562788c6f169603542c6435b80120d6a4f4c51b05ca0bac16e859c8f83013c026825f0f8101be518806f16d1277e046893e88d311a4598461792be2fda249c4930c2d267e61c861690930c4c4bf8985195e2cc233cc6790626212203bc077179126561d4899e82d31084211817c80ef0a3c5d58b4300ee05a40798346815b02b465d82df05cd) (ReplayFast.packedGroup 6 0x761108223047a00742b1804b0dbe0b9c043802b0026071c623402b844608f400e8563009a06d402582350056013c24c825f047a088c00e8563036a09ec02586df044a0b94145841b1736071434f8396823b29cc01b827d093101961938029089e2a62014c5b90c360afc2f7401d847a01941da843b003a327c56381eb13720f9c0e38bb1005222e409d83a48053128c00ecb9b047a0f2401489b9023a01941da83c9005208f42968043074a2ec44d7801d13690f2617289b90dbd0ed611e847f158e0f9c1da89ff08720f2413d43b5847a11fc56381eb137214ac45c83b50b361b4a295c4a308ff2e6c295847f024e0e5a295c0190cad137e26f87b4823b0474145849880cb088c03244878a56121a24ccc7b093116e615e82c30be9137e1a184de8b5f213c2f345a591ca22f419088c6844b08f41128ca4827706dc1c1813a895b12b4168459199a216422cdc40f00320e5a2cbc66f069114ae5cb852a827704ec139459385620d222b1cb59005e02640f5452d88762d1226fc61d05f6181a23fc223044a10d423f841889b7136c26f44998b3a07920e4c1c90b4a18842e78499151914ae47188ec89e30af449844df928e263c190897889b730944a9897880bb0174578447f87b611fa251cc63158d121e47388e888ff089421a841907be0ed41728abd06da01941d2444d93b6205452b444989be0bfc26d436597ca104a12bc24b06ca0c5c12b8be1061e1aca21bc8f1061e1a8a022c817008a30ec1a343eb917e2414185891086cb0c3418a86cb17c21b0a18bc6a10d550bbe4c3844906260c3c48042a18a560df44794257921a2f84482420384ae0c5410142578c720c3c39241f384ae0c540f9425790560c3c339424b87ee028c18782ee83b702342cb41c98c4a0df431040d787ee30b405140d1862e11fc15040b998e2034458d407780ee158c06b80b315ae02e2096c10f07a5035e03b852e811709445ae407780ee022c51140d5861a1b12045c56301162b5c2cd408b80ee2562041c0350062060a03bc0770ac62f5c03b808b0106035406b408b80ee022c21b80d707f2104c25c8aa90976117c55f834900fa0c645678ba718a9035e03b8083157e01f41f540d587f2104c25c8aa90976117c55f807d159e1abc60c8c54811701dc2b18bd707f2104c25d845f010601dc16d8a590c9d020e2b18ad700ef020c06a856300ee022c06b809316321a5417f84e681af01dc1fc80d70ac5022e045824501d2072407140d781262fcc0ed40d58ac601dc06a80930259035603b824307f2158c0498af903b6043c5ab408380ee020c2b180d507f2024c175828316a6076c09680b901ae0fe420984b908ce323206bc0d7062a0c3c41540d783e6035a0edc5770126152c1228c9901d2038c42d81c98652318206bc67309e218e206ac56307f2104c03b80d50262024c09684c308fa0e2431f82d281ab020c03b85630126035c0e480d50cf213c431e873e83930fe420984bb06a620f414182e90cee0b5c1b240d787f2020c03b80d70a5a158c4fc807681af20f42c9857a80ef072406b80770ac6076c05c812a83b7076c3bb87350c9d076e18082ff0f29072603b80d703920fe420984bb08be2b3c03e81bf05ce0b5c5c78b190d2a0bfc1c086b88393020c2b180b907f2104c25c8467191a20b206bc5630392076c05c825701ad04ae09588b681af092c18a80d684af0e2403b41db8f0e072603b80830ac6076c05c83890d5e072418a830f0e3a20aa0e4c99503921acc0f9c30d0ce9076e041882d03930fe420981bf0972119c64540778106158c0e4844d03b601dc2bb85630106072422681db00ee0fe420984bb091e12e40f982670386095a095c315025501de1fc84130982110c046807709460bac427828305fe2d4c4a58733182e0ea44a641db8b5e0fe40ed444d890e11340e480830b72265443145b987f2104c25c8aa91296258c609899a889b121c22685630aee128e04680770b2d121e2b181c907f2020c20984bb08be0d4c41e85b905060bac04686af132a3152226c4870c2d095e323830f0ec5072622681c907f2104c25d848f03e60e4c3bc82ff094507262bb83f9082612ec2478257072607243bc45b9959e2eec4f145af83e6193a226c3f9089914b63e484f10e51121e12b8786889b158c3e581db882612ec24781db1791020e2d7848701061132276c3a9142911362d78487071a16e41c083f9082612ec260868108ae113427681bf05fe16ec18a852d10f20b5c50e45bb8d220df434640838ac6024c096808314fd16e61c484868a5b117c173852d00fa0c5456786488a5b0b9c03e8acf0ed5121e29685af0ac6024c17583f9090d14b62d7852c84cf0d4c13383628a5b0fe41f5807d05d6121e1418b530a590fae1fc84130976117c5678649061e1dba096ca27025a0fac5148487052231ea2d7c8750b37158c05cc0b90567108c1594597848e03a40208a4f15a902e604680e3168602e22c9c10f05062aaa2b1c5630b6e0c342dd458f96560bfc2f5830d0bf5158e2748a250a9e07ce1fc84130972119c0f945578bd60bfc2ed454f8b5e0c342d645498b8e0c342e5453f957e14ee03e84c68a73025404289da8a5f30345fd452b85862172292c1f702811446161890e8a0f27745204503835e0e8422c44f595a61c8a059c8b101650ab61d38a33055a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f4c20f8423038a202c11081d1010e0a34000838914ae030c1a1817281870d2461d81eb0699023e2ce804b005300bc50440018002276a00cc019070600a201bc4af040d00a603280f7006e00a202cc40d100e0bd41c98b6d0582015e4068140806f2f5c65984e88053016400c8065006e00a4164858e805300640328059006e0d0c0148115024a27a428d858c8053088407b801900ca016401b8cb30d0e071c4cf8a2d00ae0f7c172828316d61b3c2468029056d015e032818d083e03dc55b80870032016401b81c500ae31fa01bc08f01260b9c16e803705d5016607b8065145a016420884c108ae32cc12b80c280b3019407b8093156e043c65984110976123c0c78a7e80af019409a80f7038a006455b81a50726112201bc393052500a6265824d0cd9006600c8065038a00a420780f700a6045402b800d006e0d7c0a68a5680af0b6c17381e1022a021c20681c5100e04740a6871480a70b6c0e28221031a107c52b82e505020d7c09a8059072e0a6c0ae4029821a01940e280f7044200a402b800900a627f409f849680af00a409281150242043455182e705ca034c2c740298442043403280f7081e071455b818d010e108c0e4802900a6015c1978164839304d402c8c7f072e05741ef845a8053103c07b8065156e00a40698396838f180430c41a5810e026400a827f005105961a4851a821b019407b8cb3038a088404981e7021e0bac173828308e213f41b3848f034a12a433685790d5e080c569850080b301640c38b2307ba0432090c01901ee01940b28221021e32cc090857682e705cc344418f89fa2cf40d2416580ca03dc6598221038a2adc0c68423083e05920b9ca2d082212e455486d50d9e19dc575872d09b50596207849d02ca103452b818f0d5e19b4101819f0796201c17a827f02e60d7c5918135040d05962078a2d08221304357866d0406110c0cf8aa118ce0f2a065c4710902059456580ca834b13fc187856a82430484208857b0976130c247847d167a26844ce88530e9628fc450412187a22aca07bc20f00c90136011804c81d70fec1d58b5d06a21344245837481a70a242ce40658022056c03240bf923e2592032c22104b2004411480770b62283a008c011017e0192008c01100ca024c1c480d301260baa069c9c70a65032e38a81e680cb00441c88064818f201c26f40bf805a024c05f4011818e0884008839500e1031e1c38010805302645fa40118052049c00881e1018e108c1cb80c994260b9a014c1c90052032c06380d307160884008824304f20a0c211809308320fc42b380c901d60d341a482bb063203da064c0c90c4503ae5208b6b0c51034e06580110846048400880d3019502be63c80ae81a7108c21281df05c9032e063822100e3096403840c7818e00440f0822104860e14299807700aa015c0d2406980d20b42063c01100520e1411080c70392108c04981c6818f01dc06380bf0c25031e04980d2805308840088245048600a409381e1022a049406389c71995031e5ea82e905be032c0a980c680530044211802901d6048617881e681d70484008824303ba08842118029070a0ebc1c582cf04b210940ef832705ca03ac14183b5141205641dc412180220884122812083bb00440148423054d048609086890daa0c4c2a341c98ae2079a014c22100220914014404d81d2096c02689f6838f150c1a641a5876600d412c85870a2614f42c585890b6229e208fc85710bd0046512801080a30c6c23f40498c7605f2015ca9b00550046008809316f900460088049022a049402881e503a2000408f41838f4e2fb208fc8df0b3901461f681dd05cd012600881e3146a0fb41f081c700a20124108805300ae280408f834880a3078c0e383ed0022088402482e50422012c02a82c9070e0a6c23540498022078c631851b1199004600880490ac601a41a38051009a054c0f18a3507da0f8408fcc5d065d03de246848f155212a421785d90b522a8431840498092088412c80330ace136426b839909c503262ff81c90c4901c61d780770b621e9454240498022012408f806508660ec2032c22101a501265be8011010e0194172809900e20884024839101a5012602480c901a60e945df40d380ee184a038c8b9139d01961f6868e8023004426e84e48023004459a811f07c212940e38659013209a403283850832108422c81a50bfa05ac0c14065859e01c40324011844200441c88028819309644df80c9136a26bc0698120805301dc3694011896a04540928499002204540928aa3044209642b3802901ee10142c88327089e0b3c25144b58442078c51a83ed07c200a2134c3ed11720b92014c56704b21644167802918ba0c9c25a40f78ace01dc31585a70b3218bc319861d0bae0ea407b8268896b113c54744a5823e0e0c281406589be01942d744a380522a3a02cc059009a06ea063c259018e0484507446b837612920a6c14d028108f6358830f12150886110846b047a2df20a6c14d03ed12161d3894088d726e423581150442007411e86df010e2ccc37b431b919e25bc18d894e88ff233c4c4446b84422b1c4dc801d119a318a1e5c6cf05a61b4c5a786d48793313c0bd43b5930211ac4268741090a262a160c80704fe16aa112c34d069201ac1e581eb85620b4209dc4b517210076512801c805723ac45a82c111ad) (ReplayFast.packedGroup 6 0x15407b8087145a104c25c84610982110c22b818f088e0ea4093814309da1692093c35506e5034618180d0810f049c0438197855a1f320c7c8c9031e2854186819681ef3164086830d12d62f844b84055945a03dc0618c65011e121c60b404b81a602741c480e100f2103440382f5157e0ae45b6808503d6012c02a825d005e06ec5a4814103fe0da452b41ff83ea07fc0ae41eb8516015c22640e18e6a2b5c0468ad505be0bac14880e1008a07ac4ef40e181c2286c14c834c8413011407441eb93ee0a640778346821b24cc4958be1124902260448cc4821720ec42a82ed108503de10482ff021503c62c9834c811f15f407b886d17c221aa00fc01f011d027617780790712034c0008187145a104c2608443041e0e2404e800101a6061c0868a2d0826130422184570976127c108831501e2222c35e837d0db503c60f584ed01e1084619e831505fe1aea04ec38d0139083e14682e507d2200c1b7842104061abc04c866c83fb23fc1be8928813b00040698187013907ae36e8be10db107764a2877a834b20c42ef890481ab28b420884b908c2130422b80d504ae063a06ac25701a9063e491890705da23e20c3cb610c2903de17f80f682871cac418878b096621e2085c6050b3e0cfc2f540f79112221460088708197182417f85e8816f0fa429c82e880f30e3403c81ab016e01e4065840f071201ac069818703ba29ac06382910516205463a8143181d032e05b80f70216032a0c6c29105161132085c0b701ee063406940f784e201e605b80d3034a09040c783a302fa061401a8041024a0a2c63a807901ee0d0c16d840d02162bd203ccc1f011a01e449f418f848202dc069840f03ba063c5358343018e2afc148828b010a113420e841b190a26ec0a0802f04aa0c245a241dd842e023459f87aa834b000405b81a501a618542c741a5816e034c0ee818d96c20632090c12105fa0c0446041218242236205bc0b7035606941c084170976127c48c895907d620b41d6835509d605aa0f3c09501d106960d280b701a603dc10a81b51206077c12a81e595fe01be3df806e83bf09043be406b96f62e4c03581ea834b02dc138819d081e0f2c0db80b78702034c0ef8241016e0e8c0be8185020a08540ae8017183e023465180e31782064205bc1df01a6063c0d281e50842146c05b8a6906dd02de05b828b052220540f38329005e013c0b38a1b010a00540fdc135181d079e148828b0f8e057205bc241011a03a419480b683cb06940ef80d3031e0904139824903c7256448c8aad07d5077e0ef80d30002185404eca2d0712027435741e188760d34163811c83bf0e2406981dd16c228b420884c10972115c2218aa905a61b3c45586d5130e0ea415088f717c624420eecc1f16c207265bd81c786f62e4a0d8c2db0a2a026a0d2c21501a5066610a815c831f085459c406f80de330205bc21502ba07f405b418d930e0432090c2ff1291034e06981210a5d05ce3ab83110eb5034e09080d300ee269c0af83f9082612ec23782971059034e09080d300ee090400083f90f0e104c52684bb12b220b403e846f02d630ac11d416b984e1c9a090c0d3071204841d1807714a206c45bd8b9307c60ac4214880282cb26cc412412181a601dc5bd8b930562048420e843b04820e241c68225053222ec168413f835607da093c35b125d04964018539170d048640d83e3190a0dbc0a08b0315e6205a033c0670309047621d83490f6e08d208ac3a3030903de0d583a314a2321429240d387120004069838d01ee04ac059810d07f206fc29f40f7825602cc18a830d07f206fc29f80f681ab0c5406a410d886e0bfc34a40f78d2e0bfc35a40d38d5e0e041c6800101a503c6156869a81a71fec04e8abf0166250c095409d8d2a034c04e8317082a10da069c315061a120c36183a70d89032e27c88aa81871b442f2409998ce2a82049c40d07de0bdc0fc8140811f0124137804f02d5021e398888112522b4c497406590e63014438405984fe011a006c00b001a0d7a023cac3102500460238a55079d0006008838500ca083c0e280110272000402c8409040e08844fe8011038a0884204820f0272081c5ed80a7101a029404c8c34800308840088059081201940e2820f0272081c5ed80a7101a28640008b41156e07ec28285130a7a13bc2c3404d81d20134071405980220e1403287670002016427d8a7e80b3019411080110816071407b8139040e2f6c078880d033100de09e8037005d014e5e180e480232894008403b857e1442008c0f7010e000401d839509f6201c1c6801105b60b9c1ca8a1901a604541c980528077021c16d80f70022071401d838b054e106c1518a57098a201a01dc0f70022021c1108a19038a000401d808f072e0164369408f85b61f4c047841f14a5021e07b80110196101c06181c5010e024c63f813f01ee0044065818d0846084a065c0010186024c30940c381ee00440e2822115ca2adc20f8115024e04940618407027e081c4fe80ca818703dc0088001143200ec299408f824e0d5c1ac859d156d00ee2c385050a7a144c2b0803b0ae5006611e8315099100060008a1900c9000600c838100320194093820f156e024c00c812700ca083c3e984250002298c1b7838d156e0d5c04c808e800300640938065041e2adc0498019024e01941078ab7004e)) (q (ReplayFast.packedGroup 6 0xc01280aa825b05c4039821904aa094c10a8167087603b41cb8489025902ae0558b9d05d105c6039843b0432085411a81b7034e0d341a489ef01e626b41cb4167836e0e5a039c21909be059c120817104aa08541208073148905c610a818f138a0e5a0b3c21909be08540cb81a504a605dc26f8017072e06dc5b3816702e2169c0a98006834b085426f818f072e06dc11a41978432137c10a8a0a831f08540bbc13914dd0436193844f141901ce039810c82eb0b941458c2282e70fa44d98aa282d7044c0bd41438d322a8c3e2413b86320b5202fc32300bd04b602f82c702762b42093c4071779049615e891c821b320c071410b87562662057c2b3015d03de15f84a681df15b459e40ed8842109413d40e7812a039c17440e18482095413a40d587d20fb423d40d3854624e2065c2bf06d5031e39081110f01030e4f28b6a805700ac4c684f111d501260848048817b0acc29a40b9804a04ca020c04103cd02ce0c88105040d00d601a87ec8163003c0e5813518fd02be5e4808d15ae0a3c10440a1899e018e22f846f00d50046000801080972dec5c982b10596077c077804b00c5027621c8bce811f0a1c1cd406380c609da043c241045609ea035cb1b147a325a008c011123201e41b0808700d60c04427850b062216b42db808f0b8d01ae035808706220c2c3ea808f105501ae04383110eae1d840358aee811f2c3425c8467015d021e0088555010e004404e80a1011e2c3425c84670fe2212c057c251150102866058914813b004428e408f961a130422184bb093e0fcc155406b863a0c443c2401180f210ec03581ab19ae023c0088348811f01ac0d5808700f2335c02e808f01ea097c02782d1172501ae03c806b036a077c03780ef16f501ae03580790876335c1a48b9301ea0b2c025406b810e01ac04e406f83be01bc4fb409d80f2021c66b808f01ea097c027804a811f017421d8b0f069612b2043c079087206dc04383a1179e0abc2924087813a028404383f90de2023c1e2843f0e19021e043875c81430e4c1b0809d109e02bc05083830a522c3425d846f07e602c455a843f13461d2a058c78d0b66275a050cb0d0976117c0b980a1162102be58684bb091e13cc55a870918b61c0a050c36102e615641888ab50de9027603c81b70872335c04e81f7179d027603c81b719ae0cac0d481df01da012a047c3c50ea1021e1e286fc80f300040958065825a015601e80550aed007e00f807480ab000402a80650d660c3c486406580aa001c58684c308fa12ec237845f09720fcc03c830f00c901e6356864b0ce60d4c1e640658cda04ac05c882a80ab0004095830d03e6015451180a316a5015614181c1100e092c29d82ea800f001c177405386a22dfa021c0bd01420722003c03d0aee001c10a843b166e014c02183c50e620c543214043800e327c0214053800e327c0954007800e00f4029822b17262dec1588b6f016202bc03e8807050615dc4aa806516f2080a029c055007a019445487e100a50196000812a80ab000401e87fb0256014e20984bb0972123c2bb80b3144606fc1334043961a12ec10181d30255004621d80f5069a03341628c4a800f0e0c0088bf10876001c1e0834c800f08fc1d081b7175e0b34021800700a607dc5824053858e08fc1d082a88023000401e807900220f045c94011807a004400080788023014c12481b70872000401e8065045607a4212805d00220b341a481e1063203d45ba8b47157e201c03e8283025601544cc874902ea214202ac05516f212545d6870c80cb0e4c3fd8001007a021c20884bb091e213c047862700ca074c3a689ab0e61019600080650f5d023e1018577156a04aa043c89d0b1d014e04381b700a6321c21c8393011e0d24192858e811f0e4c01e884f0ff6000420884bb091e11b410180d50c4e01540e982850f25014e0db8c8700a6021e000803d00f31b543668203156a193a032c0010f2626ac5ec405594822dac4d04053836e0e4c21c8001007a09dc21283cf058e014c44e832e80a710e41a4404b83ca077a01ec381071a00f404e807901a6103c1c4843d00960e8c1238a83010632141f183e7028204940b281f71612014c0bb81fa8097012c20780d300f200f41c480550686031c53582db081a0a2c4118ac1028207dc257880e80ab01e401e882d03c621d412689188097103c03c809d007a0e2421e8ad7011a28b420984c108ae110c02a804b110607740b580f715a60faa02ac3a3048e2a0c642814116122e9412e404b807a01e404e8ad7145a104c26084570712256407b887512321cb4416403d871a034c04e838901c201e402583a3048e020c092828300aa28b420984bb098212e424f845508ae110c5548461010e00f40658065032e07f2032c8e9052a24ba01ec00100f228b420984c108ae12e45548461010e110c04e83a3048e020c092829101a60a2c40a80650aae023c63a8135181e057c01e8b3109da09342e2403d8f1a00f45dc85c480cb28b420984b915521304221809d048e0e8c03c80c3180e2d3c1d4819d02fa057c42385a5142a01940d288f68187104c25c84610982110c0c74087945a030c0868c570216021c1868be112d5021e4a889710bbe228a02ac28b05220b6c20682f5158214540f5404b813a0e2407080790002012c51684130976130424f84570886) (ReplayFast.packedGroup 6 0x140244017802e201a014c1bb023e272c0ff40178572072c0e68029006200541448b61002e0f9c0c6840d01522822014c40d05b60ae40e581cd00ea005417b81f505122d841f38029141200bc0278153079100a620682db0572072c0e68075002a0bdc0fa828916c206b4014407580ea07140e682b905c6271c10d8535193501d60e582e3074601d2033c01700ce00ba06bc0150a6a026a064c0010c29001e116839100020324003854e8193001c11180f30f0d001e09d83910192001c21a82a7072a0e2c456862501ae03cc4c0867f152e0cb417c81251529035e21a82a712960bec079898081930a0c00380c90432035c1c880ef16f21bea077c435166d035e0df812106a20a0c0648b2d03a9001e09080c902760a0c06b80ef000e2daa077c435054e07741c580ef030624dc58e830f0d6d03be0ac81dd071603bc190860c83bb04840778bb709a2122c1d5843508320fc41bc40d7872a03bc09d8283024207740f480ab01ae12aa0f4c15904320e2c2de41dd871603bc09d8283024210d41538219139204343ef8bf90fdd056609080ef075610d420c83f102760a0c1c58a0902b208d4124842d099e123c5b58087076e03cc36640ef872a07a4077861f086a0a9c0778b2b0c120bec54340ef83d203bc597834481df10d4504815903d207740df8121019210641ed820501da12843a1838b01dd0816543843508320f7c15382fb15aa19c2077c985022203ba0f4c3b701e610d420c83df03a20e2c58e868a83bb0e2c09082190ff20d4409d8283086a0d8c24683d908320fc41bb413b886a2e7a090c121070a0faa090c391024203ce0798435172632540788b6e824310d420c83df163a04840e8839507161a2a090c001024103ce21a841907be0b9c1538219096e03cc09d4121870a09541c887ad0f5e10d420c83f102421e3209dc435069104c617d8a8a81af0c6415d8b0e819301f421a80c8817b081420b408980021e7a011c0d70276008c186813106c207745e482b3017a0234141808914b607a412183f716a60e1c4914243848623e20eec13100460c340ee813a84872d4c1f988fe83bb17cc2f583f708262d4c25d828308be0bac52f807d0a9e2c6c2a4413180460c3409d80d70262155c5e48025056602f456a808d01122a8c0f4803d02360112098c023061a04ec0ee803d02621cd458c810f00fa153c0ec846509862c3420983f711fd0776011830d01ae04ec47a891b07ee17c420987cb0972247455481b51241008e0ee80d7027613841b080a31792009405e808d0506008c0f48a5b16a60e1c4b441dd81ae04ec0ee8bc9004a02f456a82dd05be090c01e80d50089090e06b813b03ba1f2c051841309722aa4260844312c2258c4b383a9180e0f0c1dd41dd8c1a028c20984bb08be00f4098810f03ba2c6403e81d90a9d077601e8449022e04a44128bf4827704ec27383f7082612ec2478243144504ee27382ff0d2a0e342bb412188762e4c15d813b0691035e177812103ba302439a8bc912b2035c1418b5317ed083e58d882c83bb0c4418582fd11e10486177840f09be0774090808d05d6097c180820e84bf0fcc1418b5317ee00f40988257821e1e1c636882c84ab00043c3425385b62dda128cb111059092e291878c8233152c08c4177837602fc5b5848d155205dc1868977015625ea122c1d308ee12a41354233800208ca121c20b0a45032e14280ca847b078c2504221872222ca020c247008100de00d8036808b008c022420f85fa1532086c8ad0a4e0e2c1128cbf021a0e240b38220821b32fc086803d021e31b440c410d8712059c11e8381071222cc107810c847b059c4598241087608541108381090e32b2107c4bb08be08dc41488050e02067c1078381104108de0978b10844b08944344229825e31b2112c38902ce08841c08b0d0982110c25d849f1166121c25e83bb066a20b446988d5151a1c6a110c8b310521c84474838102c2112c472421388060eac1278c3c842309440f240d385b6034a107c3ab1805017e236805e8417043c02a420981f62f42029c3ab00a630541dd42078b06162c1d68586840b12ec22f81d9025507fe3c683ad0f6107f64e1818083f70ea45c241ef87ea0d941ba41eb849a274208ac2e3022907a61df8cca83cf100c12783ab158907960b083a9046e0e7423983d109a62cc20f1c13f0801078640a820a80eb048c03a41df974627da08cc0970231072610a8b36837725b41868926836b0ff41d48bfc835300043c641a7874229820d2c79106221ea20cbc22b02b228220c7c015102a31420bbc92712622edc49a4171825e0f520b3c123007904de0e98ca0825f043c01e412d87fe11a40f7410d88262c341fa88e481d329c43b440d5825e046c00a404d85ce0bac16f804c81872fbc17440b9802201da055c0c3176d01b61158b36804b023415980e8800f2ecc24a4003842a009421d8003163a035400380ab0546026c036820504a602e2003c025000604dc21d8007017309542f04007842a2c7406a843b0b0a04d405c8395000e006206ac2e705d60f7c16f828f016223ba012c2150006009406a80ab08b503560a4802481570f7c06a4073878a1bc2012c2150219000e001817100e610ec12985970699000e10a812d00e610ec0b88255000609b425f4003842a10ec59b840b016204e40ae813308a6))) (q (q (ReplayFast.packedGroup 6 0x15c3878111070a292c4358541194d02062038421149101961b08b2b03b61a5202cc00700af32fc0008059010222b402d84bb091e015c12587810f1a043c02d84bb091e290414184b915521304221849f100e153404188b316561f2c02a4057997e0204456806500ae076c595408394820ea454881b5011d015e65f8081115a020c1f983c500b612ec24784b90e3e29041a98283191e015a041c8ad07a6043c02a88ad00b612ec24788e914820a0c1a9800107a6031c22f84b900120f5c2a683f7192220a2040ccbf01020d840b8810c8103000428b405980b208944564059997e02e4000833b0eea0164459838311b6268c4d24059997e016c25d848f14820a0c1a980010eea130422184b906c200a402c800d0a9a0fdc64789a480b3016438d81f10e2d01ae126806a80f7082c588407580221b32039c197010d01c6128878680cf0eac1a881ee80c30fb40de81d680bf067c5ff878c80b7016c011841680b72c342ba8b0d061e0c343598ad70bf1016645680290e41006e1c4821719722c7402a813d003628e457681010265015e3808001104e22b44148ab50ebd00de1f3803713a9013e0b9817505cd01361c2879c808f1e8439d83c512c500fe33a8315105500ce3c283150c9900be000802e806301f4026402f801a000a015c433013100a6000807300022ad43c34027866e0ccc575401f841e1e1a00ac009001a01dc00c400985b60b9c171800915ae007c16d80e7005e009c006803100660b6c17280090052025c013800d002a03ec1458409072d005600689b9003e0b6c1728029012e021417180e7001200540158109134e0822015c029001200ac3e785aa805700cc20483af05b60b8c00f80e7010a00344dc801505ca002456b802f004e00fc0bf805b005500fe20482f300660ebc16d82e3003e039c04289b9002a1114172800915ae00bc01382f900570efc08d803d0f4a00ac508403385b60b8c0048ad7003e039c0178029004e003404e8031846601dc12c85b1140d00be017806101c900a656b800d05b60f6c5bb402795ae003416d8405113d007e56b800d05b6320400f840505ed007e55f809701be021404a803315ae002400682db004e007c204835d005232dc4de84f7039e040408486a907462372014c2e3001a2afc06f8027003e00a403b8259006216c44f3403180662afc04a808506ba102404b80df001a0b6c27b81cf020219aa014c23501da07f200fc807003e00241cb8029157e007c0428ad7001a00cc004828b01aa00f40dd862f0c6617dc0d58b2b0ace03da014cabf003e037c56b800d190200cc004839701b2045408d8164804f2b5c0068233157e037c0d5802702a205ea013cad7001a08cc55f80df03560b8c4e18277084205445ca401f835e2afc1d080df05c6061404280310302007c0068479004e2b5c21882330836043c23c8095010a00cc00a8097018201dc0af89fb01fa16c417080291509009e55d81df0281007e21c81b31985005e24d89808013003400488a9072a003400b801f0022009c48b401f804e007a018c0ff0309009e00b8155100d005e1718017004e26c41ca8009001a08cc0384027801a01dc00f83950002201c141800d037606945b58495157e119403e8b1b159e1ef200fc395100e0a34000800d05b61e642f1801f06221fd43f781bf15be131a00fc7d915be2dc2004c80715ae0bbc0048ad7004e2afc56b800905b6005c171801f08420332013c055080a0062004c00d002e002416d8bc5004e2b0c468402795ae009c04f808100f61b241794027801a005c004828902250026144828d05060b6c0058009045e14c40138031137201da013c2db004d00c620282070ac215fc2b98a370b0d009e0238001039d005e006880716da050409f8258801b009c00688070512005c14e814c802f003400b8083004e201c20682db070e0162006c083009e00c401f800d00ae02741cb405788360722006c02702a2009c04182db17d6103400b8b61006e2b0c018805914ae00345fa403f8002061a01bc037137900c604182db002e024c033402796c2020c00b840d05b60294013800b0062003406283ee804f009c064880705120b6c2da8abf010a005409a82db1476103416d82f7004e032440382db0b6a0a2405480a701a607840ab82db004e02a406480a7002e013c0418abf15ba201c14480a50b6a021400a840d056a015c084807d01a6295c1a78319050605ac0d38169007e0ebc0cd805f02ee01d41f58a5b12bd034e0fc8b2308b60572054cabf0126009c00b80a50106295c0068c9f164e034c0838807053606ac0cc4093802e0b6c1f182e516da0504049818903ed02961c38026809306440b44027957e0124013808305b6005c20e806784c616aa024c083004e013c1d08396804f009c2068b48804f0b8c0418017081a0b6c0528807004e019c60d80a904fa2b0200fc049003d02a64de8afd0281020e15c80170152295c1ab82e30746048c041881e81532d8c1f189b3002e0b6c1728b6d02820b6c5b080a9137a273401740a987c6024a027cb61100e005c027841b07c60a9c16d8b6d0125013e10e804e80eb1e1c4168b1b08c611742288aa906c625f44c28be712fd013e00b840d100e09fc52b8abf05b60a8c17180010362021400382a701ae14d421081030212041c0f0817d1926062c053825c8093) (ReplayFast.packedGroup 6 0xc643f48b210fcd013e019803f00b2013c043842316bd021e019803f011a2b5c0718b430175020e1c2803e80df0e5401f405980de01642d081110bda00fc0238611033e032c04b406f813e00fa02cc16d0bda168401f83910066183c2ba803f0c220ea4188860b00de18344e9837f00b101be3078611075200fc1a98cb1012d013e0278617071600fa027cc53007d011e1c8803f8aea00fc0278047156a020a023c0470712013c043808b02c200fc037888f00022ee43cd408b811e011a027c047076e013c049804f00661434123803f00b612ec237845f00de020c588810f007a01ac4474083809e00040418046809f0004043803f00b612ec24780470116028402787848143021c01f805b0976123c520828306a612e41f98c8e8117021c01f805b0976123c023882b009f316c02740878142021c01f808b035102861c48046810f021c4b0803f008e0e0c02d84bb091e0284483896913560b2401540a1814200cc004803f0aca016c25c8aa9062220ac5a688f0814301bc449408782ce00fa023c03f008e059c04380a100021e6a050c03f0aea0fcc043805b0982110c25d849f014200043d082ab0f0902860d480878ade021c4208087107e00fc2ba83f300b6130422184bb093e0aac2a84087807e15d41f9806f0066011c123805b0982110c25d849f08de117c035888f11260aac4394047807e01bc02380a3010e028438987390aea0ea40f58704814300fc03783c5111e02844b04087814e15d4023803f00b612ec22f80a3162221045ff803f00b612ec22f80a3162207440238705033e021a053c12f007d028e023803f00de00043b7878d0dd202860cf8bff0ae9011e02380010f41011e01f81d1008e04bc01f805b0976117c5888842810f01bc3b78b11101101be043806f0c2e02840d5808700de20fc000879b007e15d4019824119ae092405140a1810e01bc41f80010f3600fc2ba80330482028439b40a380c632aa050c0a312c101be01f80330482004410a80a108761f4429680e100dd02860008787105a021c01f805b0976123c25c857507e625640508146814b328c0174087810e00fc019816706c200042ba824107121e8439d89710126028e58684bb08de2b9c51e823a810f00fc2ba8001010e095c01e4087807e15d40198001048210ec644878d04522102027c393005500fe2ba8033009e002449e83fd00021e8c42281c1007e25944b98353010e117458d807d15be0bac04cc2d705061332043c03f12ca013c019897306a6002449e83fd00021e8c42281c119220b5c56f8b1b08c61144133404f922e00cc027802b015e184a027c90b007e259414280010f461cf40888ae9108900fe4b9803f071225da01fc03f070206ec019890b00120e342ba893d00560df460a8c00807f00cc39e838912ee21142ba897300021e8c0e081e50422092412687eb112e08544818916806700fc00c804f010e2a9c0198661062a1f52019c087009e10cc01980a50aea1914567807d05ce08c41ef8bbc809f165418a85ec807f01e4000812b014600fc360803d0712043c36384130976130422f845503b201f455f8b1905d61ad4015828305fe0a54352403f8dfe00fc02a811b062a17b42a9804e807f0e2401f8055021e016c25d84c308be11f40ec8099062a080c06d8872814b00fc33640a186a60f1a04fc38b0c19026618a8908812f0e5401540939086023e1c4883e807f00cc00380190aea01540878c6d007d022e39c8ab512c100ce0008032810f194c35f408387121e6a040c0790aed015e02b83ad074e266a032c991090a264a02bc10b132d00ae02b802b1195015e1c2805680b30ebc4f8402b8c6e020402c802b00ae0004372839100ca22cc456823d01d203aa040c0570722020404188b30116133c247845f163601f402b82eb07160a0c5b588ac8107016438080811032020c45983ab03da0dc44d282470056015c5df83af03c615040a740818102020c459408180b2015c04086f3032a01640408701049a03ac086408187560edc1b8802b00ae02040438247084e0ebc0a789ed043a015c0f18540810f146452580568103015c21988ab00ae10d42198423134a023c65a40598102020c4598059021a044459d40818002020c45983ab00b20fec02b87550ebe020410c87688103067c53b405981020194456800100ae2ca402c40838722015a040c05704260882032c38b00ad01660038768805700ac02c8425083a015c03289e1116600043b4875f0f021e3404080830ea902060408056810709340e1812c80cb00ac02b80010ebe1b943c0839100b200ac0008769049a015c459819f04ca11d45548c6b070a1dfa015c05900ca21bc015810d084a015c20e802b115a0e7c459805900ca21b42108b650e1e06fc108880480cb109420e802b115a10845b2871900ca109420e802b115a015c1cf88b3033e04340f38bdd070a2382032c42500ae107401588ad073e22cc2108b650e4223a40cf806501ba20a2032c10d0057015c110806501061c8402c886f00ae09140e988d9095200aa041c0590106218402b8221010601940438716811f09340508c6a810f04dc04183ab00ae0e14457408380ae0884041831100ca015c043821d070a023c04983ab026d024e02b812711a5023e02b81270e35021e0328719033e04440dc84b10f65020e03280590842)) (q (ReplayFast.packedGroup 6 0x16c260844308ae0e04005837d09e9002e02d84bb08be00040124009871a0016019800300b612e455484bb08de0014000830d10ee20bc3c480271241000e00180090016090402d84bb08be0004018801e801700cc501800988760d340058215163a016c25d845f0002015408780090016085458e8055001e10ec00180f10022052c034801b0239004665c8042801f002c10a8b1d071a0202005c0171372002c1c6843b00060204120804a8017005c1c680050c2d000e00281670006002c0158492801700140b385768007000c00b8167000a2554115802d11861b32001c00b021e01540d5800b021e000c60f8167001e2f044ef400b8006255402d84bb08be0004038400382ce003400080050046002c08780030a6e147c636858080070854006800113d6000a005c215047e06ac0008035000610741ed83e702fa02c405940098a922c442a74005803a00841b080090022016c25d848f08be01e41068039000a002c007810f06ce148c5cc824b0506157420580610075003e0d58039006a00bc651804900d9002e00280790012016c25d848f00420b7416f81ab001600d40208aa28017043c08985230ab90016004801100f200841b0801507be004c007800b000a00e40178215031e2c2c4ef4015801600240108079007200441b0802f0a161102004c0790172016c25d848f00120fb40de81c5002a141c3c6401580b612ec22f8b16801300fc004805b008a000419884bb093e008412380cf081e005401180290752111c068839a808b12e455484bb093e008420780150012008c02283a9009e111a022c04510f500fe01f8021048e0004014403f80b612ec2478523021e170c3c9805b0976123c52082831072016c25d845f171500ee06183ee801300fc0108079001200ec1c18047110221c443c8b0d09722aa443d8033064210aa023c039013900ee0108079001200fc1b0855f10fa24cc0088039005600ec12481ab014900fe023803f1071011e01f804712660e0c4d18928808f00fc0008792807f098458684b9155212ec247840f0042005401f804506a629042918283021e015408c882d07e6323c3c3404591f2244c5a68832807f156c58684b9155212ec237845f091e008452085230506043c02a8119007e2dcc1c1803307ca0ba45d0807d10622c6c3c5403f906a009c3cf403b91f60d0448a402980b612ec237845f10661e3443d806b125d00964188b110f1500860128011004200a401d8001042a016c25d845f13e61e3403d870880770004014805b0976074c3c64029804a016c25d848f0a46043c010803b0052015461785a28077008401281b70022085402d84bb091e148c0878b3900a9008601d805b0976123c25c800100421e7c3a983f3007e0d4c5208283191e1c2a01fc03b0e9e0086022803b00b612ec22f848f008e2c6c03e8021044e1d42010c025002200ec10a836100a200fc010405180b612ec24f83a917be013e1cd83030065011e012803b00b612ec24f848f04c21c34384852315b6058c5ff4045804a004410a800100761bb403386eb007f04e4536403b80b612ec0e9803b007e00043c683a90a4100fe02d84bb03a6022201dc05b0976074c04480250002016c2608443077a12ec0e9849f091e09843c6824b199e064a013cc7115d60c140194025804e009401d8028804f0f14012c025003a1c42012c027007600fc0138079004a16a201fc05b09722aa425d846f08be009c03c850900d62bac21188a6804f016c25c8aa90fae20b4013850e807701e40128a250a9d009656b8bc9008a009201cc0390836056c59b40398072107412081ab02fa04144db403982a62702015c43b0356335c004834901ea071a010c74b0e9e1d140338750802f00ac00b836d004200ac087800105d6201c03e80230179008600b816700ee02d4000854f002e05c40158077021e00e403e80210a5d00e60ec846509862c342e040218482008421d8a3104b605e43e0402b807a005a00ec30d0065005e03b8017002215a200bc017016a00fa00bc01d00ea00740088bed003a004400b8c2f0925005e00e82cf0022005c015801d035600440b6803b00722f2c0fd891b03f60c444bf4039819e09841158a5d14fa03e401c81a0803b00fc100803f003a004401580471336248400887f907f2104c25d823f057e01fc0ce8cd70492018c428404793322dcc5b38c9d006601741528921053e051201fc01d0022015408783d50cc9007600e801110cd00ce01f838b009e01bc0158033007e011c15d8339111a0b0c1c88894808f013c0198051008e2252028c04f0066223c0288083112101460298574809f001c01f404d85160a4440a4033800200cc01f804d07161e6a026c001006600fc0268033007e0e443d0857501d600cc1268762806700fc0278575010e093c1ff81bf00b200cc0458b5f08662b5416b805109220d4c4ac405180662b5c01f838500a1022e0278575010e0ffc0df805900660d4456a80991791021e01f8391007e0e5401f8059010e2a9c045821f006600ac56b895b064e24ec26d813081170164043804f007e087c553857500662b5c5e4832705060e541c2802b139220744ab88cf0261021e0278059007e021c1c887e8810f00fc04383850fcd021e04387e30aea00cc045831f15ae1f72045ca1f0155021e01f857506722e341c883850576) (q (ReplayFast.packedGroup 4 0xe5420d800103450026004838b001a005c04a8018802f003400482911649003616d82e7001a021400c400d801a002400b80010136008c40382f50516007c00d844c803f106c20f8c3f14c9006e0128020802f2b5c00c40098002005c00d801f043a0e141d780091511007e1c784310dc5006e00d835106a62afc00b8807050601f400683850f1a2de43a5401b957e201c141807d00360d8c24a8465003d006e6208017801a2afc001807d100e0a0c019830d00362de400b4011861a0042013caf7004d00be190830d002900b60038019087601cc003802a804f0e040134003800602fa015c0030c2500a6001895c804f000c0dd401980060062012c00314cd008e00189168043000c2b0401b80061cba00bc0030f21005600188fc8027000c43f4011800624c2007c0031269002e0018836800b24b4001c00500b612ec22f8003000204ac11b81f28013015c032400380060e2400240038066000c18684d4800700cc002800f007a04a408b8aa3021e059c004801700b612ec22f8001061a050c00580110816000c11b802510662e8441c4003800600043cf876b0dce017c3c9401180220fba005c03d021e059c004801700b612ec22f80030002013403088070f3e1e34005876a8023043c00b800302a200da007c03d02ce00040b780b68017) (ReplayFast.packedGroup 3 0xa001c0008002800f00240038001015a291a000c00100150016002800b9412052453640038006159a003c00304b100061188000800b08740004003800e0006000800d002600a4004800b0382000c002801a8007000c1c480110065001600783fd049a00140018b31099e11bc11c803306420c1c0134003801e003400980330016093400c80170382000c004800506a60c3400a83fd05b2124200dc01d00290066004802f0065002e00e800a801f00740074013803a004a00bc0010051003601680228013002400c800915ae00aa004cabf080a00241298009071610142a288070122))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18033 : (runProg 6 (evenMask 217) (s18033,get4 s18033 0) p18033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [37] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h3 h12 h23 h28 h30 h46 h64 h80 h84 h93 h99 h102 h106 h108 h109 h116 h117 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u5 := (R u7 (R u3 Z307 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u39 := (R u7 (R u3 Z313 3) 7)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s18033 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5507 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1384,(R Z6794 u4 4),Z1384,Z1384⟩,(R u57 Z3032 57),(R Z4871 u12 12)⟩,⟨⟨(R u106 Z470 106),(R (R Z5607 u102 102) u127 127),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u65 Z1695 65),(R Z7735 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3635,Z4979⟩,⟨⟨(R u65 Z845 65),(R (R Z5725 u102 102) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2259,(R Z4108 u117 117),(R Z5223 u93 93)⟩,⟨⟨Z1126,Z5840,Z1126,Z1126⟩,(R u116 (R u84 Z2696 84) 116),(R Z4692 u127 127),(R Z5362 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5527 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1431 84),(R Z6937 u80 80),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u126 Z3201 126),(R Z4889 u12 12)⟩,⟨⟨Z525,(R Z5643 u117 117),Z525,Z525⟩,(R (R (R Z1893 u5 5) u33 33) u39 39),Z3805,(R Z5001 u127 127)⟩,⟨⟨(R u84 Z902 84),(R (R Z5742 u102 102) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,Z2413,(R (R u3 Z4309 3) u127 127),(R Z5257 u127 127)⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R Z5865 u117 117) u127 127),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,(R u126 Z2813 126),(R (R Z4776 u12 12) u109 109),(R Z5394 u109 109)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5562 u93 93) u109 109) u117 117),Z290,Z290⟩,⟨(R u126 Z1542 126),(R Z7141 u108 108),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z3333,Z4934⟩,⟨⟨Z599,(R Z5679 u127 127),Z599,Z599⟩,Z2044,Z3862,(R Z5030 u109 109)⟩,⟨⟨(R u84 Z1002 84),Z5796,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u46 Z2469 46),(R Z4428 u102 102),Z5295⟩,⟨⟨(R u57 Z1242 57),(R (R (R Z6004 u4 4) u35 35) u99 99),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u116 Z2910 116),(R (R Z4812 u12 12) u127 127),Z5437⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z5587 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1606,(R (R Z7457 u80 80) u108 108),Z1606,Z1606⟩,Z3566,(R Z4958 u109 109)⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5698 u117 117),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,(R u121 Z2123 121),(R (R (R u3 Z4017 3) u12 12) u109 109),(R Z5055 u127 127)⟩,⟨⟨Z1032,(R (R Z5824 u109 109) u117 117),Z1032,Z1032⟩,Z2560,(R Z4548 u102 102),(R (R Z5329 u93 93) u102 102)⟩,⟨⟨Z1331,Z6492,Z1331,Z1331⟩,(R u121 Z2957 121),(R Z4842 u12 12),(R Z5480 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5513 u93 93) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1391,(R (R (R (R Z6841 u4 4) u28 28) u35 35) u99 99),Z1391,Z1391⟩,(R u121 Z3058 121),(R (R Z4875 u12 12) u127 127)⟩,⟨⟨Z477,Z5622,Z477,Z477⟩,⟨(R u106 Z1740 106),(R (R (R Z7753 u28 28) u35 35) u99 99),(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z3716,Z4984⟩,⟨⟨(R u65 Z854 65),(R (R Z5729 u102 102) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2310,(R (R u3 Z4197 3) u93 93),(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R u71 Z1161 71),(R Z5846 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u116 (R u84 Z2705 84) 116),Z4724,(R Z5367 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5531 u93 93) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1435 84),Z6976,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z3231,(R (R Z4894 u12 12) u117 117)⟩,⟨⟨(R Z540 u67 67),(R (R Z5655 u102 102) u109 109),(R Z540 u67 67),(R Z540 u67 67)⟩,(R (R Z1923 u109 109) u117 117),Z3827,(R Z5006 u102 102)⟩,⟨⟨(R u84 Z906 84),(R (R Z5746 u102 102) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R Z2450 u109 109) u127 127),(R Z4340 u109 109),(R Z5262 u102 102)⟩,⟨⟨Z1217,(R (R Z5870 u117 117) u127 127),Z1217,Z1217⟩,Z2827,(R (R Z4783 u12 12) u127 127),Z5401⟩⟩,⟨⟨⟨(R Z298 u102 102),(R Z5566 u93 93),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1553,(R Z7295 u80 80),Z1553,Z1553⟩,Z3373,Z4939⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5683 u109 109) u117 117),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,Z2073,Z3875,(R Z5034 u109 109)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5801 u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R (R (R Z2503 u80 80) u108 108) u110 110),Z4460,(R Z5302 u127 127)⟩,⟨⟨(R u121 Z1271 121),(R Z6028 u4 4),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u116 Z2917 116),(R (R Z4817 u12 12) u93 93),Z5445⟩⟩,⟨⟨⟨(R u71 Z367 71),Z5592,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z7508 u108 108),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z3575,Z4963⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5704 u117 117) u127 127),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z4036 u12 12) u117 117),(R Z5200 u109 109)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5828 u109 109) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u116 Z2589 116),(R Z4628 u109 109),Z5340⟩,⟨⟨(R Z1339 u122 122),(R Z6548 u28 28),(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u121 Z2961 121),(R (R Z4848 u12 12) u127 127),(R Z5485 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5517 u93 93) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1423,(R Z6877 u4 4),Z1423,Z1423⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4880 u12 12) u109 109)⟩,⟨⟨(R u106 Z481 106),(R Z5627 u109 109),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u106 Z1758 106),(R Z7791 u108 108),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z3778,Z4988⟩,⟨⟨Z882,(R Z5733 u102 102),Z882,Z882⟩,(R u62 (R u46 Z2362 46) 62),Z4244,(R Z5236 u102 102)⟩,⟨⟨(R u71 Z1169 71),(R Z5853 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u116 (R u84 Z2710 84) 116),(R Z4739 u12 12),(R Z5371 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5537 u93 93) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1440 84),(R (R Z6997 u28 28) u108 108),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u126 Z3301 126),(R (R Z4902 u12 12) u127 127)⟩,⟨⟨(R Z545 u67 67),(R (R Z5659 u102 102) u117 117),(R Z545 u67 67),(R Z545 u67 67)⟩,(R u71 Z2012 71),Z3833,(R Z5010 u102 102)⟩,⟨⟨Z910,(R Z5750 u102 102),Z910,Z910⟩,Z2454,(R Z4368 u127 127),(R (R Z5267 u102 102) u127 127)⟩,⟨⟨Z1222,(R (R Z5964 u4 4) u11 11),Z1222,Z1222⟩,(R (R Z2873 u117 117) u127 127),(R (R Z4799 u12 12) u93 93),(R Z5417 u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5576 u93 93) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1566,(R Z7353 u28 28),Z1566,Z1566⟩,Z3472,Z4949⟩,⟨⟨Z653,Z5687,Z653,Z653⟩,(R Z2079 u102 102),Z3883,Z5039⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5811 u117 117),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u57 Z2509 57),(R (R (R u3 Z4521 3) u102 102) u109 109),(R (R Z5309 u117 117) u127 127)⟩,⟨⟨Z1288,Z6292,Z1288,Z1288⟩,(R u57 Z2939 57),(R (R (R Z4825 u12 12) u93 93) u127 127),Z5451⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z5599 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1653 u80 80),(R Z7633 u28 28),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z3594,(R Z4967 u93 93)⟩,⟨⟨(R u71 Z748 71),(R (R Z5717 u102 102) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z2236 u99 99) u108 108),Z4072,Z5209⟩,⟨⟨Z1079,(R (R Z5832 u109 109) u117 117),Z1079,Z1079⟩,Z2613,(R Z4640 u109 109),Z5347⟩,⟨⟨(R (R Z1364 u11 11) u28 28),(R (R Z6652 u35 35) u99 99),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,Z3018,(R (R Z4853 u12 12) u102 102),(R Z5490 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z5521 u93 93) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1427,Z6920,Z1427,Z1427⟩,(R (R Z3120 u108 108) u122 122),(R Z4884 u12 12)⟩,⟨⟨(R u106 Z486 106),(R (R Z5631 u109 109) u127 127),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1857,(R Z7843 u108 108),Z1857,Z1857⟩,Z3786,Z4995⟩,⟨⟨Z895,(R (R Z5737 u102 102) u127 127),Z895,Z895⟩,Z2401,(R Z4272 u102 102),(R Z5250 u109 109)⟩,⟨⟨(R u71 Z1175 71),(R (R Z5859 u117 117) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2735,(R Z4749 u12 12),(R Z5390 u109 109)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5541 u93 93) u102 102) u127 127),Z247,Z247⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z7061 u35 35) u99 99),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u126 Z3305 126),(R Z4926 u102 102)⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5672 u109 109),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,(R u71 Z2023 71),Z3858,Z5024⟩,⟨⟨(R u84 Z952 84),(R Z5791 u109 109),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2459,(R (R Z4408 u93 93) u117 117),(R (R Z5288 u109 109) u117 117)⟩,⟨⟨Z1228,(R Z5984 u4 4),Z1228,Z1228⟩,Z2888,(R Z4804 u12 12),(R Z5425 u93 93)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5581 u93 93) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1601 u93 93) u127 127),Z7369,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,Z3548,Z4953⟩,⟨⟨Z663,(R Z5692 u127 127),Z663,Z663⟩,(R u57 Z2095 57),(R (R Z3996 u12 12) u93 93),Z5048⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5819 u109 109) u117 117),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u121 Z2542 121),(R Z4532 u102 102),(R Z5319 u109 109)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z6424 u19 19) u35 35) u99 99),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4837 u12 12) u127 127),(R Z5458 u102 102)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z5603 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1657 u80 80),Z7659,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z3616,(R Z4973 u93 93)⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R (R Z5721 u102 102) u117 117),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,(R (R Z2240 u99 99) u108 108),(R u3 Z4093 3),(R Z5218 u117 117)⟩,⟨⟨Z1114,(R (R Z5836 u109 109) u127 127),Z1114,Z1114⟩,(R (R (R Z2638 u19 19) u35 35) u52 52),(R Z4660 u117 117),(R Z5355 u109 109)⟩,⟨⟨Z1373,(R (R (R Z6741 u4 4) u35 35) u99 99),Z1373,Z1373⟩,(R u57 Z3022 57),(R (R (R Z4858 u12 12) u102 102) u127 127),(R Z5498 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5508 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1386,(R Z6795 u4 4),Z1386,Z1386⟩,(R u57 Z3033 57),(R (R Z4872 u12 12) u117 117)⟩,⟨⟨Z472,Z5618,Z472,Z472⟩,⟨Z1712,(R Z7736 u28 28),Z1712,Z1712⟩,Z3656,(R Z4980 u102 102)⟩,⟨⟨(R u65 Z847 65),(R (R Z5726 u102 102) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u46 Z2297 46),Z4112,(R (R Z5224 u93 93) u102 102)⟩,⟨⟨Z1127,Z5841,Z1127,Z1127⟩,(R u116 (R u84 Z2699 84) 116),Z4704,(R Z5364 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5528 u93 93) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1432,(R (R (R Z6939 u35 35) u80 80) u99 99),Z1432,Z1432⟩,(R u126 Z3203 126),(R (R Z4890 u12 12) u117 117)⟩,⟨⟨Z529,(R Z5647 u117 117),Z529,Z529⟩,(R (R Z1919 u102 102) u109 109),Z3806,(R Z5003 u102 102)⟩,⟨⟨(R u84 Z903 84),(R (R Z5743 u102 102) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,Z2432,(R Z4312 u127 127),(R Z5259 u102 102)⟩,⟨⟨(R (R (R Z1207 u8 8) u20 20) u23 23),Z5866,(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,(R u126 Z2816 126),(R Z4777 u12 12),(R Z5395 u109 109)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R Z5563 u93 93) u109 109),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u126 Z1544 126),(R (R Z7238 u11 11) u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z3335,(R Z4936 u127 127)⟩,⟨⟨Z609,(R Z5680 u109 109),Z609,Z609⟩,Z2047,Z3864,(R Z5031 u109 109)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5797,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z2472,(R Z4440 u109 109),(R Z5297 u127 127)⟩,⟨⟨(R u57 Z1248 57),(R Z6008 u4 4),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u116 Z2911 116),(R (R Z4813 u12 12) u93 93),(R Z5439 u117 117)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z5589,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1614,(R Z7458 u80 80),Z1614,Z1614⟩,Z3568,Z4959⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z5699,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,(R u106 Z2171 106),(R (R Z4020 u12 12) u109 109),(R Z5056 u127 127)⟩,⟨⟨(R (R (R Z1044 u5 5) u17 17) u23 23),(R Z5825 u109 109),(R (R (R Z1044 u5 5) u17 17) u23 23),(R (R (R Z1044 u5 5) u17 17) u23 23)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4620 u127 127),(R (R Z5332 u93 93) u109 109)⟩,⟨⟨(R Z1336 u122 122),Z6512,(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R u121 Z2958 121),(R Z4843 u12 12),(R Z5481 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5514 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1392,(R (R (R Z6844 u4 4) u28 28) u108 108),Z1392,Z1392⟩,(R u121 Z3059 121),(R (R Z4876 u12 12) u109 109)⟩,⟨⟨Z478,(R Z5624 u127 127),Z478,Z478⟩,⟨(R u106 Z1746 106),(R (R Z7763 u28 28) u108 108),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z3742,Z4985⟩,⟨⟨(R u65 Z856 65),(R (R Z5730 u102 102) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u62 (R u46 Z2351 46) 62),Z4204,(R Z5232 u93 93)⟩,⟨⟨(R u71 Z1163 71),(R Z5847 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u116 (R u84 Z2707 84) 116),(R Z4732 u127 127),(R Z5368 u102 102)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1437 84),(R Z6978 u108 108),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4899 u12 12) u117 117)⟩,⟨⟨(R Z541 u67 67),(R Z5656 u102 102),(R Z541 u67 67),(R Z541 u67 67)⟩,Z1925,Z3828,(R Z5007 u102 102)⟩,⟨⟨Z907,(R (R Z5747 u102 102) u117 117),Z907,Z907⟩,(R (R Z2451 u109 109) u127 127),Z4344,(R Z5263 u102 102)⟩,⟨⟨(R u84 Z1219 84),(R (R Z5871 u117 117) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2830,(R Z4787 u12 12),(R Z5402 u127 127)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5568 u93 93) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1554,(R Z7298 u80 80),Z1554,Z1554⟩,Z3415,(R Z4941 u102 102)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5684 u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,Z2074,Z3880,(R (R Z5035 u109 109) u127 127)⟩,⟨⟨(R u84 Z1008 84),Z5804,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R Z2504 u80 80) u110 110),(R Z4468 u127 127),(R Z5303 u117 117)⟩,⟨⟨(R u121 Z1276 121),(R (R Z6196 u11 11) u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2920,(R (R (R Z4818 u12 12) u93 93) u109 109),Z5447⟩⟩,⟨⟨⟨(R u71 Z370 71),Z5593,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7518 u108 108),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z3579,Z4964⟩,⟨⟨(R u71 Z742 71),Z5705,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z4060,Z5203⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5829 u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,Z2596,(R Z4632 u109 109),(R Z5341 u102 102)⟩,⟨⟨(R Z1340 u122 122),(R (R Z6556 u28 28) u108 108),(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R u121 Z2962 121),(R (R Z4850 u12 12) u102 102),(R Z5486 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5518 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1424,Z6889,Z1424,Z1424⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4881 u12 12) u109 109)⟩,⟨⟨(R u106 Z482 106),(R (R Z5628 u109 109) u117 117),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1761 u102 102),Z7795,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z3780,(R Z4990 u127 127)⟩,⟨⟨(R u84 Z891 84),(R (R Z5734 u102 102) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u62 (R u46 Z2364 46) 62),Z4248,(R Z5239 u109 109)⟩,⟨⟨(R u71 Z1171 71),Z5854,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u116 (R u84 Z2711 84) 116),(R (R Z4740 u12 12) u102 102),(R (R Z5372 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1443,(R Z7005 u108 108),Z1443,Z1443⟩,(R u126 Z3302 126),(R (R Z4903 u12 12) u127 127)⟩,⟨⟨Z574,(R Z5660 u102 102),Z574,Z574⟩,(R u71 Z2013 71),Z3835,(R (R Z5011 u102 102) u127 127)⟩,⟨⟨Z915,(R (R Z5751 u102 102) u127 127),Z915,Z915⟩,(R u46 Z2455 46),(R Z4372 u93 93),Z5279⟩,⟨⟨Z1223,(R Z5968 u4 4),Z1223,Z1223⟩,(R (R Z2875 u117 117) u127 127),(R Z4800 u12 12),(R Z5419 u93 93)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5577 u93 93) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1584,Z7364,Z1584,Z1584⟩,Z3473,Z4950⟩,⟨⟨Z654,Z5688,Z654,Z654⟩,Z2081,Z3886,Z5040⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5815 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u57 Z2512 57),(R (R Z4524 u102 102) u109 109),(R Z5311 u127 127)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6328 u80 80),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u57 Z2941 57),(R Z4826 u12 12),(R Z5453 u127 127)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R (R Z5600 u102 102) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1654,(R Z7639 u108 108),Z1654,Z1654⟩,Z3596,(R (R Z4968 u93 93) u102 102)⟩,⟨⟨(R u71 Z749 71),(R Z5718 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z2237 u99 99) u108 108),(R Z4080 u102 102),Z5210⟩,⟨⟨Z1082,(R (R Z5833 u109 109) u117 117),Z1082,Z1082⟩,(R (R Z2634 u35 35) u52 52),(R Z4644 u109 109),Z5349⟩,⟨⟨(R (R (R Z1365 u11 11) u19 19) u28 28),Z6664,(R (R (R Z1365 u11 11) u19 19) u28 28),(R (R (R Z1365 u11 11) u19 19) u28 28)⟩,(R u57 Z3019 57),(R (R (R Z4855 u12 12) u102 102) u117 117),Z5491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z5523 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1428 84),Z6923,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u126 Z3195 126),(R Z4886 u12 12)⟩,⟨⟨Z487,(R Z5634 u117 117),Z487,Z487⟩,(R u116 Z1860 116),Z3787,Z4997⟩,⟨⟨Z897,(R (R Z5739 u102 102) u117 117),Z897,Z897⟩,Z2402,(R Z4284 u109 109),Z5251⟩,⟨⟨Z1177,(R Z5861 u127 127),Z1177,Z1177⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4750 u12 12) u127 127),(R Z5391 u109 109)⟩⟩,⟨⟨⟨Z267,(R Z5556 u93 93),Z267,Z267⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7070 u80 80),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u126 Z3306 126),(R Z4929 u109 109)⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z5673,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,Z2030,Z3859,(R Z5025 u117 117)⟩,⟨⟨(R Z969 u67 67),(R Z5793 u109 109),(R Z969 u67 67),(R Z969 u67 67)⟩,Z2461,(R Z4412 u93 93),(R Z5289 u109 109)⟩,⟨⟨Z1232,(R Z5988 u4 4),Z1232,Z1232⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4805 u12 12) u109 109),(R (R Z5427 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5582 u93 93) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z7444 u28 28) u80 80),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z3550,Z4954⟩,⟨⟨(R u46 Z665 46),Z5695,(R u46 Z665 46),(R u46 Z665 46)⟩,(R u121 (R u106 Z2112 106) 121),(R Z4004 u12 12),(R Z5050 u127 127)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5820 u109 109),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u121 Z2547 121),(R (R (R u3 Z4537 3) u102 102) u117 117),Z5320⟩,⟨⟨Z1317,(R Z6428 u19 19),Z1317,Z1317⟩,(R u121 Z2954 121),(R (R Z4838 u12 12) u102 102),(R (R Z5460 u102 102) u117 117)⟩⟩,⟨⟨⟨Z436,(R (R Z5604 u102 102) u117 117),Z436,Z436⟩,⟨(R Z1658 u80 80),(R Z7688 u28 28),(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z3617,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R Z5722 u102 102),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,Z2247,Z4096,Z5219⟩,⟨⟨Z1123,(R (R Z5837 u109 109) u127 127),Z1123,Z1123⟩,(R u116 Z2646 116),Z4664,Z5356⟩,⟨⟨Z1374,(R (R Z6748 u4 4) u11 11),Z1374,Z1374⟩,(R u57 Z3029 57),(R (R Z4868 u12 12) u109 109),(R Z5502 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5509 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1388,(R Z6818 u4 4),Z1388,Z1388⟩,(R u121 Z3047 121),(R Z4873 u12 12)⟩,⟨⟨(R u106 Z473 106),Z5620,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1724,(R Z7740 u28 28),Z1724,Z1724⟩,Z3661,Z4982⟩,⟨⟨(R u65 Z849 65),(R (R Z5727 u102 102) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u46 Z2299 46),Z4116,(R (R Z5227 u93 93) u109 109)⟩,⟨⟨Z1128,(R Z5842 u127 127),Z1128,Z1128⟩,(R u116 (R u84 Z2701 84) 116),(R Z4712 u117 117),(R (R Z5365 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5529 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1433,(R Z6955 u108 108),Z1433,Z1433⟩,(R u126 Z3208 126),(R Z4891 u12 12)⟩,⟨⟨Z535,(R (R Z5649 u117 117) u127 127),Z535,Z535⟩,(R (R (R Z1921 u102 102) u109 109) u117 117),Z3823,(R (R Z5004 u102 102) u109 109)⟩,⟨⟨(R u84 Z904 84),(R Z5744 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2434,Z4320,(R (R Z5260 u102 102) u109 109)⟩,⟨⟨(R u84 Z1209 84),(R Z5868 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z2821 u102 102) u117 117),(R Z4778 u12 12),(R (R Z5396 u109 109) u127 127)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R Z5564 u93 93) u109 109),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u126 Z1545 126),(R (R (R Z7253 u11 11) u28 28) u108 108),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z3339,Z4937⟩,⟨⟨(R Z646 u93 93),(R Z5681 u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,Z2061,Z3866,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R u84 Z1004 84),(R Z5798 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R (R Z2501 u108 108) u110 110),Z4444,(R Z5299 u117 117)⟩,⟨⟨(R u121 Z1265 121),(R Z6012 u4 4),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2914,(R (R Z4814 u12 12) u93 93),Z5441⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z5590 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7460 u80 80),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z3570,Z4960⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5701 u127 127),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z4024 u12 12),Z5196⟩,⟨⟨(R Z1070 u93 93),(R Z5826 u109 109),(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R u3 Z4621 3) u109 109),(R Z5333 u93 93)⟩,⟨⟨(R Z1337 u122 122),Z6532,(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R u121 Z2959 121),(R Z4846 u12 12),(R Z5482 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5515 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1421,(R (R Z6845 u4 4) u28 28),Z1421,Z1421⟩,(R u121 Z3060 121),(R (R Z4877 u12 12) u109 109)⟩,⟨⟨(R u106 Z479 106),(R Z5625 u109 109),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u106 Z1752 106),(R Z7787 u108 108),(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z3775,Z4986⟩,⟨⟨Z859,(R (R (R Z5731 u102 102) u109 109) u127 127),Z859,Z859⟩,(R u62 (R u46 Z2356 46) 62),(R (R u3 Z4221 3) u109 109),(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R u71 Z1165 71),Z5850,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u116 (R u84 Z2708 84) 116),(R Z4734 u12 12),(R (R Z5369 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5535 u93 93) u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1438 84),(R Z6988 u108 108),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R Z3233 u61 61) u64 64),(R (R (R Z4900 u12 12) u117 117) u127 127)⟩,⟨⟨(R Z543 u67 67),(R Z5657 u102 102),(R Z543 u67 67),(R Z543 u67 67)⟩,(R u46 Z1926 46),Z3829,(R (R Z5008 u102 102) u117 117)⟩,⟨⟨Z908,(R (R Z5748 u102 102) u117 117),Z908,Z908⟩,(R Z2452 u127 127),(R Z4356 u117 117),(R (R Z5264 u102 102) u117 117)⟩,⟨⟨(R u84 Z1220 84),(R Z5872 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2836,(R (R Z4788 u12 12) u102 102),Z5409⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5569 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1557,(R (R (R Z7300 u35 35) u80 80) u99 99),Z1557,Z1557⟩,Z3470,(R Z4944 u109 109)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5685 u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,Z2076,Z3881,Z5036⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5806 u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R (R (R Z2506 u80 80) u108 108) u110 110),(R u3 Z4477 3),(R Z5306 u127 127)⟩,⟨⟨(R u121 Z1277 121),(R Z6232 u11 11),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2924,(R (R Z4819 u12 12) u93 93),Z5448⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z5594 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1634,(R (R (R (R Z7590 u19 19) u28 28) u35 35) u99 99),Z1634,Z1634⟩,Z3589,(R Z4965 u127 127)⟩,⟨⟨(R u71 Z745 71),(R Z5706 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z2210 u35 35),Z4064,(R Z5207 u127 127)⟩,⟨⟨Z1076,(R Z5830 u109 109),Z1076,Z1076⟩,(R u116 Z2602 116),(R (R Z4636 u109 109) u117 117),Z5343⟩,⟨⟨Z1341,(R Z6568 u28 28),Z1341,Z1341⟩,(R u121 Z2963 121),(R (R (R Z4851 u12 12) u102 102) u109 109),(R (R Z5487 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5519 u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z1425 84),Z6892,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z4882 u12 12) u109 109) u127 127)⟩,⟨⟨(R u106 Z484 106),(R Z5629 u109 109),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1839 u35 35) u52 52),(R (R (R Z7823 u35 35) u99 99) u108 108),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,Z3783,(R Z4991 u102 102)⟩,⟨⟨(R u84 Z892 84),(R Z5735 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u62 (R u46 Z2368 46) 62),Z4256,(R Z5246 u127 127)⟩,⟨⟨(R u71 Z1172 71),(R Z5856 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u116 (R u84 Z2712 84) 116),(R (R Z4743 u12 12) u109 109),Z5383⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5539 u93 93) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1461,Z7056,Z1461,Z1461⟩,(R u126 Z3303 126),Z4922⟩,⟨⟨Z575,(R Z5661 u102 102),Z575,Z575⟩,(R u71 Z2018 71),Z3837,(R Z5021 u109 109)⟩,⟨⟨(R u84 Z945 84),(R (R Z5752 u102 102) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u46 Z2456 46),(R (R Z4392 u93 93) u109 109),(R Z5285 u109 109)⟩,⟨⟨(R u84 Z1225 84),(R (R Z5972 u4 4) u80 80),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2877 u117 117) u127 127),(R Z4801 u12 12),(R (R Z5423 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5578 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1585,(R Z7366 u108 108),Z1585,Z1585⟩,Z3519,(R Z4951 u127 127)⟩,⟨⟨(R u46 Z656 46),(R Z5689 u117 117),(R u46 Z656 46),(R u46 Z656 46)⟩,(R Z2082 u102 102),(R (R u3 Z3930 3) u102 102),(R Z5041 u127 127)⟩,⟨⟨(R u84 Z1013 84),(R Z5817 u109 109),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u57 Z2518 57),(R (R u3 Z4525 3) u102 102),Z5315⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6364 u28 28),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u57 Z2946 57),(R Z4829 u12 12),(R (R Z5456 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z5601 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1655 u80 80),(R Z7643 u28 28),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z3614,(R (R Z4971 u93 93) u109 109)⟩,⟨⟨(R u71 Z751 71),(R Z5719 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z2238 u108 108),Z4088,(R Z5211 u102 102)⟩,⟨⟨Z1088,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1088,Z1088⟩,(R (R Z2635 u19 19) u52 52),(R (R (R u3 Z4645 3) u109 109) u127 127),(R Z5352 u102 102)⟩,⟨⟨Z1370,Z6672,Z1370,Z1370⟩,(R u57 Z3020 57),(R (R Z4856 u12 12) u102 102),Z5494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z5525 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1429 84),(R (R Z6925 u35 35) u99 99),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u126 Z3197 126),(R Z4887 u12 12)⟩,⟨⟨Z522,Z5640,Z522,Z522⟩,Z1871,Z3789,(R Z4998 u117 117)⟩,⟨⟨Z899,(R Z5740 u102 102),Z899,Z899⟩,Z2404,(R u3 Z4285 3),Z5252⟩,⟨⟨Z1182,(R Z5863 u117 117),Z1182,Z1182⟩,(R (R Z2741 u54 54) u61 61),(R Z4772 u12 12),(R Z5392 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),(R (R Z5559 u93 93) u109 109),(R (R (R Z268 u2 2) u5 5) u8 8),(R (R (R Z268 u2 2) u5 5) u8 8)⟩,⟨(R u126 Z1539 126),(R Z7073 u80 80),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z3315 u127 127),Z4931⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5675,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,Z2041,Z3860,(R Z5028 u127 127)⟩,⟨⟨(R u84 Z999 84),(R Z5794 u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2463,(R Z4416 u93 93),(R Z5290 u109 109)⟩,⟨⟨Z1235,(R (R Z5992 u4 4) u28 28),Z1235,Z1235⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4807 u12 12),(R Z5429 u93 93)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z7448 u28 28) u80 80),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z3563,(R Z4955 u102 102)⟩,⟨⟨(R u46 Z667 46),Z5696,(R u46 Z667 46),(R u46 Z667 46)⟩,(R u121 (R u106 Z2117 106) 121),(R (R Z4008 u12 12) u102 102),(R Z5051 u117 117)⟩,⟨⟨(R u84 Z1017 84),(R Z5821 u109 109),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u121 Z2548 121),(R (R Z4540 u102 102) u117 117),(R Z5326 u127 127)⟩,⟨⟨Z1322,(R Z6448 u19 19),Z1322,Z1322⟩,(R u121 Z2955 121),(R Z4840 u12 12),(R Z5473 u109 109)⟩⟩,⟨⟨⟨Z440,(R Z5605 u102 102),Z440,Z440⟩,⟨(R u65 Z1692 65),(R Z7692 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3619,(R Z4976 u93 93)⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5723 u102 102),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,Z2248,Z4100,(R Z5221 u127 127)⟩,⟨⟨Z1124,Z5838,Z1124,Z1124⟩,(R Z2665 u99 99),(R Z4672 u127 127),Z5357⟩,⟨⟨Z1375,(R (R Z6753 u4 4) u11 11),Z1375,Z1375⟩,(R u57 Z3030 57),(R Z4869 u12 12),(R Z5503 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5510 u93 93) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1389,(R (R Z6839 u4 4) u28 28),Z1389,Z1389⟩,(R u121 Z3048 121),(R Z4874 u12 12)⟩,⟨⟨(R u106 Z476 106),(R Z5621 u117 117),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u42 42),(R (R (R (R Z7750 u28 28) u35 35) u99 99) u108 108),(R (R (R Z1734 u2 2) u33 33) u42 42),(R (R (R Z1734 u2 2) u33 33) u42 42)⟩,Z3665,(R Z4983 u109 109)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u46 Z2304 46),(R Z4120 u127 127),(R Z5228 u93 93)⟩,⟨⟨(R u71 Z1158 71),Z5844,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u116 (R u84 Z2702 84) 116),(R Z4716 u117 117),(R Z5366 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5530 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1434 84),(R Z6972 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z4893 u12 12) u127 127)⟩,⟨⟨Z538,(R Z5652 u127 127),Z538,Z538⟩,(R (R (R Z1922 u102 102) u109 109) u117 117),Z3826,(R Z5005 u102 102)⟩,⟨⟨(R u84 Z905 84),(R Z5745 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R Z2448 u109 109) u127 127),(R u3 Z4321 3),(R Z5261 u102 102)⟩,⟨⟨(R u84 Z1213 84),(R Z5869 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2826,(R Z4782 u12 12),Z5397⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R (R Z5565 u93 93) u109 109) u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u126 Z1546 126),(R (R (R Z7258 u11 11) u35 35) u99 99),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z3341,(R Z4938 u93 93)⟩,⟨⟨(R Z647 u109 109),(R Z5682 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,Z2064,Z3868,(R Z5033 u109 109)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5799,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z4456 u117 117),Z5300⟩,⟨⟨(R u121 Z1270 121),(R Z6020 u4 4),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u116 Z2916 116),(R (R (R Z4815 u12 12) u93 93) u102 102),(R Z5443 u102 102)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z5591,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7502 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z3572,(R Z4962 u117 117)⟩,⟨⟨(R Z703 u110 110),(R Z5702 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z4028 u12 12),(R Z5197 u102 102)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z5827 u109 109) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4624 u109 109),(R Z5338 u93 93)⟩,⟨⟨(R Z1338 u122 122),(R Z6536 u28 28),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u121 Z2960 121),(R Z4847 u12 12),(R Z5483 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5516 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1422 84),(R (R (R Z6849 u4 4) u35 35) u99 99),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z3071,(R (R (R Z4879 u12 12) u109 109) u117 117)⟩,⟨⟨Z480,(R Z5626 u109 109),Z480,Z480⟩,⟨(R u106 Z1753 106),Z7788,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z3776,(R Z4987 u117 117)⟩,⟨⟨Z864,(R Z5732 u102 102),Z864,Z864⟩,(R u62 (R u46 Z2358 46) 62),(R u3 Z4225 3),Z5235⟩,⟨⟨(R u71 Z1167 71),(R Z5851 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u116 Z2709 116),(R (R Z4737 u12 12) u93 93),(R Z5370 u102 102)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z5536 u93 93) u102 102),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1439,(R Z6992 u28 28),Z1439,Z1439⟩,(R (R Z3234 u61 61) u64 64),(R Z4901 u12 12)⟩,⟨⟨(R Z544 u67 67),(R Z5658 u102 102),(R Z544 u67 67),(R Z544 u67 67)⟩,(R u71 Z2007 71),Z3830,(R Z5009 u102 102)⟩,⟨⟨Z909,(R (R (R Z5749 u102 102) u117 117) u127 127),Z909,Z909⟩,(R (R Z2453 u109 109) u127 127),Z4360,(R Z5266 u102 102)⟩,⟨⟨(R u84 Z1221 84),(R Z5956 u4 4),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R Z2872 u117 117) u127 127),(R (R Z4791 u12 12) u109 109),(R Z5411 u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5574 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1560,Z7334,Z1560,Z1560⟩,Z3471,Z4945⟩,⟨⟨Z652,(R (R Z5686 u109 109) u127 127),Z652,Z652⟩,(R Z2077 u102 102),Z3882,(R Z5038 u117 117)⟩,⟨⟨(R u84 Z1010 84),(R Z5810 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2507,Z4492,(R Z5307 u117 117)⟩,⟨⟨(R Z1282 u93 93),(R Z6256 u28 28),(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2928,(R (R Z4820 u12 12) u93 93),(R Z5450 u117 117)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5597 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1637,(R (R (R Z7593 u19 19) u28 28) u108 108),Z1637,Z1637⟩,Z3591,(R Z4966 u93 93)⟩,⟨⟨(R u71 Z746 71),(R Z5707 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2234,(R Z4068 u93 93),(R Z5208 u93 93)⟩,⟨⟨Z1077,(R (R Z5831 u109 109) u127 127),Z1077,Z1077⟩,(R Z2611 u122 122),(R (R u3 Z4637 3) u109 109),(R Z5344 u109 109)⟩,⟨⟨(R (R Z1363 u19 19) u28 28),Z6600,(R (R Z1363 u19 19) u28 28),(R (R Z1363 u19 19) u28 28)⟩,(R (R u121 Z2964 121) u122 122),(R (R Z4852 u12 12) u102 102),Z5488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z5520 u93 93) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1426,(R (R Z6894 u35 35) u99 99),Z1426,Z1426⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4883 u12 12)⟩,⟨⟨(R u106 Z485 106),(R Z5630 u109 109),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u116 Z1856 116),(R (R (R Z7827 u35 35) u99 99) u108 108),(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z3784,(R Z4994 u109 109)⟩,⟨⟨(R u84 Z894 84),(R Z5736 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u46 (R Z2370 u42 42) 46),(R u3 Z4265 3),(R Z5247 u102 102)⟩,⟨⟨(R u71 Z1174 71),(R Z5857 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u116 Z2713 116),(R (R Z4747 u12 12) u117 117),Z5384⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5540 u93 93) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7059,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u126 Z3304 126),Z4925⟩,⟨⟨(R Z593 u80 80),(R (R Z5662 u102 102) u127 127),(R Z593 u80 80),(R Z593 u80 80)⟩,(R u71 Z2019 71),Z3854,Z5023⟩,⟨⟨(R u84 Z948 84),(R Z5790 u109 109),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u46 Z2458 46),(R Z4400 u93 93),(R Z5286 u109 109)⟩,⟨⟨(R u84 Z1226 84),(R (R Z5980 u4 4) u19 19),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2878,(R (R Z4802 u12 12) u102 102),(R Z5424 u93 93)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5579 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1600 u93 93),Z7367,(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z3546,(R Z4952 u93 93)⟩,⟨⟨Z657,Z5691,Z657,Z657⟩,Z2083,(R Z3976 u12 12),(R Z5046 u127 127)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z5818 u109 109),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u121 Z2541 121),(R Z4528 u102 102),(R Z5316 u102 102)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),Z6400,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u57 Z2947 57),(R Z4836 u12 12),(R Z5457 u102 102)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z5602 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1656 u80 80),(R (R Z7648 u28 28) u108 108),(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z3615,(R Z4972 u93 93)⟩,⟨⟨Z774,(R Z5720 u102 102),Z774,Z774⟩,(R (R Z2239 u99 99) u108 108),(R Z4092 u109 109),Z5215⟩,⟨⟨Z1105,(R Z5835 u109 109),Z1105,Z1105⟩,(R (R (R Z2637 u19 19) u35 35) u52 52),(R (R Z4648 u109 109) u127 127),Z5354⟩,⟨⟨Z1372,Z6708,Z1372,Z1372⟩,(R u57 Z3021 57),(R (R Z4857 u12 12) u102 102),Z5496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z5526 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1430,(R Z6934 u80 80),Z1430,Z1430⟩,(R u126 Z3199 126),(R (R Z4888 u12 12) u127 127)⟩,⟨⟨Z523,(R Z5642 u127 127),Z523,Z523⟩,Z1879,Z3803,Z5000⟩,⟨⟨(R u84 Z901 84),(R Z5741 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,Z2407,Z4292,(R Z5254 u117 117)⟩,⟨⟨Z1197,(R Z5864 u117 117),Z1197,Z1197⟩,(R u126 Z2809 126),(R Z4775 u12 12),(R (R Z5393 u109 109) u117 117)⟩⟩,⟨⟨⟨Z287,(R (R Z5560 u93 93) u109 109),Z287,Z287⟩,⟨(R u126 Z1541 126),(R (R (R Z7075 u35 35) u80 80) u99 99),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z3326,(R Z4933 u117 117)⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5676 u117 117),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,Z2042,Z3861,(R Z5029 u109 109)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5795 u109 109) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u46 Z2467 46),(R (R Z4420 u93 93) u127 127),Z5292⟩,⟨⟨(R u57 Z1239 57),(R Z5996 u4 4),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4809 u12 12) u117 117),Z5431⟩⟩,⟨⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5586 u93 93) u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z7456 u80 80),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z3564,Z4957⟩,⟨⟨Z683,(R Z5697 u127 127),Z683,Z683⟩,(R u121 (R u106 Z2119 106) 121),(R Z4016 u12 12),(R (R Z5053 u117 117) u127 127)⟩,⟨⟨Z1023,(R (R Z5822 u109 109) u127 127),Z1023,Z1023⟩,(R Z2556 u117 117),(R Z4544 u102 102),(R Z5328 u93 93)⟩,⟨⟨Z1326,Z6472,Z1326,Z1326⟩,(R u121 Z2956 121),(R (R Z4841 u12 12) u109 109),Z5475⟩⟩,⟨⟨⟨(R (R (R (R Z462 u2 2) u9 9) u12 12) u42 42),(R Z5606 u102 102),(R (R (R (R Z462 u2 2) u9 9) u12 12) u42 42),(R (R (R (R Z462 u2 2) u9 9) u12 12) u42 42)⟩,⟨(R u65 Z1694 65),(R (R Z7693 u28 28) u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3620,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R Z5724 u102 102) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2250,Z4104,(R Z5222 u93 93)⟩,⟨⟨Z1125,(R Z5839 u117 117),Z1125,Z1125⟩,(R u116 Z2694 116),Z4688,Z5358⟩,⟨⟨Z1381,(R (R Z6793 u4 4) u19 19),Z1381,Z1381⟩,(R u57 Z3031 57),(R Z4870 u12 12),(R (R Z5505 u117 117) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18033 ok18033)
