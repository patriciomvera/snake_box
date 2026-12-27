import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s34123 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506553) (lf 57349) (lf 57349)) (node (lf 2617548835) (lf 8855473077860397006892) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 136353804124246) (lf 5973286981) (lf 5973286981)) (node (lf 1941739) (lf 7010555456314998652936) (lf 1941739) (lf 1941739))) (node (node (lf 110511187435657) (lf 1116992771199516683) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633859947400709554314) (lf 900819986669961270) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839151123) (lf 1130525561388253192) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 84672461881366) (lf 2023543) (lf 2023543))) (node (node (lf 792721505079361672) (lf 1026943867054456839) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16174686381) (lf 1080987063388209210) (lf 16174686381) (lf 16174686381)) (node (lf 136904298930329) (lf 1130522264061280282) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162383) (lf 118758262374436) (lf 3162383) (lf 3162383))) (node (node (lf 88520954929289) (lf 8412679151501408124952) (lf 88520954929289) (lf 88520954929289)) (node (lf 105565935550638) (lf 8634085142770878251080) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504023779) (lf 16443490398) (lf 15504023779) (lf 15504023779)) (node (lf 3375425) (lf 999903577189695550) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597573) (lf 1008889888475185176) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 8486367063997741006900) (lf 11611185315) (lf 11611185315)) (node (lf 58829979607107) (lf 131956025983066) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192090855) (lf 74772159971336) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9887652990688889487364) (lf 475147) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 8043744286519220420662) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151126) (lf 1130525561656688652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 206716307161176) (lf 111060741341206) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7748434236364146507923) (lf 1080990363466727526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 8043681241621995257920) (lf 12282388643) (lf 12282388643)) (node (lf 120410684874907) (lf 16443015204) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 8781559997477323096102) (lf 3162395) (lf 3162395))) (node (node (lf 10404368998033136959498) (lf 125354526933016) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1153027620231151776) (lf 136352864600136) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1099008066820260036) (lf 138002265882694) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3195211) (lf 8191327257303536304202) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 1008900883859898412) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 8855401024664405458996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906463885) (lf 136354475212896) (lf 15906463885) (lf 15906463885)) (node (lf 7583965233) (lf 720652911562194956) (lf 7583965233) (lf 7583965233))) (node (node (lf 385035) (lf 1117002667811340360) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 8855473083357955145782) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348821) (lf 1130534358286712852) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058959936815292) (lf 111061009776666) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1237015) (lf 774702702684110872) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 119859653066816) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025195735) (lf 1130525563401519142) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260711) (lf 104465416306736) (lf 3260711) (lf 3260711))) (node (node (lf 103364428988556) (lf 1116987273641410604) (lf 103364428988556) (lf 103364428988556)) (node (lf 11953868501719538221060) (lf 1080987063388209236) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135255434215590) (lf 1103503968992739416) (lf 135255434215590) (lf 135255434215590)) (lf 3277145))) (node (node (node (lf 7231862348606289805445) (lf 1116991672695062580) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96768164659336) (lf 9150620987438333214772) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731143) (lf 136355146301546) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 87970862596116) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 1106004) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605713) (lf 123151745450042) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769417) (lf 1103500666028621846) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 122056528871456) (lf 3318163) (lf 3318163))) (node (node (lf 1253401) (lf 864774696976515096) (lf 1253401) (lf 1253401)) (node (lf 1414162721943142426) (lf 1008916274136907848) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287299617) (lf 138000521019440) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375413) (lf 130855037943876) (lf 3375413) (lf 3375413))) (node (node (lf 10625756950164884619280) (lf 1080958476085788716) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 98531217821735768226848774) (lf 16107044948) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 8191047997842755108872) (lf 61030076604459) (lf 61030076604459)) (lf 3441003)))) (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 9150666019036560490540) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 8855446081551400173658) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177901) (lf 111059801817096) (lf 16175177901) (lf 16175177901))) (node (node (lf 1138699) (lf 105557411708939) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 8486403093894271664182) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 1130488178260787212) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 6125039690877872898070) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422724115) (lf 1117015862219309152) (lf 3422724115) (lf 3422724115)) (node (lf 12953460881) (lf 1117018059967332410) (lf 12953460881) (lf 12953460881)) (node (lf 1117015867454570648) (lf 1130494776672829472) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3293455) (lf 8781415882289246978086) (lf 3293455) (lf 3293455))) (node (node (lf 119307817394325) (lf 8412697165899917639704) (lf 119307817394325) (lf 119307817394325)) (node (lf 175926223028272) (lf 8486529204579442917448) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772475619) (lf 1130511271360757822) (lf 15772475619) (lf 15772475619)) (node (lf 3547567) (lf 972881979022901310) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 1080947482513244184) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 8265042163909842763828) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291233317385788735498) (lf 8855464099248444571744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058031) (lf 972852292208951304) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11611021453) (lf 105558753935371) (lf 11611021453) (lf 11611021453)) (node (lf 8707709976289488486564) (lf 117659958689846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 135804653084887) (lf 1130493676355878932) (lf 135804653084887) (lf 135804653084887)) (node (lf 140754200461528) (lf 130851950936086) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 46730922074117) (lf 15435874315) (lf 46730922074117) (lf 46730922074117)) (node (lf 169328347856932) (lf 8855337980866691924032) (lf 169328347856932) (lf 169328347856932)) (node (lf 1126020317460381850) (lf 1130514568150859812) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293467) (lf 7010555475006696325162) (lf 3293467) (lf 3293467))) (node (node (lf 119857170497674) (lf 8855491081263790243864) (lf 119857170497674) (lf 119857170497674)) (node (lf 1597507) (lf 1080981565829988436) (lf 1597507) (lf 1597507)) (node (lf 1099008066820014244) (lf 138003205521478) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3178833))) (node (node (node (lf 4630683653) (lf 11543863340) (lf 4630683653) (lf 4630683653)) (node (lf 15503515811) (lf 9150566944242804670516) (lf 15503515811) (lf 15503515811)) (node (lf 15839346828) (lf 126459138850916) (lf 15839346828) (lf 15839346828)) (node (lf 1153054011731837104) (lf 93467883945996) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 81605370723245044590002182) (lf 117656804573268) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 131953610063926) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348809) (lf 1130494776001740822) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248952545) (lf 855768596293861402) (lf 17248952545) (lf 17248952545))) (node (node (lf 84023517438318590189256710) (lf 8855211858086892765208) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 123158187999296) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926708973774) (lf 1130507971483648042) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195179) (lf 130853695766576) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 105564659515436) (lf 4228128799) (lf 4228128799)) (node (lf 15369543875) (lf 1053967664244621396) (lf 15369543875) (lf 15369543875)) (node (lf 8121016421) (lf 81372987424776) (lf 8121016421) (lf 8121016421)) (lf 3277151))) (node (node (node (lf 581639) (lf 12080734260) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 131953475846196) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 1130488177992351752) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 93468420816916) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 1117010364392734806) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795126800) (lf 136347495596090) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103972048137830297584173128) (lf 1130491477735243802) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3178761) (lf 855771895499833376) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768329) (lf 8265042148516679974936) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685058221) (lf 1080973869248577608) (lf 12685058221) (lf 12685058221)) (node (lf 141302345441441) (lf 1130525564072607792) (lf 141302345441441) (lf 141302345441441)) (node (lf 3506485) (lf 15972810822) (lf 3506485) (lf 3506485))) (node (node (lf 10625756967207516176400) (lf 117659287601196) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 48933166964805) (lf 119861129461846) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407546245291) (lf 91268592222216) (lf 131407546245291) (lf 131407546245291)) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 819738704125280280) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 8486322028001467220020) (lf 12013887651) (lf 12013887651)) (node (lf 14497161412) (lf 8634112174264247173210) (lf 14497161412) (lf 14497161412)) (node (lf 1957999) (lf 130851011411976) (lf 1957999) (lf 1957999))) (node (node (lf 614411) (lf 119856096297018) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 963870381587464246) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973385237) (lf 1130496974353940492) (lf 5973385237) (lf 5973385237)) (node (lf 16712130775) (lf 720658409120333846) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 1080989263955099748) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827497320592) (lf 15435874362) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1794139) (lf 16845635616) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 11140644902) (lf 3162391) (lf 3162391))) (node (node (lf 7969714099905612644488) (lf 8412724187497681911832) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691421857) (lf 8634112164368642523208) (lf 106115691421857) (lf 106115691421857)) (node (lf 15772442787) (lf 1130525565012131902) (lf 15772442787) (lf 15772442787)) (node (lf 3342661) (lf 972885277557702724) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 10201686040) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 109963242962996) (lf 12148056197) (lf 12148056197)) (node (lf 14698504387) (lf 8855473106447699329120) (lf 14698504387) (lf 14698504387)) (node (lf 1080995317913796782) (lf 7010438364923710062604) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1155205) (lf 1026926274868150283) (lf 1155205) (lf 1155205)) (node (lf 8707709976289488437388) (lf 119858981978166) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 135804653068439) (lf 16442884116) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056429) (lf 6125039693076896153626) (lf 2056429) (lf 2056429))) (node (node (lf 10268876947) (lf 1117021359777448042) (lf 10268876947) (lf 10268876947)) (node (lf 99517816152213) (lf 1008911876090396736) (lf 99517816152213) (lf 99517816152213)) (node (lf 794709) (lf 1130500274633703462) (lf 794709) (lf 794709)) (node (lf 3244321) (lf 118758665027626) (lf 3244321) (lf 3244321))) (node (node (lf 10403094669) (lf 136349643374616) (lf 10403094669) (lf 10403094669)) (node (lf 13624713411) (lf 1035947767908483156) (lf 13624713411) (lf 13624713411)) (node (lf 6912794663) (lf 138004682096710) (lf 6912794663) (lf 6912794663)) (lf 3293521))) (node (node (node (lf 11074084997) (lf 864790088797028363) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298467) (lf 8855446060660679245876) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 131956697071716) (lf 5436465227) (lf 5436465227)) (node (lf 140753663525040) (lf 9395814412) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1695889) (lf 123154631229524) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 1116998268757737530) (lf 11745452199) (lf 11745452199)) (node (lf 48934106505241) (lf 16442900502) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162371) (lf 91270202834976) (lf 3162371) (lf 3162371))) (node (node (lf 118207768879251) (lf 819738700702728216) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974220161190) (lf 8855473088855513284672) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610177982670) (lf 138000118448170) (lf 122610177982670) (lf 122610177982670)) (node (lf 3440941) (lf 111063425695806) (lf 3440941) (lf 3440941))) (node (node (lf 6375596059) (lf 8855337969871575646252) (lf 6375596059) (lf 6375596059)) (node (lf 15369543813) (lf 1053968763756265556) (lf 15369543813) (lf 15369543813)) (node (lf 8121016393) (lf 82472499068936) (lf 8121016393) (lf 8121016393)) (lf 3424613))) (node (node (node (lf 1122313) (lf 100064618512438) (lf 1122313) (lf 1122313)) (node (lf 32438747488291) (lf 1008906378532044854) (lf 32438747488291) (lf 32438747488291)) (node (lf 12396716473473078771784) (lf 1130496974085505032) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2056371) (lf 9932685332) (lf 2056371) (lf 2056371))) (node (node (lf 5436088337) (lf 1026940571136852058) (lf 5436088337) (lf 5436088337)) (node (lf 11879702701) (lf 14362001466) (lf 11879702701) (lf 11879702701)) (node (lf 123709622509769) (lf 1130500273828397082) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293449) (lf 1071944679627030560) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233365) (lf 963853888913047576) (lf 48930482233365) (lf 48930482233365)) (node (lf 35738356244535) (lf 8855401035659521736776) (lf 35738356244535) (lf 35738356244535)) (node (lf 140752589668512) (lf 16443277380) (lf 140752589668512) (lf 140752589668512)) (node (lf 3424567) (lf 14496235600) (lf 3424567) (lf 3424567))) (node (node (lf 12953329809) (lf 8412724198492798189612) (lf 12953329809) (lf 12953329809)) (node (lf 5436416071) (lf 123159664394326) (lf 5436416071) (lf 5436416071)) (node (lf 129207851638955) (lf 7453232278088559411208) (lf 129207851638955) (lf 129207851638955)) (lf 3359091)))) (node (node (node (node (lf 1106053) (lf 900803497418096664) (lf 1106053) (lf 1106053)) (node (lf 29140078338053) (lf 1035926877187293236) (lf 29140078338053) (lf 29140078338053)) (node (lf 14497161352) (lf 8855491117547673960538) (lf 14497161352) (lf 14497161352)) (node (lf 61030076833839) (lf 882780299124572168) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1663115) (lf 131950724382778) (lf 1663115) (lf 1663115)) (node (lf 1351106279510409228) (lf 1035927976699134006) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1761367) (lf 1130507969470382092) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 91269531746326) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 1117018061242564708) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 16107044922) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 1130525562998865952) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 122056931524646) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 123155503644696) (lf 1269787) (lf 1269787)) (node (lf 106115557105825) (lf 8855491107652069310536) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778560549) (lf 138001863196740) (lf 6778560549) (lf 6778560549)) (node (lf 3260743) (lf 122052099571782) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 94561892663307) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 1035926877187506228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129207314800843) (lf 9150639026026098540640) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 6272613637970259607564) (lf 1974385) (lf 1974385))) (node (node (lf 139271) (lf 12886040640) (lf 139271) (lf 139271)) (node (lf 4228259887) (lf 123157516910646) (lf 4228259887) (lf 4228259887)) (node (lf 1108004270019068054) (lf 137998641971220) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2105533) (lf 91269800181786) (lf 2105533) (lf 2105533))) (node (node (lf 12147957909) (lf 16107266160) (lf 12147957909) (lf 12147957909)) (node (lf 9002857884217955877012) (lf 1116998268757901376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 105784551419033653416149022) (lf 1130511269750145062) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227941) (lf 7453340383171314171946) (lf 3227941) (lf 3227941))) (node (node (lf 12684894349) (lf 98967589650476) (lf 12684894349) (lf 12684894349)) (node (lf 15235375299) (lf 14630469716) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941351) (lf 134704670638160) (lf 135805726941351) (lf 135805726941351)) (lf 3359063))) (node (node (node (lf 13221601413) (lf 963869285364187188) (lf 13221601413) (lf 13221601413)) (node (lf 11879637129) (lf 8855464075059188760628) (lf 11879637129) (lf 11879637129)) (node (lf 5302214727) (lf 9150666050922397696102) (lf 5302214727) (lf 5302214727)) (node (lf 1666396739890462770) (lf 8191327223218675843084) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695879) (lf 131950724382804) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 1035937872303685690) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332377) (lf 134700241305622) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227907) (lf 10737991712) (lf 3227907) (lf 3227907))) (node (node (lf 963853893275631750) (lf 9150404799263056248856) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076653868811560468630) (lf 9150666030031676768320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332689952801) (lf 16443113520) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 130854635290686) (lf 3211569) (lf 3211569))) (node (node (lf 1318945) (lf 981879282807242796) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 1080992560946430036) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121098313) (lf 8191029983444245594120) (lf 8121098313) (lf 8121098313)) (lf 3309929))) (node (node (node (lf 9740205143287027277830) (lf 1008906381418037302) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884532267569981440010) (lf 1080963973643714614) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461298454544) (lf 137997836664840) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9224480056518695862450) (lf 122055723565076) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456909) (lf 1117012562409111563) (lf 11879456909) (lf 11879456909)) (node (lf 16174686383) (lf 1117012562409111610) (lf 16174686383) (lf 16174686383)) (node (lf 119311441666201) (lf 1130511268944838682) (lf 119311441666201) (lf 119311441666201)) (node (lf 3244301) (lf 96768029491236) (lf 3244301) (lf 3244301))) (node (node (lf 10330573011789929414664) (lf 1080947480969510936) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691372719) (lf 8855419050058031251528) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181475939) (lf 16845979722) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 130856380121176) (lf 3473723) (lf 3473723))) (node (node (lf 123708011454617) (lf 123156845821996) (lf 123708011454617) (lf 123708011454617)) (node (lf 4899528713) (lf 8855473100950141190230) (lf 4899528713) (lf 4899528713)) (node (lf 9224435015574619766954) (lf 7010528434717234380808) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3375481))))) (node (node (node (node (node (lf 90117) (lf 3539321) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 9150620983040286703660) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 8412724223781565628506) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726061) (lf 104462731952136) (lf 15906726061) (lf 15906726061))) (node (node (lf 13490069641) (lf 1116992772475125814) (lf 13490069641) (lf 13490069641)) (node (lf 1053937981860438154) (lf 7896107283534492270646) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14698602707) (lf 1130534357481406472) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 7010456384819777716246) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 1026943867054456843) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 1117015860944044090) (lf 106114751766673) (lf 106114751766673)) (node (lf 136903761928345) (lf 1130525562596212762) (lf 136903761928345) (lf 136903761928345)) (node (lf 3211535) (lf 130852890460196) (lf 3211535) (lf 3211535))) (node (node (lf 119307817394327) (lf 8486466127796380549144) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819284142) (lf 8855446071655795523656) (lf 12819284142) (lf 12819284142)) (node (lf 15772459235) (lf 16846143582) (lf 15772459235) (lf 15772459235)) (node (lf 3408193) (lf 1071961172301365310) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1138823) (lf 1026904286984699928) (lf 1138823) (lf 1138823)) (node (lf 12148056227) (lf 9150449850652492824628) (lf 12148056227) (lf 12148056227)) (node (lf 12175256455500754599946) (lf 136354072559706) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507192090831) (lf 972852292208869384) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1206988890464952330) (lf 1138746) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 130304007577765) (lf 8486466144289054965814) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511405016791359471638) (lf 1130534357749841932) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153058410315284696) (lf 10066984982) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1220629) (lf 1117019160485757030) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 8265042170506912530496) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967331868874) (lf 16845668388) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195163) (lf 972868784883367974) (lf 3195163) (lf 3195163))) (node (node (lf 10404369013426501148682) (lf 8855473066865280729112) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 9445602264933595480224) (lf 1008923970718318676) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099008066820260004) (lf 16442327110) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244363) (lf 8781650096957661364312) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 1080958477897957420) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 9150548929844295155764) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15906414733) (lf 8634112179761805312100) (lf 15906414733) (lf 15906414733)) (node (lf 132507192107185) (lf 8781370831999322030092) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 253959) (lf 1117002668079775816) (lf 253959) (lf 253959)) (node (lf 4228243495) (lf 126456051843126) (lf 4228243495) (lf 4228243495)) (node (lf 48934106603593) (lf 1130488178931875862) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249018097) (lf 10335420442) (lf 17249018097) (lf 17249018097))) (node (node (lf 30238650343447) (lf 774702704428941336) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544503578646) (lf 8412724209487914467392) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195727) (lf 1130534359494672422) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 11811733552) (lf 3309863) (lf 3309863))) (node (node (lf 103364831641740) (lf 11543199788) (lf 103364831641740) (lf 103364831641740)) (node (lf 11953940559313576148996) (lf 1117015860944044116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135255904018598) (lf 1130525566756962392) (lf 135255904018598) (lf 135255904018598)) (lf 3162463))) (node (node (node (lf 73735) (lf 1116991671687872523) (lf 73735) (lf 73735)) (node (lf 11141415048) (lf 126455917625396) (lf 11141415048) (lf 11141415048)) (node (lf 7449862223) (lf 136355548954736) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 7969714097152671875092) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 1008923970718318603) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446957) (lf 125351037141050) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287234073) (lf 1130522263792844822) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 130852622024736) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768341) (lf 105563317338136) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559221) (lf 1026930672914825288) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490649) (lf 1130514568956166192) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391797) (lf 13556596806) (lf 3391797) (lf 3391797))) (node (node (lf 10625756967207516225560) (lf 1116987273641623596) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 98531217821735768159698950) (lf 16643981396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098538) (lf 87970057289736) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3457387)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 131952938975276) (lf 12013838499) (lf 12013838499)) (node (lf 5436416009) (lf 9150593986731289870426) (lf 5436416009) (lf 5436416009)) (node (lf 1941733) (lf 9127460872) (lf 1941733) (lf 1941733))) (node (node (lf 106507) (lf 5637619723) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 8855337975369133785142) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 1130491476795719692) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 87970996813846) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 15033491552) (lf 5570207763) (lf 5570207763)) (node (lf 16174817457) (lf 15301640250) (lf 16174817457) (lf 16174817457)) (node (lf 1117012018962432152) (lf 1130496975696117792) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3326223) (lf 96768163708966) (lf 3326223) (lf 3326223))) (node (node (lf 119307280490633) (lf 8855419023669752184856) (lf 119307280490633) (lf 119307280490633)) (node (lf 175926223028256) (lf 8855464086054305038408) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 138001460543550) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 8781623061066245931070) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204363) (lf 1080947480969019403) (lf 1204363) (lf 1204363)) (node (lf 12148121765) (lf 8486403092794760036404) (lf 12148121765) (lf 12148121765)) (node (lf 13893198019) (lf 9150612004428334268512) (lf 13893198019) (lf 13893198019)) (node (lf 131407411994831) (lf 8191327221019652587528) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187981) (lf 105562445086784) (lf 1187981) (lf 1187981)) (node (lf 8707655931444491223180) (lf 8265123229802647207990) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610110881943) (lf 1130494775867523092) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056427) (lf 8191210135125922136086) (lf 2056427) (lf 2056427))) (node (node (lf 46732801155093) (lf 15436177510) (lf 46732801155093) (lf 46732801155093)) (node (lf 169328347856916) (lf 9150485886046581620800) (lf 169328347856916) (lf 169328347856916)) (node (lf 9224371956382669815962) (lf 1130525563267301412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326235) (lf 104465013653546) (lf 3326235) (lf 3326235))) (node (node (lf 10805797013) (lf 9150638986443679940632) (lf 10805797013) (lf 10805797013)) (node (lf 4765294659) (lf 1117010363385823316) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 134705073340486) (lf 1892455) (lf 1892455)) (lf 3211601))) (node (node (node (lf 4630814725) (lf 819754097288069172) (lf 4630814725) (lf 4630814725)) (node (lf 12282355879) (lf 119858847760436) (lf 12282355879) (lf 12282355879)) (node (lf 129755929673868) (lf 9150639028225121796196) (lf 129755929673868) (lf 129755929673868)) (node (lf 132507124990128) (lf 7010528436916257636364) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1187979) (lf 117653516222475) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 136351656640566) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769431) (lf 1130496975025029142) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248952513) (lf 8191210137324945391642) (lf 17248952513) (lf 17248952513))) (node (node (lf 84023517546404981246148614) (lf 9150359763266782461976) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322663) (lf 8486529200181396406336) (lf 135802505322663) (lf 135802505322663)) (node (lf 123160269373654) (lf 1130511270018580522) (lf 123160269373654) (lf 123160269373654)) (node (lf 3244331) (lf 8191327243009885143088) (lf 3244331) (lf 3244331))) (node (node (lf 6375612447) (lf 900814489111822380) (lf 6375612447) (lf 6375612447)) (node (lf 15369576645) (lf 1080989262411497556) (lf 15369576645) (lf 15369576645)) (node (lf 6913040457) (lf 7969660047360073564168) (lf 6913040457) (lf 6913040457)) (lf 3318163))) (node (node (node (lf 1122439) (lf 100059450884107) (lf 1122439) (lf 1122439)) (node (lf 58827026571307) (lf 136351522422836) (lf 58827026571307) (lf 58827026571307)) (node (lf 130856783569098) (lf 1130491476527284232) (lf 130856783569098) (lf 130856783569098)) (node (lf 2023603) (lf 96766955749396) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 1117010364661170262) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491191824) (lf 688186) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103971162662587912732344344) (lf 1130493676758532122) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211529) (lf 8781505950983259668512) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233367) (lf 8855337958876459368472) (lf 48930482233367) (lf 48930482233367)) (node (lf 1548469) (lf 1117002666804412488) (lf 1548469) (lf 1548469)) (node (lf 140752589668568) (lf 1130534360165761072) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522869) (lf 13556645962) (lf 3522869) (lf 3522869))) (node (node (lf 10805780625) (lf 8265123224305089069100) (lf 10805780625) (lf 10805780625)) (node (lf 4899528773) (lf 8412724221582542372950) (lf 4899528773) (lf 4899528773)) (node (lf 130307900137643) (lf 7010510420318724866056) (lf 130307900137643) (lf 130307900137643)) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 83566776221707) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 8855256909476329340980) (lf 15235113123) (lf 15235113123)) (node (lf 118760746287240) (lf 8855473103149164445786) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129856929895) (lf 7453340364479616499720) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1155211) (lf 123154631229498) (lf 1155211) (lf 1155211)) (node (lf 1351106279510458404) (lf 981884780365381686) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933972254741) (lf 1130500272888872972) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 7969714098252183502870) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 1080989262411497483) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1080992560946430010) (lf 1466419) (lf 1466419)) (node (lf 6376087627) (lf 1130507970812559392) (lf 6376087627) (lf 6376087627)) (node (lf 3211543) (lf 111061815083046) (lf 3211543) (lf 3211543))) (node (node (lf 972865490711134356) (lf 8486511163792654336024) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106115691323553) (lf 8855473093253559795784) (lf 106115691323553) (lf 106115691323553)) (node (lf 8634112179769926238370) (lf 1103512763341062206) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162439) (lf 972885277557784644) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 810742494416699403) (lf 1597587) (lf 1597587)) (node (lf 15369412773) (lf 981883680853753908) (lf 15369412773) (lf 15369412773)) (node (lf 15772246211) (lf 9150621011627589025888) (lf 15772246211) (lf 15772246211)) (node (lf 1080995317913600174) (lf 675616914617319436) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 11610988677) (lf 1035933476740448320) (lf 11610988677) (lf 11610988677)) (node (lf 1433647) (lf 8486511180285328752694) (lf 1433647) (lf 1433647)) (node (lf 1108007568621101266) (lf 16845537300) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2056381) (lf 87971265249306) (lf 2056381) (lf 2056381))) (node (node (lf 99516071190675) (lf 15704612970) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098981675319574692) (lf 1026926274868314176) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1826911) (lf 16443031590) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 130853293113386) (lf 3277089) (lf 3277089))) (node (node (lf 12684845197) (lf 7379508371979579588652) (lf 12684845197) (lf 12684845197)) (node (lf 14161584323) (lf 1053962166686400596) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365639) (lf 138002265931850) (lf 61029808365639) (lf 61029808365639)) (lf 3342673))) (node (node (node (lf 13221568645) (lf 900818886352863243) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 9150593965840568942644) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 136354743648356) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 9395896332) (lf 974899) (lf 974899))) (node (node (lf 1433739) (lf 125351037141003) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 109956800512058) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882073) (lf 16845553686) (lf 66526426882073) (lf 66526426882073)) (node (lf 3187075) (lf 747685504442744864) (lf 3187075) (lf 3187075))) (node (node (lf 118209782161559) (lf 7896026202248525037592) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107989974220161174) (lf 9150620994035402981440) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843297) (lf 1130522265135022122) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 12751339582) (lf 3457325) (lf 3457325))) (node (node (lf 4228112407) (lf 9150485875051465343020) (lf 4228112407) (lf 4228112407)) (node (lf 1026930679425286276) (lf 1080990361923141716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121098341) (lf 7231799291609604079624) (lf 8121098341) (lf 8121098341)) (lf 3457381))) (node (node (node (lf 9739988966106397196292) (lf 100061195714571) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 1026920777309962294) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396644407632502259728) (lf 16442785800) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 111060607123476) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 1035947767908483083) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783085) (lf 1008926169741606970) (lf 106114751783085) (lf 106114751783085)) (node (lf 136904298930391) (lf 16442933274) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326217) (lf 91270471270436) (lf 3326217) (lf 3326217))) (node (node (lf 48929945329673) (lf 1008889885857841176) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356211743) (lf 9150548940839411433544) (lf 35738356211743) (lf 35738356211743)) (node (lf 140752589619360) (lf 2007110) (lf 140752589619360) (lf 140752589619360)) (node (lf 3359035) (lf 14898937936) (lf 3359035) (lf 3359035))) (node (node (lf 15100813457) (lf 8486511174787770613804) (lf 15100813457) (lf 15100813457)) (node (lf 44535120453641) (lf 8486529212276024311894) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234498250) (lf 8191102041038283653128) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3391859)))) (node (node (node (node (lf 1138821) (lf 83571944095768) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 12080070708) (lf 55528894341157) (lf 55528894341157)) (node (lf 118760746287240) (lf 9150639022727563657306) (lf 118760746287240) (lf 118760746287240)) (node (lf 110620845065368920025317422) (lf 7969876220142187741192) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1155085) (lf 136347495383051) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 1080963973643927606) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775721031) (lf 137998105100300) (lf 52232775721031) (lf 52232775721031)) (node (lf 1117028512710705334) (lf 8191120063133374562326) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14161207443) (lf 15301640203) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 16643981370) (lf 12282405043) (lf 12282405043)) (node (lf 122610245066955) (lf 1130534359092019232) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 130853024677926) (lf 3326231) (lf 3326231))) (node (node (lf 50031738740763) (lf 8486529178191163850776) (lf 50031738740763) (lf 50031738740763)) (node (lf 141300197630113) (lf 128656283091016) (lf 141300197630113) (lf 141300197630113)) (node (lf 1603336999258325028) (lf 138001863278660) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293511) (lf 130849266335814) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 94567328596012) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 1080962874132299828) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 128657893703776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211025) (lf 87970325725196) (lf 7584211025) (lf 7584211025))) (node (node (lf 253969) (lf 109960223162440) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 8486529194683838267446) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568621101206) (lf 1130514567077117972) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2007277) (lf 7010510430214329516058) (lf 2007277) (lf 2007277))) (node (node (lf 99516071190661) (lf 16644104312) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675319459988) (lf 12885590080) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12913153249393756454942) (lf 137999849930790) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162407) (lf 7969849217236121141290) (lf 3162407) (lf 3162407))) (node (node (lf 87971266199692) (lf 7379517379178834346028) (lf 87971266199692) (lf 87971266199692)) (node (lf 1017928978064244931) (lf 1026943867054456916) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 135255904018658) (lf 138003205521488) (lf 135255904018658) (lf 135255904018658)) (lf 3408215))) (node (node (node (lf 11074183301) (lf 1008905279020367883) (lf 11074183301) (lf 11074183301)) (node (lf 11879620745) (lf 9150611980239078457396) (lf 11879620745) (lf 11879620745)) (node (lf 6375989323) (lf 131956831289446) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 82473304375316) (lf 2023669) (lf 2023669))) (node (node (lf 1695919) (lf 136348502523988) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 1080973869248479290) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865737) (lf 137998776188950) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 111061412429856) (lf 3252619) (lf 3252619))) (node (node (lf 7896026202252887867526) (lf 100065759117336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638576050203) (lf 131954281152576) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288977) (lf 16845766704) (lf 6510288977) (lf 6510288977)) (node (lf 3244337) (lf 13153910852) (lf 3244337) (lf 3244337))) (node (node (lf 53328528793625) (lf 1008900880974118956) (lf 53328528793625) (lf 53328528793625)) (node (lf 56630687883331) (lf 1117021358502264916) (lf 56630687883331) (lf 56630687883331)) (node (lf 1621357445350457416) (lf 6125012661583527231496) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3342697))) (node (node (node (lf 10268778629) (lf 1026920777309929483) (lf 10268778629) (lf 10268778629)) (node (lf 129204361732267) (lf 12214288438) (lf 129204361732267) (lf 129204361732267)) (node (lf 1728595) (lf 1130514566271811592) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 130851816718356) (lf 2040053) (lf 2040053))) (node (node (lf 10805715081) (lf 1117012563684425818) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607919) (lf 14630469690) (lf 132504104607919) (lf 132504104607919)) (node (lf 136903762043033) (lf 137999044624410) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260685) (lf 104464611000356) (lf 3260685) (lf 3260685))) (node (node (lf 88520954929301) (lf 1116976278525345816) (lf 88520954929301) (lf 88520954929301)) (node (lf 105565935550638) (lf 119860189937736) (lf 105565935550638) (lf 105565935550638)) (node (lf 7181492323) (lf 2007120) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 130856782774366) (lf 3522875) (lf 3522875))) (node (node (lf 123708011454609) (lf 8486529189186280128556) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933703852101) (lf 126458199326806) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444022773874507946) (lf 765686708141637640) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 126455380754476) (lf 2886000675) (lf 2886000675)) (node (lf 4899512329) (lf 8486511200076538052698) (lf 4899512329) (lf 4899512329)) (node (lf 16175177957) (lf 107761266884616) (lf 16175177957) (lf 16175177957))) (node (node (lf 13490135177) (lf 12214919222) (lf 13490135177) (lf 13490135177)) (node (lf 1053936882281627786) (lf 8043681236124437119030) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14430134467) (lf 1130484879725854732) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 7453178242589612261398) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 1026943869671735392) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 15033172026) (lf 132504104607917) (lf 132504104607917)) (node (lf 1117015867454570696) (lf 1130534358689366042) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3244303) (lf 93469628776486) (lf 3244303) (lf 3244303))) (node (node (lf 119307280507017) (lf 8855401009271242670104) (lf 119307280507017) (lf 119307280507017)) (node (lf 1581121) (lf 9150593976835685220424) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 16443621486) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 7969903271426765963326) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204359) (lf 1026904284635267083) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 900818887158333492) (lf 15369281699) (lf 15369281699)) (node (lf 12175328513094792527882) (lf 8486529217773582450784) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507192090799) (lf 1071931485487415304) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1206988890263601156) (lf 900825483422728199) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304007577741) (lf 8855401025763917086774) (lf 130304007577741) (lf 130304007577741)) (node (lf 122610110882003) (lf 1130485979774369812) (lf 122610110882003) (lf 122610110882003)) (node (lf 140754200477940) (lf 118757322850326) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 46732801122323) (lf 1117019160754192486) (lf 46732801122323) (lf 46732801122323)) (node (lf 819754100241744018) (lf 8412616123096857378880) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1126021967331868826) (lf 1130507971080994852) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244315) (lf 8191327237512327004198) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897410068490) (lf 9150620972045170425880) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1153027620231053472) (lf 1026938369496236116) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1099004218327990436) (lf 16844980294) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3293515))) (node (node (node (lf 4630618117) (lf 1116987273641295883) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 8265123228703135580212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15839346884) (lf 8855473108646722584676) (lf 15839346884) (lf 15839346884)) (node (lf 141303419363505) (lf 90169349013516) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 385055) (lf 13422878792) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 128655075131446) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882133) (lf 1130491477466808342) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018081) (lf 118757591285786) (lf 17249018081) (lf 17249018081))) (node (node (lf 47832447000599) (lf 7895981166252251250712) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841255) (lf 8855446067257749012544) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025162959) (lf 1130500274902138922) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326247) (lf 11811815472) (lf 3326247) (lf 3326247))) (node (node (lf 2214846491) (lf 864785692092792876) (lf 2214846491) (lf 2214846491)) (node (lf 13490495683) (lf 15033172052) (lf 13490495683) (lf 13490495683)) (node (lf 1108016365720846502) (lf 1103512765085892696) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211615))) (node (node (node (lf 188423) (lf 1116991672963498036) (lf 188423) (lf 188423)) (node (lf 11812520072) (lf 128654940913716) (lf 11812520072) (lf 11812520072)) (node (lf 14966972619) (lf 1130480481410842632) (lf 14966972619) (lf 14966972619)) (node (lf 2056439) (lf 90169885884436) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 1008923973604081750) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672337) (lf 126450682986554) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769369) (lf 1130525562327777302) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 855771894828744736) (lf 3514795) (lf 3514795))) (node (node (lf 13745439023113) (lf 900803493995544600) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 1035937872303784008) (lf 12953559213) (lf 12953559213)) (node (lf 123710025179297) (lf 138000521101360) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424565) (lf 655430) (lf 3424565) (lf 3424565))) (node (node (lf 10625756967207516225552) (lf 11543412780) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1646665) (lf 8265123247394833252438) (lf 1646665) (lf 1646665)) (node (lf 1630361895557480490) (lf 7969714090555602108424) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3539307)))) (node (node (node (node (lf 286731) (lf 9060384779) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 136350985551916) (lf 15235063971) (lf 15235063971)) (node (lf 5973286921) (lf 123159932829786) (lf 5973286921) (lf 5973286921)) (node (lf 15906676909) (lf 118756383326216) (lf 15906676909) (lf 15906676909))) (node (node (lf 221195) (lf 9328820282) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 9150485880549023481910) (lf 26941055131661) (lf 26941055131661)) (node (lf 981902380672499858) (lf 1130493675819008012) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 7010483406417541988374) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 15033524320) (lf 1812127763) (lf 1812127763)) (node (lf 16174686353) (lf 1053968763756265530) (lf 16174686353) (lf 16174686353)) (node (lf 9150593986187843141784) (lf 1130500274231050272) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3195157) (lf 104464745218086) (lf 3195157) (lf 3195157))) (node (node (lf 119307817394313) (lf 9150566928849641881624) (lf 119307817394313) (lf 119307817394313)) (node (lf 175926222913568) (lf 9150611991234194735176) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 1130514569895690302) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 8781650082664010203198) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 1116976279532273688) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 8855337974269622157364) (lf 11611185285) (lf 11611185285)) (node (lf 14698537163) (lf 125359358771296) (lf 14698537163) (lf 14698537163)) (node (lf 131407411994799) (lf 81373255860236) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11611021453) (lf 1008911876090232839) (lf 11611021453) (lf 11611021453)) (node (lf 8707709976289488486540) (lf 8486484158687564480566) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 135804250415255) (lf 1130496974890811412) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056411) (lf 972859988790345750) (lf 2056411) (lf 2056411))) (node (node (lf 46732801122309) (lf 1080992562758418538) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387137825643986964) (lf 109964048269376) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 794715) (lf 1130534359360454692) (lf 794715) (lf 794715)) (node (lf 3178785) (lf 11409080362) (lf 3178785) (lf 3178785))) (node (node (lf 10805797005) (lf 9150666008041444212760) (lf 10805797005) (lf 10805797005)) (node (lf 5033730115) (lf 14362001492) (lf 5033730115) (lf 5033730115)) (node (lf 7449927751) (lf 138003608223814) (lf 7449927751) (lf 7449927751)) (lf 3244369))) (node (node (node (lf 9463472261) (lf 819754091852234763) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 8412724202890844700724) (lf 15503581351) (lf 15503581351)) (node (lf 15839297676) (lf 128658162139236) (lf 15839297676) (lf 15839297676)) (node (lf 1153054011731837104) (lf 96766418878476) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1187975) (lf 117657073008724) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 900825483422728250) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348761) (lf 1103478675795738646) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248821441) (lf 972862187813519386) (lf 17248821441) (lf 17248821441))) (node (node (lf 84023517546408279781031942) (lf 8855247886883911794712) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 9150611986836148224064) (lf 135802505322647) (lf 135802505322647)) (node (lf 123160269373646) (lf 138000118366250) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309867) (lf 107764890763326) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 8265042159511796252716) (lf 2080595991) (lf 2080595991)) (node (lf 13490495621) (lf 1117018059967332436) (lf 13490495621) (lf 13490495621)) (node (lf 8121098343) (lf 5682272789415183171592) (lf 8121098343) (lf 8121098343)) (lf 3514795))) (node (node (node (lf 1237127) (lf 864791188308672523) (lf 1237127) (lf 1237127)) (node (lf 58826892337187) (lf 963870381587251254) (lf 58826892337187) (lf 58826892337187)) (node (lf 62128917192783) (lf 1130493675550572552) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056419) (lf 104463537258516) (lf 2056419) (lf 2056419))) (node (node (lf 5435957257) (lf 14362435670) (lf 5435957257) (lf 5435957257)) (node (lf 11216124835161333678096) (lf 981902372551442490) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 103972048137830297584074776) (lf 1130494776270176282) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227913) (lf 87966299504672) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346057) (lf 9150485864056349065240) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548461) (lf 13422461000) (lf 1548461) (lf 1548461)) (node (lf 123709958062240) (lf 16443228222) (lf 123709958062240) (lf 123709958062240)) (node (lf 3359031) (lf 118760812511306) (lf 3359031) (lf 3359031))) (node (node (lf 12953329817) (lf 9150566939844758159404) (lf 12953329817) (lf 12953329817)) (node (lf 40136939708425) (lf 8855446079352376918102) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962027) (lf 7231871349203642138632) (lf 131407411962027) (lf 131407411962027)) (lf 3342703)))) (node (node (node (node (lf 548899) (lf 864774695634010119) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 900818886352912436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490487432) (lf 9150621008329054142554) (lf 13490487432) (lf 13490487432)) (node (lf 62129856897071) (lf 8781505937789120135176) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1269899) (lf 125351036928011) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458380) (lf 1008906378532257846) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5704818709) (lf 16442818572) (lf 5704818709) (lf 5704818709)) (node (lf 16577781975) (lf 8191075027137100775446) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 1117018060974129252) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 15704342586) (lf 3691421747) (lf 3691421747)) (node (lf 6376087579) (lf 1130514567882424352) (lf 6376087579) (lf 6376087579)) (node (lf 3227927) (lf 11140726822) (lf 3227927) (lf 3227927))) (node (node (lf 972865490711134344) (lf 8855446045267516456984) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 141300197744817) (lf 9150620998433449492552) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 1130534361105285182) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 1071967769371164742) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 810742500255236140) (lf 1597603) (lf 1597603)) (node (lf 15369281669) (lf 1008905279020630068) (lf 15369281669) (lf 15369281669)) (node (lf 15772377291) (lf 126458870415456) (lf 15772377291) (lf 15772377291)) (node (lf 1080995317645164718) (lf 8781325796003048243212) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1417357) (lf 1116998270033264704) (lf 1417357) (lf 1417357)) (node (lf 3288719403) (lf 8855446061760190873654) (lf 3288719403) (lf 3288719403)) (node (lf 999917878962176150) (lf 1130507970007253012) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2105589) (lf 7010483408616565243930) (lf 2105589) (lf 2105589))) (node (node (lf 12147925139) (lf 1117024658043895920) (lf 12147925139) (lf 12147925139)) (node (lf 1098981675319574676) (lf 1035933474257272896) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332690034775) (lf 16845684774) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326241) (lf 7231979454286396899370) (lf 3326241) (lf 3326241))) (node (node (lf 10805747853) (lf 8486313016404165951532) (lf 10805747853) (lf 10805747853)) (node (lf 15235326147) (lf 1080983764853276756) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 1130525565817438282) (lf 61029808136231) (lf 61029808136231)) (lf 3391829))) (node (node (node (lf 10000375941) (lf 98965106884660) (lf 10000375941) (lf 10000375941)) (node (lf 11879637157) (lf 123157382692916) (lf 11879637157) (lf 11879637157)) (node (lf 6376005711) (lf 8855491124144743727206) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 118756651761676) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 125353654517844) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 981894675969933370) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332425) (lf 1130507970141470742) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 765699902952259616) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145171) (lf 8486322012608304431128) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107986125593821334) (lf 126456722931776) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338129) (lf 1130525563669954602) (lf 6510338129) (lf 6510338129)) (node (lf 3522861) (lf 118760007204926) (lf 3522861) (lf 3522861))) (node (node (lf 6375596055) (lf 109962706092076) (lf 6375596055) (lf 6375596055)) (node (lf 47833655337027) (lf 1117019159478976596) (lf 47833655337027) (lf 47833655337027)) (node (lf 7584129097) (lf 7453160220494521352200) (lf 7584129097) (lf 7584129097)) (lf 3539301))) (node (node (node (lf 79791760533807327459983364) (lf 100064886947894) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 1035927976698921014) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716465226540187664) (lf 16845438984) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1859763) (lf 9932767252) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 1053962168901124186) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 1035947767908483130) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709622509721) (lf 16845586458) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178765) (lf 93469494558756) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233353) (lf 1026904284635758616) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576148527) (lf 117661166649416) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859683) (lf 2056262) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 15972810832) (lf 3391803) (lf 3391803))) (node (node (lf 15101075617) (lf 8855446056262632734764) (lf 15101075617) (lf 15101075617)) (node (lf 5973286983) (lf 8855464093750886432854) (lf 5973286983) (lf 5973286983)) (node (lf 9224444023324234498218) (lf 8781397851398063046664) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3506547)))) (node (node (node (node (lf 1204357) (lf 83568521052171) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 7379562419573154644020) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663051) (lf 128657491050586) (lf 1663051) (lf 1663051)) (node (lf 13503521126143666798638) (lf 8191237149027105013768) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 9887652990688889487364) (lf 136348770959418) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 1116992771199762486) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 1130514566540247052) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 104463671476246) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 15301959780) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 900825484228100160) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066907) (lf 1130494776941264932) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408153) (lf 8191210143922015158310) (lf 3408153) (lf 3408153))) (node (node (lf 50031738707987) (lf 8855464059666025971736) (lf 50031738707987) (lf 50031738707987)) (node (lf 869299194305052832) (lf 9150666034429723279432) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 125909316706469) (lf 1130522266879852612) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342663) (lf 999917870841004102) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 94563637493771) (lf 2483101701) (lf 2483101701)) (node (lf 30239724199971) (lf 1116991671688134708) (lf 30239724199971) (lf 30239724199971)) (node (lf 15906463941) (lf 9150666047623862812768) (lf 15906463941) (lf 15906463941)) (node (lf 7584210993) (lf 720652910891106316) (lf 7584210993) (lf 7584210993))) (node (node (lf 385041) (lf 981894678989979720) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 8855464076158700388406) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568553951382) (lf 137998642053140) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007229) (lf 104463939911706) (lf 2007229) (lf 2007229))) (node (node (lf 12147925125) (lf 16643981323) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 117660629778496) (lf 1499191) (lf 1499191)) (node (lf 12913153249393488019486) (lf 1130514568285077542) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211559) (lf 1071950177185087530) (lf 3211559) (lf 3211559))) (node (node (lf 103364831690900) (lf 100067101294636) (lf 103364831690900) (lf 103364831690900)) (node (lf 1613893) (lf 1035951066443415636) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 138003608223824) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490135))) (node (node (node (lf 13221666949) (lf 1026919677798285323) (lf 13221666949) (lf 13221666949)) (node (lf 96768164659336) (lf 125356405981236) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731147) (lf 136354877866086) (lf 7449731147) (lf 7449731147)) (node (lf 2056437) (lf 7969669061156398088212) (lf 2056437) (lf 2056437))) (node (node (lf 927837190414745734) (lf 136347495596043) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1450033) (lf 1117002666804314170) (lf 1450033) (lf 1450033)) (node (lf 48933972287513) (lf 1130514567211335702) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260675) (lf 10738073632) (lf 3260675) (lf 3260675))) (node (node (lf 963870386017198214) (lf 1080947480969297944) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1414164371814629418) (lf 136352327729216) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510288929) (lf 1130507971886301232) (lf 6510288929) (lf 6510288929)) (node (lf 3309873) (lf 13153992772) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293657) (lf 1026915279752036396) (lf 53330676293657) (lf 53330676293657)) (node (lf 98530627489893313900199942) (lf 15704342612) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621361844068073544) (lf 6272586614173472079880) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3359083))) (node (node (node (lf 13490004101) (lf 1035927979182309430) (lf 13490004101) (lf 13490004101)) (node (lf 129204227498147) (lf 7379562420672666271798) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839167571) (lf 137997836746760) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 5903651740395191353366) (lf 2007269) (lf 2007269))) (node (node (lf 11879456905) (lf 14630838362) (lf 11879456905) (lf 11879456905)) (node (lf 12953460909) (lf 1026943867054456890) (lf 12953460909) (lf 12953460909)) (node (lf 136904298930377) (lf 1130514567479771162) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293453) (lf 11006427172) (lf 3293453) (lf 3293453))) (node (node (lf 84122774184073) (lf 10201235480) (lf 84122774184073) (lf 84122774184073)) (node (lf 12886466742) (lf 8412724213885960978504) (lf 12886466742) (lf 12886466742)) (node (lf 7181459523) (lf 2056272) (lf 7181459523) (lf 7181459523)) (node (lf 3244351) (lf 7969876249829001691198) (lf 3244351) (lf 3244351))) (node (node (lf 1008911880453030032) (lf 9150611975841031946284) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5436416069) (lf 9150666042126304673878) (lf 5436416069) (lf 5436416069)) (node (lf 16175177963) (lf 7453250292487068925960) (lf 16175177963) (lf 16175177963)) (lf 3424633))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 128654404042796) (lf 11208532131) (lf 11208532131)) (node (lf 5973352521) (lf 8634085152666482901082) (lf 5973352521) (lf 5973352521)) (node (lf 1974509) (lf 9127378952) (lf 1974509) (lf 1974509))) (node (node (lf 7379382255801213173892) (lf 12214951990) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053937981793255562) (lf 8265042165009354391606) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14430134419) (lf 1130485979237498892) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 8191048005539336503318) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 1080987065200279648) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 1035953265466703930) (lf 132503030833297) (lf 132503030833297)) (node (lf 1008925627905540248) (lf 1130493677161185312) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260687) (lf 765703200816054310) (lf 3260687) (lf 3260687))) (node (node (lf 88520954912905) (lf 9150548914451132366872) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356162593) (lf 123158724870216) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 16846274670) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 8781560010671462629438) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335431) (lf 1053925882802143243) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 8043681235024925491252) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175328519692063694858) (lf 8634103170363527299168) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 132507192058063) (lf 8191264170624869285896) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9731940485) (lf 900825483422728203) (lf 9731940485) (lf 9731940485)) (node (lf 6936768500368374268044) (lf 9150548930943806783542) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311441748119) (lf 1130491477332590612) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905708437720) (lf 122055857782806) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 29138736029701) (lf 15436144742) (lf 29138736029701) (lf 29138736029701)) (node (lf 1482805) (lf 8486403099391829803072) (lf 1482805) (lf 1482805)) (node (lf 1126021967331803290) (lf 137999715713060) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277083) (lf 96768432144426) (lf 3277083) (lf 3277083))) (node (node (lf 14698111123) (lf 126454038577176) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620096835744) (lf 1035945568885194836) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 9003074083391570215076) (lf 134704670638150) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342667))) (node (node (node (lf 2483200005) (lf 1116987274916986924) (lf 2483200005) (lf 2483200005)) (node (lf 12282290339) (lf 8855419039062914973748) (lf 12282290339) (lf 12282290339)) (node (lf 13557596300) (lf 9150621013826612281444) (lf 13557596300) (lf 13557596300)) (node (lf 140753663541484) (lf 91268860657676) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 647199) (lf 13422911560) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 9150666024534118629430) (lf 7449600047) (lf 7449600047)) (node (lf 48934106603545) (lf 1130493676490096662) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249018049) (lf 122056126218266) (lf 17249018049) (lf 17249018049))) (node (node (lf 84022336846697872777953286) (lf 8264916047727113371672) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 9150593972437638709312) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245099727) (lf 16845717546) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162411) (lf 118759067680816) (lf 3162411) (lf 3162411))) (node (node (lf 2214846487) (lf 9150449846254446313516) (lf 2214846487) (lf 2214846487)) (node (lf 125907571876035) (lf 1035953265466703956) (lf 125907571876035) (lf 125907571876035)) (node (lf 7584145509) (lf 1130534363252768862) (lf 7584145509) (lf 7584145509)) (lf 3244383))) (node (node (node (lf 319495) (lf 12080021515) (lf 319495) (lf 319495)) (node (lf 11812503688) (lf 9150666023434607001652) (lf 11812503688) (lf 11812503688)) (node (lf 16040714443) (lf 1130485978969063432) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 91269397528596) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 1035945568885194763) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 131948912214074) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426767385) (lf 1130534358420930582) (lf 66526426767385) (lf 66526426767385)) (node (lf 3383707) (lf 7453340377673756033056) (lf 3383707) (lf 3383707))) (node (node (lf 48929945346069) (lf 7896107267041817853976) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581245) (lf 1053952271081701448) (lf 1581245) (lf 1581245)) (node (lf 141302345490593) (lf 1130522265537675312) (lf 141302345490593) (lf 141302345490593)) (node (lf 3473717) (lf 14496235590) (lf 3473717) (lf 3473717))) (node (node (lf 87046201075363972919787536) (lf 9150548925446248644652) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535120453701) (lf 8634058128869695373398) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407546245347) (lf 6272640657369000624136) (lf 131407546245347) (lf 131407546245347)) (lf 3162479)))) (node (node (node (node (lf 548875) (lf 774702701744422923) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 7379517383576880857140) (lf 11476983971) (lf 11476983971)) (node (lf 119310502109321) (lf 125358956118106) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941677) (lf 122054918258696) (lf 1941677) (lf 1941677))) (node (node (lf 352267) (lf 117656804573242) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 109963377180726) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933397) (lf 1130494775330652172) (lf 5704933397) (lf 5704933397)) (node (lf 16712130791) (lf 7453205264187376533526) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 1035953267681312868) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607889) (lf 1080990361923141690) (lf 132504104607889) (lf 132504104607889)) (node (lf 1117015867454455960) (lf 16442982432) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3227925) (lf 107763280150566) (lf 3227925) (lf 3227925))) (node (node (lf 720660063086346376) (lf 119856968712216) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115691421873) (lf 125357748158536) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772442819) (lf 138001460625470) (lf 15772442819) (lf 15772442819)) (node (lf 3227973) (lf 107757508804676) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 10201653272) (lf 1597579) (lf 1597579)) (node (lf 15369347237) (lf 9150485879449511854132) (lf 15369347237) (lf 15369347237)) (node (lf 15772278987) (lf 8634112177562782056544) (lf 15772278987) (lf 15772278987)) (node (lf 1080995317913796814) (lf 5903633720499123699724) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 11610988677) (lf 1008911878976176192) (lf 11610988677) (lf 11610988677)) (node (lf 8707709974640019669132) (lf 8855419040162426601526) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609976631447) (lf 1130500273425743892) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105595) (lf 8781650060673777647638) (lf 2105595) (lf 2105595))) (node (node (lf 10182981044251920580612) (lf 1117021358502264843) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 169328347742228) (lf 963875879145603136) (lf 169328347742228) (lf 169328347742228)) (node (lf 745557) (lf 1130496976098770982) (lf 745557) (lf 745557)) (node (lf 3211553) (lf 11409162282) (lf 3211553) (lf 3211553))) (node (node (lf 12684894363) (lf 131951596797976) (lf 12684894363) (lf 12684894363)) (node (lf 5033746499) (lf 1026940568519524436) (lf 5033746499) (lf 5033746499)) (node (lf 7449927719) (lf 134706147213382) (lf 7449927719) (lf 7449927719)) (lf 3260753))) (node (node (node (lf 10000343173) (lf 98959939239947) (lf 10000343173) (lf 10000343173)) (node (lf 15503646887) (lf 8486511179185817124916) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 9150666049822886068324) (lf 1695823) (lf 1695823)) (node (lf 140753663541424) (lf 104463000387596) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1433745) (lf 119856096297044) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 1053947873035026490) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882121) (lf 1130500273559961622) (lf 66526426882121) (lf 66526426882121)) (node (lf 1157561459784024256) (lf 8191327230915257237530) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 100615582834835) (lf 7379517368183718068248) (lf 100615582834835) (lf 100615582834835)) (node (lf 855784546461073558) (lf 125357211287616) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123160269340878) (lf 1130514568553513002) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375405) (lf 12751257662) (lf 3375405) (lf 3375405))) (node (node (lf 4228112411) (lf 8486403088396713525292) (lf 4228112411) (lf 4228112411)) (node (lf 125907571875973) (lf 15301640276) (lf 125907571875973) (lf 125907571875973)) (node (lf 7584145481) (lf 6272568599774962565128) (lf 7584145481) (lf 7584145481)) (lf 3391845))) (node (node (node (lf 1368199) (lf 900819990092513334) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 981884780365168694) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192777) (lf 1130494775062216712) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056403) (lf 107762072190996) (lf 2056403) (lf 2056403))) (node (node (lf 3288604689) (lf 1008926172627337306) (lf 3288604689) (lf 3288604689)) (node (lf 11216124835161333661712) (lf 1008923970718318650) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 103972048137830297449857048) (lf 1130496975293464602) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3260681) (lf 909815091028377632) (lf 3260681) (lf 3260681))) (node (node (lf 18143619751945) (lf 109961363914776) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 8265105225299742343240) (lf 1564735) (lf 1564735)) (node (lf 1153045214564909216) (lf 16845881406) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3408183) (lf 130855440597066) (lf 3408183) (lf 3408183))) (node (node (lf 15100813465) (lf 119858310889516) (lf 15100813465) (lf 15100813465)) (node (lf 48933703852103) (lf 9150593984532266614870) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411765419) (lf 747672309632122888) (lf 131407411765419) (lf 131407411765419)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864774695634010123) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1008905279020417076) (lf 1351717) (lf 1351717)) (node (lf 118760746287240) (lf 126458467762266) (lf 118760746287240) (lf 118760746287240)) (node (lf 61030076833871) (lf 882780298453483528) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1400971) (lf 131948912001035) (lf 1400971) (lf 1400971)) (node (lf 1351104630041640972) (lf 1026920777310175286) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12544182333624451366932) (lf 16845471756) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577781943) (lf 8781370837496880168982) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 1117018059967332363) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 1117024657037197370) (lf 3959857203) (lf 3959857203)) (node (lf 6107521051) (lf 137999447359520) (lf 6107521051) (lf 6107521051)) (node (lf 3277079) (lf 118758396592166) (lf 3277079) (lf 3277079))) (node (node (lf 972865490711117960) (lf 9150593950447406153752) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 141300197744801) (lf 126457259802696) (lf 141300197744801) (lf 141300197744801)) (node (lf 6778806309) (lf 134703328313412) (lf 6778806309) (lf 6778806309)) (node (lf 3227975) (lf 118753162035270) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 819749699241558060) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 1026919677798547508) (lf 125906229436549) (lf 125906229436549)) (node (lf 129206509461699) (lf 8855491120846208843872) (lf 129206509461699) (lf 129206509461699)) (node (lf 1076488969238724782) (lf 5903651734897633214476) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 139275) (lf 12886007872) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 9150593966940080570422) (lf 3288719399) (lf 3288719399)) (node (lf 9076798002144061571222) (lf 134700107087892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105581) (lf 7453205266386399789082) (lf 2105581) (lf 2105581))) (node (node (lf 10268876933) (lf 1117024658312331376) (lf 10268876933) (lf 10268876933)) (node (lf 1098977826827436180) (lf 1080969471202066496) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332690001951) (lf 1130507971215212582) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178789) (lf 855777392386883626) (lf 3178789) (lf 3178789))) (node (node (lf 12684894357) (lf 9150395803058917769260) (lf 12684894357) (lf 12684894357)) (node (lf 14161633475) (lf 1117012562409111636) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 1130534361910591562) (lf 131407143526567) (lf 131407143526567)) (lf 3490133))) (node (node (node (lf 11074117765) (lf 98961684070411) (lf 11074117765) (lf 11074117765)) (node (lf 11208532105) (lf 8486529193584326639668) (lf 11208532105) (lf 11208532105)) (node (lf 7449747535) (lf 128658296356966) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 972854491232124940) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 128649974677515) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 1008916274136809530) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769429) (lf 1130511268676403222) (lf 66526963769429) (lf 66526963769429)) (node (lf 3219847) (lf 104464342564896) (lf 3219847) (lf 3219847))) (node (node (lf 819738705199775878) (lf 8855256894083166552088) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1107989974220062870) (lf 128655746220096) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332690018385) (lf 1130534359763107882) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178801) (lf 122058542137406) (lf 3178801) (lf 3178801))) (node (node (lf 6375858207) (lf 963864884029325356) (lf 6375858207) (lf 6375858207)) (node (lf 47834058006599) (lf 15435874388) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121000009) (lf 7969669054559328321544) (lf 8121000009) (lf 8121000009)) (lf 3178857))) (node (node (node (lf 9740205138888510980100) (lf 963870384875814966) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 1053942375476838454) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716473473078771728) (lf 1130507969201946632) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1728691) (lf 118757188632596) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 1080983766665396314) (lf 10805715085) (lf 10805715085)) (node (lf 12953460911) (lf 1053962166686400570) (lf 12953460911) (lf 12953460911)) (node (lf 136903762043081) (lf 1130507970409906202) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195149) (lf 7010528450110397169700) (lf 3195149) (lf 3195149))) (node (node (lf 10330573015638421454868) (lf 1035911484024717336) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 96111964126363120197550110) (lf 8486484168583169130568) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 16443326538) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 122060286967896) (lf 3440955) (lf 3440955))) (node (node (lf 123705863905425) (lf 9150593961442522431532) (lf 123705863905425) (lf 123705863905425)) (node (lf 48933166964745) (lf 125358687682646) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234301610) (lf 93467615510536) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 83572212531224) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 864790090139303988) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 9150666044325327929434) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503521126143398363182) (lf 909801896486158344) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1206973497100812292) (lf 1105978) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 130304007577771) (lf 12214501430) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232641372183) (lf 137998105182220) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147481) (lf 10066903062) (lf 8121147481) (lf 8121147481))) (node (node (lf 14161240211) (lf 1053968765970890854) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 7896107289032050409536) (lf 12148170899) (lf 12148170899)) (node (lf 122610245001371) (lf 1130500274499485732) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 909818389160575014) (lf 3490073) (lf 3490073))) (node (node (lf 10404224882845061103626) (lf 9150611964845915668504) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1153027620231151792) (lf 131954818023496) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 130307497435301) (lf 1130534361507938372) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162443) (lf 1071978764487606342) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 981879286095626284) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 12080283700) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624713357) (lf 131956428636256) (lf 13624713357) (lf 13624713357)) (node (lf 62129856716849) (lf 7453205258689818394636) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647185) (lf 1008916276754251848) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 125356540198966) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 1103512760522489876) (lf 1777753) (lf 1777753)) (node (lf 1941693) (lf 10335338522) (lf 1941693) (lf 1941693))) (node (node (lf 810731505810817156) (lf 16644137080) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307581975) (lf 9150566950839874437184) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913148743045081579550) (lf 137999850012710) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227943) (lf 8191327239711350259754) (lf 3227943) (lf 3227943))) (node (node (lf 103364831690892) (lf 981879282807029804) (lf 103364831690892) (lf 103364831690892)) (node (lf 55531042054213) (lf 1053965465221333076) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857387704486) (lf 138004682096720) (lf 130857387704486) (lf 130857387704486)) (lf 3227993))) (node (node (node (lf 13221798021) (lf 1080962874132037643) (lf 13221798021) (lf 13221798021)) (node (lf 11812520100) (lf 8855473082258443518004) (lf 11812520100) (lf 11812520100)) (node (lf 6375989319) (lf 131957099724906) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 84672327663636) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 136348770959444) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 13422362682) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426865689) (lf 137998776270870) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293443) (lf 118757993938976) (lf 3293443) (lf 3293443))) (node (node (lf 963870385950048390) (lf 10201022488) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414164371814629402) (lf 963880277192114248) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510223393) (lf 134701986136112) (lf 6510223393) (lf 6510223393)) (node (lf 3326257) (lf 118760409858116) (lf 3326257) (lf 3326257))) (node (node (lf 10625612834976808763408) (lf 1035922479140995116) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 98531217785703672605851654) (lf 1117024657037197396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 7231817306008113594376) (lf 1925227) (lf 1925227)) (lf 3391851))) (node (node (node (lf 10268844169) (lf 1080963975187660854) (lf 10268844169) (lf 10268844169)) (node (lf 783720904639398026) (lf 864791189650931766) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704933443) (lf 1130522262853320712) (lf 5704933443) (lf 5704933443)) (node (lf 2007221) (lf 6125012669280108625942) (lf 2007221) (lf 2007221))) (node (node (lf 11879587985) (lf 14630871130) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 1035951066443415610) (lf 11879686289) (lf 11879686289)) (node (lf 123709622395033) (lf 137999044706330) (lf 123709622395033) (lf 123709622395033)) (node (lf 3326221) (lf 11006509092) (lf 3326221) (lf 3326221))) (node (node (lf 119307280507029) (lf 8265105198911463276568) (lf 119307280507029) (lf 119307280507029)) (node (lf 12886466734) (lf 8486511190180933402696) (lf 12886466734) (lf 12886466734)) (node (lf 7181459491) (lf 16443441240) (lf 7181459491) (lf 7181459491)) (node (lf 3350935) (lf 972881979022819390) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 125355869110316) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 131955757547606) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726117) (lf 8191120055436793167880) (lf 15906726117) (lf 15906726117)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p34123 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x436286fc0c907be1c1486ec7f70f2d436e1698d46a18340e41bf8383070a0cf417687570da61c0439d80c90486430286cc0930d56097c6a382d321af0a8414150d581b6153425950d387ca36ea868c7430f961e6a6ddc08f2196199433685c505761ac4357864d1b764344864873b0e7e1b4c36d87570e0a434c31f8da519fe36f423081d10191434e3558c55161e09bc17450d1811e0aec3558d3f19da350422b863f03a2315458780c904de1c243ae82e8a197019c0348d3a9b77023c15d86ad0d5636ec22b863f18aa304c587826f05d21d5c36987010e76032486490c1833633b26ddc6ad1a7e36948648461219502e607a809307ca081c6c38d5b05761ab405c80bf01e636ec8608d3f1b4a4324865c7430dc21e6c1ef83e1075e12646d984650aa143060368d511a7e3694169838301ba0cf423282431b661d0c1d786e10f360f7a6ddc0f30172013404982bb0d56432c8608dbb1aa234fc16990cf848243360ff8286a183024c35590c11aa9432e6c180b9057636ec69a90c9840a09026ddc0f301de02fc05c87430dc21e6c6ba83e507be0f841d5849b1a2e366c7e88dbaa18f09bc58750c58d661abc338866506aa0e9c1be50c3875e127c1f150c185a60a0c150825ea17f00c414350bd80ce1aac11f903b03fe35141698286a17706b468650b983ea153285bc053010d40e604a9038840f361c1039071216e356c64b828d0d621abc326863d1415428e047828d01ca428a85bc20720e2412c6a350b5820604348138ceea16701cc0028146a133426406450b18bc235e2857c09d05ce1bdc4038758a10f421c06450ad8fee1c52852c49f19a5425e38a90958fee1c12843c7071fbe051a103c2d720564254049908700de361c35986af06fe0e0c06e8385074e0d240d682070512425a84cc70905d61d76370875ca12f113c35886af0d5a1aac85280bb018a425c84c82e70eae1b4c3f390ab08ca193485681cd19be337431f85e11626066c60c50ad99fe33f467d863f0bc216b430d50aba152340c0ea8cc2a15307340e88ce4a14b42946ad50a780120f7a852d09d089e428c12b909aa1470aec81b8065214301a466d509f8bc2337284ec08d011e33ba84dc0f301d631f2103c20700ae1acc35886710cde19b432e81b5066a048411c8fdd0792168284ac2d70126421c0378d870d661abc1bf8383070a0d2481583a701ba06b484a8d4719a6356c67a82c1039a02342278065206e03cc6be509999e20734667509799de073466550959ab6424e691828b1a8d42464028710a11f01cc846c0c9206740cc374508b893e0532844c63d05d91c9e3f48726a0571acc35780f72055421e355820f050d421619e838520ed420e17e837ea10312cc0ac507f856e019c06490370e0a0e1436d837d0e7e0cf411f507da0760e1419e837ca0f707340a3507985ae0d5283bc2e71fd608fa83ac8050e7541ce4038722a0e31acc35886ab20df0ab4158809705a641b61048286a0d720143c950698342419e06490658e46418e4038702a0c30b341c9837ea0bf1cb40f0505d86fe03741c2844f03be032482dd0330e5940be338866500da01bc1aa902ea0b31b4c3748072a0af043c0ab5055847e414e38b87e90e8141460a38073209f1c4440286e8a09b1cbc386c8070e19412e355903f812e40fa7edc0991fb5412638c8205047e411e3708742a08b07d42b847df90121f7a821c0f103bd41063a180c90dc21c2281cc6ad207140fe1698282a07b025481c40c3818a030c81dc205047d40e608b81a8a06f0b9c81ac0c90eae40ce4028700a063117c6d8502f81ae0e0a816c0cf070540ae1d3837ea05308cc7f850278d5a409604a81a8a0470b6c1bf50218d621abc804c30b0ca127c680487728e3f1c7c4f8501f82a60d5280ec0ab089940068008772a0370c5c80cc6a10656405e3fd876390121d8a809c67f202540561b586c0a0270c6c19a50118cf61b0c352500f8cf61b0c3514781841a00da373c6e70f0140361c5834320171e043b6c80b0ed940264058760a00f0c541955005810a1062801c14506851c7e29889dc8dcb1b9438f500190161fe23dcc67b0d451d9640587b8861f1ffc3b242fb861e0bec06e4fff806200cc2c94ffd84260b541404ffb8d1a13347fcc14509413fde336865f1f653fd6169827e9fe7180421a84449fab114c3208fd49fe319fc1b183329fdf3fbc71483f11c451aa636286a89fdf101c1fa8e209fdb0ba47f5c73b1fd320143ab4fe786ca1b027f2c06b01f6061c0434fe380120014000845307de12741ee81491fc31e647efc7e90e2d3f7606a80d9006d0836105820d0cf13f6e232843a9f8f0fbc7e34fd98c8e19441678fd788d20372246c11509193f56004800107e20f747e084749fa71b1c3544fd181f601ac0c6840f010d1f0e40287c29f9f13f43544fcd8cf61aa27e5c6ab16293f2607f83109f8f114c00480010936155c7e2c3dd1f8711cc7e0c7931f7f20143d444bb859e18d225ac4bb0cd212d2640cc7b0a3232027dec67f046616a27ddc237045200da7dcc68709ca1a827dbc36d0d813ed633786611f670d9c3604fb1841e09fa3e7c8090f9d3ebe34284d30d413eb67d68bc1098a2fb27d6c4cb09ae2ea27d5c6870d413ea6350865306513e0618c837106b93c767c68f810b6a3c727d3c20f05a2094a7d2c2e30525) (ReplayFast.packedGroup 6 0xcf42338cfd19fe024407986d705ce33bc3ad82870fee07fc39f823e940f40845034c5fa22e0dfa503cc5f222e1aac8418a0698bf3f2c32e86710cda199435886ab224e33dc894830105fa2d5c62f835104aa093c2d18c570b8e3132895c24f06a144a63558a0696af1aac894837116ad44a63558ac48ee70e24373c6e70ee5449e81c86ab224e0bf450351278d562d5c338866506a63f2c3558d6f06e22b12810d0211f95405e80b8328a23b18e4318511ba16a356a810c6b30cba19c433286ab22361dcc405874f223a445c67a9039224644041aa833506fe093c89390210171449e85a91010d66197433686b120c209540e185a301361aac5328c4d04360a6288ed11d1add449618b8328a24302543559120a247445c1c15121850a447e0189026a237446c88eccf506de1aac88e837116ae1ab43558c1d0d661abc1d081f50a5a30ea88ed03906de19c433286ab06a62b1288dc6b30cba19c4355835f062e299419a910119e9076e07880c903b611ca88cc039007632640d88cb4a22f0b6c16680b8a16b40e433886650d560b7405c82db07060dfc85a8354990b05a40b28ca7035a321288accef0bc233f2640cc8118d1444e35786b10d5611a4888c6510c65442608686da8f4b0b7405c82db0706412c88282dd01720b6c3388665067a0d541bf83852072427488590cb221202fc0798d51221e119c2348d3f19fe36f46d98da520760ebc28c87430f961e94211510f8cda1994355910d8b8218da885c2b5056e34ba884d0cb05ce1d6c3fb873f221240ec69a5109a19634bc6a685b10485441e234854ca20b0b7405c82db0d56408c1c190b5849e40868108630a11701946aa8d4d216a0754845510388be34ea880c111204d32a66548163198d426635586310c6e18e42279098a1ff34540e38cdca1b70c5c86d50a3a146330c0e28cc4a1fb342c0e281c719de40e4665507f812e0b4c3558283050e0a240ff907ea1f7354c81d50f98fee1cfa87bcccb195a31c4878c165028d43163988ce38fee1bb266bc06721f1325e2f08d3c8dc305a40ef46db80ca032484b814c8da71ab437040b9840e361c6ad80b90db61b4a370c499093e15446a046d39a761184664806521e20aec338866506aa43141be90f3070a036c16990f71a5e023c06487011a7e1b4c31f875705d91b6e05c8d871ab60aec10386ad0d5619c43328067205e0d54862902d21e6034c06d82d3192e10ec010803307520ec481386db19b6335c66584610b6a43243a186e10f360f7c1f283ed07d2319c671818d010d1b6e84e80670576351c6ba8cf5040a11842da81cd04821cfc36d87051afa03cc0644c97992e35e286dc32913e20d7a85cc80b0ee541f6045829101411b5e102806704ee1d1c3a486d30dae1d5c39e907d05cd428e0e381cd19d1325e05c8cd3040e02e486290f301b61994338835506fa325c0ea86ad2172360a64bc2070172431487982d30cca19c41aa837d070a361c22e8d5b1a8e428c64b81ad19ea361c10380b921e60b4c6a385e121f611740488d5b05761ac4357864d1afa03cc31f90da9fcb013c7f250fb840e34d287cc03b00e543de35681d521723502879c6710cca0d541c150ef9a7a16d46d040b9817243bc87950f5900e1bda81ad03505d143ce1038d870b5a34ea878c0f31a7d43be6c385af0171436e10280670d5a1aac60c8b1321b6066c36980c90eae1c1417686db070a1cfc1be90e7867a40ea871c5af19d9436e38087470192066c13c50958c2630726ddc08f00ce081486482770e7a201c3a44d53a12a1cfa650c1f5074d02e66c38d5b040e1ac4357866d0cca17146a980b90c7a192435590c718a902e665080b50171328610386650cda171450240b9a0721acc0df80b91ab6361c6dd8ca108ae11846d24dbba072037c07580e521b532868388d53040e432c332866d0b8a40e46c38d5b05761ab46dd80cf01a20dfc50281fb051a15346504dbba0e2354c05c82070cca19b42e290391ab6361c6dd8a05051a326c64f83f321b742dc6324ca1811e323c6448ca121ce43226a9c2072196361c6ad82bb1aa6436c6978d4d18e2118407590e31922438487550ed8e02201437a50e39aa6081c86d8c711a9a438c870c3f31aa1436e355809705a60a0c87090709aa702e403686b30d5e1aac6a9809705a60a0c143837f20e2007c07a808703020e9a85bc06d0d6642dc0438181218305f40de50b78d66426e026804f0381354e6c38d4d08c240e484e80b9040e432c332866d0b8a01b46ad82bb0d621abc356864d1aa203cc31f8c13161e2e4c86083ef07ce033c6a98d4b030a42da05cc2072196199433685c52072361c6ad82bb0d621abc35680b920e2412c84e909b1922353407284610c9a354431f8c13161e436c86050eb8072429c03b82410dd20054369879307bd426e81c80b907ca081c6c38d5b1b7603cc0728c9e81730f9410390391ab6361c05c90e3213636ea874c45d08c23682371c79d01921b8c38550a78e761d0c36986e10dd21e6c85350e3840e438486586650cda171481c8d8721c6356a873c73f03a21b6c872c7050191438e35886af0c9a4362870c0930d560b4c14182a104b9436684d82bb0d5a42746778d4d1aa231c4230863f18262c3c0cd90d381921c0438286d30db61ba43cb90a7a14e01da05cc2072072361c6ad80b921a6)) (q (ReplayFast.packedGroup 6 0x25c046806301921aac164914322aa0a0c143828903fe323438088050dea02348ef8c9a991b023403180c90e02201437a8c8d007a47d404e8c8ea3eb018c8fa4c8d8e02201437a808d23be3232905c2c7011a073c03180c90e0a1fdc3cb8d4f1a5e3534904c5b523a63542900c515219e36dc8748d57012e420c1b79181039e023403180c90e021c1440287f70dd21e5c6d88d2d875e34b486bc3f31b7d34b604b80630d5a1aac1ee8077093200e401e8551194634b406d90d6a2df1c143fb873f0e0220143748d57012e420c6a1836f2302018c355916f059208048ba8287047e05840138031067a0cfc0ab8ce6a19f073c04686ad0d5611a42a68553219e451c16c86331a9a482431c92010f260fe440287a908f23542867d1ff2406433c904d2051b42481e2288da4a40b11642298db2a4070ae41618d30a19f11a40e7808d00c61aac06487050fee1e5c39f92011a9a433c16a9170a19f018c3558d3b1a9a025c16a90cea4031ab423485510932018c3558d29075e0f8c1ee85ab07e618dc16a8d50a3ff11a48fec66d0cca1aac886c2cf221947ee08691f9867e1b6a28ac5151b0547de10291f58b6a41028eec35b23b947ce35786b10c7e193458c51dda3ba371a8f8c5ad23a947be0b0815ca3db17148f5c5b51619455616491548c3b18fc30e91e987e6479c3098474a3cf0fcc03183e10a6a11ca8f2d0611a2d478e19e8382a3c30ec48d0c0f90899367e0318db12342367a8eec6af0d62191c8ee51df80720282869c5b521a547763558b150cda199458c86130b762c428edc0632075464e07584592325476628a85171b693fae1768feb2075474e2288063075e474a8ebc6ab0c6e16ac22880ed011a018c15f80c90e061c1440387f70e461d243cb82791b5a475603191d387e60f7a8e8d03b0e76429c8e2c8050b561d5c8e286309a57018c3559083050e350410482c3236234aa8e7c0eb01c2324a8e6c0eb08be16c48c951cba05e0bea8e4c3dd00ea471e24c816102b1471631c82eca387025c35582d5050e00d43568467087534a603186ab1a9e36cc04b908305aa03b414383f31a7a08241618d292363032401e91b0a383371c24f8ce6a37f19bc33284bd0d5a332c6aa91bd893e2fa28ddc35b034946e68a38d46a36f1c2c06451b599ca146466e51a3a3460afc6c551a3a28e35326cad1671a920b046ca4d898876468c1d88d888a7f1ab457d835b1996355424f853ea36703248d8c701100a1ba403b51af87e6059403a51ad82ca05228d5c06302d205228d4c49f19b9469e36b91151a0946962f08428a2cf0afc8b351a38e0220143748063234300fc1f68076a33f1ab435587ad0f661fdc3bf87970e160f7c06483a9075e0afc21d8d4ea33b15648a7519b900a46663d48474a32f338c3d64279857e0d6c0098015034a108413c5195893e2bc28c9c3f921a7018c8695191893e1b6a896c169225943a68748db108b236da8c7c701019146368b582b91a91462e2058478a31342746779187840a41028c2c3f308f12bce1ad8af2a3070c041415181a3020b141638d36a303350c1618d94a083410412048098cda199435585c516191fce40487f30cb14586356916106e22bea8bfc6ad168145d6031917486ef0d6c1bb517d99c61d6a8bdc0e922f3018c03c51778932154c2a55175807a01ca8b9c16901d20adc82851718b5618da8b7cd57228634b2471c6650d5e19bc0478d0b1a9a127c25e85711aa21564471516d80c6423a8b5c2bf056a3572577c559093e2bba82cc06320b145a601c803b191e06c46555167858e355a8b2c3f907bd458e1fc83dca167156423c505180c642cc3e58743047e00440039050a167018c3788719216540c623190309aa7354c12151618d5a2ac282dc0c920b6079a82cd0590e01457e6ae833f199d185e0e386b30d5a02540d4811103b2070c07c8103057a081404781470e221c5c40287e90e5a1c1c3a081e1019209142a986ad012a06a4012844f0c2e03742a682cf2062371a8aec2cd0705418e00b80c920c61b523a6c7cb0e9941b63558d1f1a8a025c836515b859e18da8a1c2092285456603684ab02b11e3e3fb878ea2af0824156479d8efe1e728aac0930d560a7414150eda1da03228a9c703019145461ad9065819241940cf514da29a11ca8a7c0c908f245367df8700a2970b3c32351499a8a0d6c6ae5147812e420a8a2d0cd0719450e355809705360a128a0d0c503bd44fe33686650b8144ee03180e1227544f60b28cb2a277027403a913999c61be289bc10d028d09d61ad8274a26b0b341bf5133811e09d2898c2c9050d420e3559082a25f40e4880818e8eeb20243ba512d80c603a40e381df028e42b439851298d66409c08881c3013640e46428ca502de3312893c7b30efe1bfa88dc74d0f961bf2882d06119e143363fe8784a107083c1688286a0e31f2c36f503387e640ae064903300e9408602681c28ffb1ffc3fe4fe98e1203227e5ccf7207233525abccd3159f40e467a47b590121ed2503c31706551b5e50386d719ea35bc81c86b30d5e2d5c56786710cca0d4a5abc6710cca0d4c1c28b571f952b3e1cf8ace8e8f1d1c7f482e6959f1aac5ab8ace8f4b019c355903b047e433467746d7a22e0dfc5039021223633c48828ced056e019c3d29071012602e488b86ab070a40bc815838301ba) (ReplayFast.packedGroup 6 0x1ab42a884990a9a154c1f984531f893f0622986ab0c6618dc31c85ab1f81322e0ce8c9f0a2a023403191fd1b0e1184645920523f61e5c3fb87050192071490791e51a25483e8308d8ea3f7118435685510932018c8fd83a9075e4824877916307c1482635686ab240f026421d5205858a34fa8fdc4610d5a154424c806307c616d469f4c8b993e06748fe8d8708c21ab428a854d0aa6023403183f323f6453464585b5240a34dc1609061019207146844c8b80c6067428a86ad0a9a154c8fe8d8707e6453423086650cda17140468c8b1621481635686ab21de16d404c843b1a5e00d48984fc187c23f0423c514d88c245328fdc3f3033a47f46c384610d5a14542a685530aa212640318fc5875e3f1286cc7a908e5322e0cd80c9058a34d20cecd751afa327c28a846908ca067486c82070a2e36320cec51508ca35e40ce851508d2361c64586ab162b178458a51e38cda19942dd419da1b2145423280db193e067428b8d8d07060dfc830833d06920e1468a912d19b9436628a8c8b08ca43646bc851508d2199433685c51b0e1aac2f08b0d0b6a34d286ccc9f0a2a11a46c38c8b0582119422780db011a018c0cd80c90e0a1fdc3cb873f1a6a08142da91d3048a478c6c64c8b8a2a11a464f8c8b21b2451c1038d48a1b3145423486af0d62322c32683f31b0e119422780db01aa066433686650d5617146468283051240d40cd9083962216d48f98d30a06b323c0468063241e358c31f9034991f0aec1628d30991b018c0388d451a5e16d486c4c8ba372327c28a84691b0e1194227808d00c619b433285c5191e420c8fd8c8b22aa35246979061058a482487e86e29917327c64c8c8d20c2071464551fb8d62026c2245083a1de2c42647c515089e02340cd90831a4e32348aa8d46991b14542348d87089e32446468c8ea10714542348d8708ca113c6a78d3d191b0b146464d2780720ebc04f86f90dee1fdc40387970f5634e264fcd2701da369428a8d2701d203840768c9f012603ac6b291ed06b6037c03886ad0cda1994841854d240247f48fd8dbf0b8a345c69f843f0aca16d46cd841315b1480603782cb01b9420e28a8465210547ee8fe8d999b6636fc2f08d98a3db327c8aa8d50a107349c07685171b65366633686650d5647b469f4d27a106349c6cc4d9d8d5e1ac4355845721ae36c26ccc0990d5a1aac28a846508760ec46cc83a91b4a00fc03183ff00ee1bac403878d0a5e0f02693cd2708a635f26cdc3f707da3672693c6ad0a2a420c232854d0aa6154424c80990d5610ec1d883a91a4e0afc0e7808d00c603243808705100a1fdc3d487971b3636646d291f187fe11ca8d0c0990d5a1aac21d83b100521ac416591a101b936a66d4840908e5366e0318d3907ba0fb46cd5083a10648146d09083240a481a8f7c6af0d621aac888518b80f243140f35083a1064842889c6ad0a9a154c16c911305961aac6d286330c72462a8c3c1cf011a47ea8c2c4691b61458e1f98db2a107349c15f90830a2e458c6d951778c7e11d28b1c3f3011a073c03180c90e0a1fdc3cb8701100a1ba48f890e180c6002403b50cfa1de461a841c5150d5e1ac435590cf21c2420c6db846921af0b6488850839a4e0afc04681cf00c6032438287f70f2e1c0c40387490e46145435682792106036c16c85510932435c1ee50e19a4e0afc04681cf00c6032438287f70e7e438469e910d8b624322870cd27057e02340e7806301921c143fb87970e06201c3a487230e0220143d485150d5a09e469c8d4b0aa212648b150cf9a4e0afc04681cf00c6032438088050f52145435686ab219e0b2c8418db708d218cc2a686391b66154c8c250839a4e0afc04681cf00c6032438287f70f2e1c0c40387490e461c0440287a90a2a09e469c9082a19f145433686650d56433c6db84692219433e69382bf011a073c03180c90e0a1fdc3cb8703100e1d243918701100a1ea428a82791a72420c1678dbea107018c35686ab1a96154424c83e30b5618dc6df4d4b88d236fa69cc0630d5a0fcc1ee917708e5349e0e78515011a433c6938d392386352c6d884571b49352e23084531b7d34e66a684531aa1349e35684650aa2126404c86ab08760ec41d48029006a0dbc0318d4b2106470c1439181059203243808705100a1fdc37487971b3e34e46938d3a9a73018c1ee83e307da16d469c4d4b8d5a11942a6855301321aac21d83b1075235346a590e107da1e4c40287a908e63542867c515219e43a490082c7039e023403180c90e0a1fdc3cb91ef228e353c9058d4ca1c3018c3568551093243841ee520ba28e35442d691d2a3df480428a920b23de484628b8da09a4f025c38287f70e7e1c0440287570dd20b1c03186ab1ac248441448285006207fc104823f1a4e0cf419f917519b605840ab5211858e0ba431f8da4a3df025c163808d039e018c06487050fee1cfc3cb8701100a1ba4355920f1a7a43bc120824303fe0054003833d067e0a1c1f1807319ba035c24c91eea41f023403180c90e0a1fdc3cb86ad075e483490780db0aa212641ee83f31a7d483e04b8703100e1b5438088050e6e1ba404680630d560a0c1438289003e00c40ff82091a3a00f400b8073043a041c0b08327027e32aa906c3af012e018c06487050fee1e5c35686ab0b6a0f8c24c855101b60a1c0ff9040991b))) (q (q (ReplayFast.packedGroup 6 0x461e38188070f420674046918297cb19bc33284bd0d5e15c43568d0b1996156424f8be4a3070ebc211516f834a001403b51658e0a1fdc3cb914722de482c6a745558aaa14ea8a6c1cf03a23642888d1b9060d2bce35781d90ab215c457950e1860e451c6a38d6f033a435e356909586b62bea64fcd13057e342a579c6ad18190f6e38287f70f2e1c0c403872323a6475464f8d8c860f0c1c1ed844f15e6113c22990d721290f6e6be83db060e435c87043db87b635d2870d11120c21abc2b890e11b0544468308d10a1c30674356855918190f6e183906107b6071468843db87b6361c69a8307059a0e0c19e808d00c60b142da8d5287b70f6c6be4d539aa603221edcd7507b634d2869c2bd20750f6e23385b11af20ebc8e9819d011a4532183c3db060e363a64dcd8721c234da183c3db060e113c579d1fd1b4a11846df442782ea0782183c3db1a7e073c0468063084e47f48c080c9033a1ab433686650b8a0c1c90c8703100e1c8c0e7819d011a45bc1ad81a2884f0f6c2138c9b033a1ab433686650b8a2bcc6a185ad182d2bce0ce86ad243236fa13cc2790845109e0e783db011a018c2338db31a7e36941d782c301921c143fb87970b6245921edcaf3084e34dc1ed819d21a647f46c38d8b21c31ab433686652435434e0ce808d08d211946c58d871b1a16d41d7914d23a536a63ca8d39900e1e82213c42715e7113c229845723fa36c2213c3db084e47f48c08af295eb025c16480dc95e71ab42a8849923fa02340e7806301921c143fb87970a7e1c0440287a90a9a154c69d918719b612ac6d4453f80c60fcc90b4427839e0f6c046806308d211948c080c90e021c1440287f70f521e5c2138d3b1a7a0ebc69c4427811a073c03180c90e06201c3d08701100a1bd423280db01aa06743558af307e646146d0842708461784004853e95e702340e7806301921c0c40387a10e022014374866508d219b42e2846501b206745798da121c2108a579c08d039e018c06487050fee1e5c38188070e461c0440286e9033a1ab4579835b034a2bd40818013000a04342da83dd00ea471c6734af3811a073c03180c921a645ba1edc3db15e6362a84ac4551b592bce57983db033a47f418348fd81fe0372183c6ad0cda19943558db10b8a305c57d8c1d11fa184c1ad8c211a9a0b241834d2980c6032438088050dd201dc0039040860f1aac04b8283060e0372579c3db1b160f6c0ce806315e6326e06d80d5033a1ab433686650d5636c42e28afb183a305c1ad86131a9a460c6104af3839e113c06d80d5011a1aac2338da11a760b0c06487010e06201440386f50e461d243d08423001209e429fcd4d22aa0a0c64d828901410f6e0ce86ad0cda199469491fd0b8a0f6c69b92191b0d0f6e69491fd23020fcc229819d011a018c35686710cca1aac0e780c90e0a1c1c3fb87e90f2e1f2490b849915e603fc1ed8099087600a401980dd0592444429f43db8e0a1fdc3cb8703100e1e84332866d0b8a114c0ce808d07b6475484a842321dd4256229819d0cca19b42e283db0e06201c3d0808d084636da1edc6ad07b6305a579c45307e647f438287f70f2e1c0c40387a10e461c0440287a9039e067435686ab15e6485404c843b075211d484a91d4a42b0fcc229819d011a48548ea90ef0b6a10a46a08d090c2642ca579c6af0ae206743568dc71a3645bc2ac8af2a42b06740469214a42f0f741f083a9075e48248778db69a530674356866d0cca34a469b92171b0e486e2e292198b6a305a90bc453033a02342338d8d075e45342d891d2a29b1e54695c8070f42108a694c3f308a6023403181cf1a5246040648703100e1c8c90b84991a5603640ce914c9a5702340e7806301921c1c3f487c901b603540ce86ab0a7e47046958287093e07fc8fa8cc8a42f1c143fb87970e06201c39181cf07e6114c0ce808d00c60f7490ac0130341484e338866506a20572908c0630e061c1440387f70e461e5c64f83dc9a53119c0e78453011a018c3588d2901920afc1618d2f22aa1122694c46701b20fcc229819d00c619c433287030e0a201c3fb87230f2e327c1ee91d5093234a4907c5b11a82127c66451e581b2453633886651a5334a4888c35102bd34a60e7808d0206068264fc1cf033a023400983af034a0d6c694419d993e067407480eb01da363c8f28d64833b06746ba50d78d5a15342a886710cca1abc1669061070615cc25583549917032484b81488e170b6c8884515812611220cec19d193e322c28a870b2106081c6c750838d5e1ac435590d68e1714546458c9f0e1602e46c7470b8a2a067464f910f05b6363a28acc8b0d5a14540ce854d0aa6154424c8c9f011a018c22983f32106451c7e08d87040e35246ae82c10c7e11e43d9877f0e1603240cd91f29f830b647e0508387e6114c64586ad0a2a06742a685530aa2126464f808d00c648146c38c8f2106066c8a680c8a107199433685c5210548161f9845300c63f0415982db05aa352469b820523f60f741d483af241236328fdc6ab0f261e6c40287cb0f521d0c23c82410c7216ac3174c8b991635f2884c199038a428c6898fc586920e0a645cc8b05961ab428a819d0a9a46848a385530aa2126464f808d00c6114c1f98fc11b0e3f146c68d4f20c20e0c1608d15067a0d240e2910919b93f16031819d0a2a) (ReplayFast.packedGroup 6 0x79c0a690830d5a06940e7914d0aa2153424c8553240906960a683f303ce023403186ab034a45ac06487010e061c1440288070fee1ba439187970e7e10a41ad8d371a5240ec03b80790b560cf400481610c6e0f7406b8499028a057466a41a583ce0bbc0d29203056e34da0d2c2ef029a0fcc04680630d5603240d291c305aa45c41ed41a5811a018c06487050fee1cfc38188070e461c0440287570dd206743558d2f1a9234a403b85ab000a001c31781a5047e18e41b882ec85df079c6ae8d4523860b547e0414d83ce067435686af0d621aac1779147029a081c32683070dda073c8a68d871a92119431f8d8d0bc23062376c19d03ce0bbc8a3814d040e0c1c6ca83f3011a018c0648701100a1ea48bb8d8688530674046806322dd0c1e356914915f5053617780db08d205348a68fc521510536233846905de451c06d83f303ce067403186ad0cca1aac337830706fe0e0c1c2833d069212f4376814d056a2f945f3827315d905361f981e7011a018c06487050fee1e5c38a814d17ca360c21491a897cb35a424f8cce8ddb35546a78ccb075e422c24f871b0f3a0f72183c46701b60fcc0f3808d00c61aac5f2846705de451c0f3819d011a018c6a48d451a9e0ae41d7853a85df0fcc0f3819d0d5e1ac4177864d0dda0c1c0e78d87191e18fc6468d5c991f1ab46104c8d80c634c469585b5214d0c1e0f382ef0172079c17786ed060e0fcc0f386ed033a323486b8d36991b023469485b51b0d1bb66478d86860f1ac435981e70d56036c06a819907e60bbc3768283050e08241588289011a018c06487010e0a20143fb86e90f521e5c1838c8d08d640d46968db6991b0fcc21f84750c7e367a376c6650cda171435786b10c9a32346ab43079a6241b46b5820123e90bbe06d83f303ce018c355846905de03140e8914d1a8235a41bf8383070a0cf418391d11aa90c1e06d80d50d560a1c14181ff051241da177c46901b6079c0468063060e0e0c19e82ef1a8235a415b80c921f64292177c1e705de09a4376910b057a34c2376c2ef01b60c1c1c1833d06fe0e1423381e7011a018c06487050fee1cfc6ad842923b634f2214c08d00c6032438287f70f2e1c0c40387a1033a0ebc8e984290b56426413791c685df036c183837f070a119c06a83f303ce023403186ab1a4a0a1c141803103fe082414490a51ace0adc69e8d1d007a01dc37486ed100a1fdc3c9875b23a60bbc2d5911c9acf036c06c81e7011a018c6b1906d075e00f403b86e9100a1e4c36883dd002e126424f849b020e333c6b38caf02fe0562852c6ab01b603541f9837f070a3494141828900c6032438287f70e7e40dc695c0db07060cf406a90bd1a61349603186ab1a8a34bc15b80c91a524714380430788d20fcc04683071a82364416185b11a510c1e23380db01aa0fcc0f3808d00c61aac6958307050e08247e08d371aba349415b91b09f83079c04680630d5e1ac4355920301920f6c2d58d898ca218c2695c46701b60fcc0f3808d00c61aac5f2d16b01921c041ed88050b561ea4318863908e90c1e23381e7033a02340318d451a920ae406487032422201c24c849f0e46479466541e7860e079c5798da515e6113c22c91a11b652bce227845308a246846d041e783ce35f256ac4691b7914ee0648d2b0e05079e18382cb00de02340f3853b039e442483080ff229a037404980991b1632646938d8c8a7714ec888830705960e0c1a4833d06fe41840f39147033a1ab43558be51b0e471c31991cb060a23d4137883e8a77079c183808d00c62b548d180c90e0220143d4853b15e6362c8a3819d0d5a1aac6d891a11a9a0d6c57b8c9f8bc23682579d1131b5914ee0468063060e2b548d180c90a76362a56ac1e7060e451c0ce808d00c60fcc5798ad51b2a032438188070f42327c6a48d87214a46846c64c9f8e0a1fdc3cb8703100e1c8c1839147033a023403186ad193e154424c91a107ba459400991ba993f47746aa4ad587e60c1c1659147183a2b546c84c1d87e6018c35685510a9a12642a98fc095ab067403886ad0d5635548eb835b15aa36d2579c1e7060e451c0ce808d00c61ab43558af31b2a032438188070f4214ec6a48d87214a363404c8d888a77079c18382cb00de06743568c9f0e0e1fa43e48307228e06743568afb0a760d6c2ac8d0a95e7079c18382cb00de06743588c1d15e6344c07f80dd226f024c04c844895e714cc5794c1d860e0b2c0f386ab0c6e16ac3198639228e01bc0ce86ad183a327e07f88ff01b9307629983f3033a023403180710d5a1abc3558571183a327c68580c906b60f6c56ac89115aa10ec870c3c5082930763568559216623bc8cf41e783ce35d25f2c08d00c6351c16080c90e0a1fdc38a8cd3226e05a468841e7a1c20c1c165838306920cf41bf838506de4184884819d011a018c35683f317ca361c60e8d8308ca444416080c90e021c0c3828805100e1fdc39687a10f2e1c540a684990a96154c8528d1519ba05a40f350a5875e46920a6c3dd00260ebc0a68cdc983b0674332866f0a6612f485286ad17d12f962348d8321c20c1c1658383069211a4830836f2212451c0ce808d00c61ab43558be5230e03248e382731839471e3568afaa30f119c870830705960e0c1a4836f20c2442403187050fee1c548c38d1519ba05a4086849f0291)) (q (ReplayFast.packedGroup 6 0x323624f8bfa983b199433685c51b3a34722aac0db01b2035457986ad0cda19942aa8c8d214a40e40d480311839323603c8555191a2bb45799181210d323606d80d500f21b5c8c28465193e3232843c0ed089e036c06a80630d5a1aac8529039035200c40818111050e353469d8cdb1972023c19f8165210d42a622780790dae018c854808f01921c143fb8715217a178469e8cdd20ee32ea85ec06319ce330483b8d42a153113c06d80d500c601c46088d2f1996024419f80c9212e43da852c07919f542661f980ed089e036c06a80630dda304466e8cbb011e00ec0b2902a8aab199457985552072053406c86ad01aa06a4018866d01b630762dd8d2a829b036c35580d50d5a06a401882870222040c81c80790dae19c43328359183a11940a6908b83a6339c66e8c898bc2332a0a6d16701da113c03c86d700c632246ce808f01921c143fb8715029a018c2da8ce7198241de19f90f09913199433685c501da113c3768d3d1912337260ed0390ce219941ac866d0b8a036c35580d50d5a06a4018828722ce040c1f980ed089e01e436b806315da41b460e91bf011e032438088050dea1ea423a84730ab2471c13780a320ee184c651cd1b035a328a83bc6ad182d41b6332866d0b8a371c6a08ce50b6a322260ed16707e603b403c86d700c630746ce808f01921c0438288050fee1ea43cb847323d214d467391f91a8536766ab85b51a5d3076332866d0b8a459c07680631a3a023c60e4d1d9a5e332c644c33f15851556076844f00f21b5c0318d05058e32248a3909d222a11945768d0301921c043828707100a1fdc3f487a90f2e1f248f48554991301e468282c707e603b422786d70d5a19b433285c519da16d4644911508ca325c60b4c8980f2018c8aa90eb1911325e03c8d0519da16d4332866d0b8a0b1c076844f00c62bb46818929183b03243808705100a1fdc3d4879723cd2bce03c86b30d5a0b3c1778af319ee363c04a81a9004a044460e80791f9633dc35680950352044465a81652232018c227846708d236346c88d8b075e3472579caf31a4a1aac1678633192e47f2692c6b1226d325e186920095e72bcc03c86ad0cca19bc2348d9d192e33fc56a90391a4a337a6cec07908d22bb422780d505de0b3c0318c8d011e0afc0648701100a1ba46ce4c9780f211a42338af30d5a19943378c9719fa36d481c8cdd1a4b12f48de4c97992e451c03c846915da113c06c80d505de0b3c03186ad1a4a40e40d480310206044469585ab23a61bb43cc82bf0fd235546658cad0e2e40d624f91ac9a5719c4332835304a5349664b914700f211a4576844f05de0b3c67782bf0e15325e03c846915da119c22780d505de0b3c3568d251a7a304467e8db50586023c64b4d2580f211a4576844f01aa0b3c35686ab1a4a40e40d48031050e34ac15f8feb858634ba695c3af01220fcc17780630dda032438287f70f2e483c1ee4d2580f211a4576844f05de33b416185b10dd92bce17782cf00f21acc3568af319ee363c04a81a9004a044460e80791f9633dc35680950352044465a816522321b5c031844f08ce11a46c68d911a4a362a579c2ef059e01e435986ad1a562bcc67f8d2d812a06a40128111183b34b406e4af385de34ac03c86b30d5a2bcc60e8cfb012a06a490081111a5930761778d2b23f92bce35582cf05de34ac319863915e60afc047807900c6114c1f991fd183a2bb47e0c0c923361c02695c07908d22bb4233844f01aa2bcc15f808f059e018c35680c90e021c1440287f70dd21c546ce8d2b19fe2b5481c81a919be040c0888d9f893e46b465e4d9d80f2018c3568cfb207206a466d8111197235d601d8d6782ca01ca695c07900c61ab43858cfd1b6a40e40d48cdd0206044424f91ad1975325e81c81a919ba040c60cc33f23212bce16780790d661ab464b8c19228e35446778af3012a06a40888d2b240234b607c80ff038534ae03c8cef2072332c356809503520444656816500761b5c031846708d230446aa8c8d1a4b108468ec3f3093e01d466ac3dd191f41ac3744be780f21ab43558cf71a9202545f34c19a3fa325c167807901aa119c2348c19191a304457682c3191d325e07080ed23d9323e048844f059e01e403180c90e0a1fdc3cb870b19fe2b542d890392186337a646c0790d5a1aac67d8be71a99306603c86ad0d5633b45f38d2e982301e435686ab19fa353c5f3d0bf03512bb60e981d719ca40e4681470b81220fcc03186ab0dda03242d587010c62201431c91988ddb018c04886e323a510a669b8d870d5a19b433286ab0b8a362c2da8c10860f0e7c0d2407980f20bbe0768d7c83cf018c7f5407980f235f20d2d16122fd053664b8d4280f3079c35786b100f2113c2298d9d0ca205320cec35b067e29ba0a6c45308ae36c4355844f227e18ba03ccd7503ce0674356866d0cca1abc35881a50c9a01e41038d870b8a0f6c90c8d3080f3079c35786b1034a19340ce8079228e0c1c1ed8d8680f3079c35786b1034a19340a6819d011a018c8c080790192073c6c383db1ab901e68c086af0d6219341f986ad0e021c1440287f70dd21e5c39f853f0932154417783db238201b403c43db8c7e323a03cc49900c6350c8e0807700f2001c0b0823f067a0572177c6650cda17143568d31243235aa0d2c14d03ce1abc35886ab0e16) (q (ReplayFast.packedGroup 6 0x1c5e1c381de8da7327c356809503520444081903921d201e436b80630da6024406487050fee1c5436d87170bc247048d68cc08e2f018c65690351aa91b6e6448ce68da7018c6a78cdd197636d40478165093e322a30bcd631a8a17846b545558a7e0bd403c8717207215545768d2d029a34722aac2f50a7e460438b86ad012a06a408881030062199481c8ca521d219bc57985550aa2153425c856509e213d4894896f07e6458c6df8d3f0122483464645558a7e460417a8717012a40e465286ad035200c4081811115e643a403188e701921c143fb87150da614fc17a91810e2e40e447386ad012a06a408186710cca0d6465290e90aaa185c89082890db5239e3378665097a19b42e280911b6e33746da90ef093e239a36dc6650cda1714031906d206e16d458883711aa5185e6b1915f199e2f9404886da8aab1c5c04a9039194a1ab40d480310206044457990e900c6155460e8617011e433a579c6ab01b60a1c85447178cca19b42e280790d5e1ac46828cf119da16d43268cff0c7e316a385c09700f2018c35580db050e07fc820824115da429c1f98d1c8a7f0bd429f908315e614fc85290391a5a0bd429f8af3214a025481c8ca50d5a06a408891ef05aa040c90180632062154424c8d891a5e33246558d3d011e05940a487110e2e20143f486e90e0e0324228870aa0630bd429f8af3214a025481c8ca50d5a06a408891ef05aa480c0318d891a5e45a46648cab1a82023c0b29103211d362617a8af3214a025481c8ca50d5a06a408892031973336c6c48cb895e714fc17a90830a7e2bcc81c8d2d05ea3294356809503520444901910f05aa1554815cd3d19ba32ec6c4c33f02ca4142696c0790d5a199433781d303922bb466285510a9a34062b284b8994b03a407590bb239d15561d784590122480c356809503520444081903900c6032438087030e0a201440387f70dd21b5438a873f0aaa3294369ccc919561b4c8d64ca58d5a02540d48111020640e40318205002e00ec652833f2075155635680950352044481c8cad199615546974af38a7e0bd403c8cfd21060ebc22c82f500f233c415c80eb0d661ab433886650d5e33b488782d519de081457985510a9a34b468084ab09e21594661835919fe0e8c674833f07e60e1c53e4d2d8d5a15342a98551093201e403183f707ba47ec67f4af380f233b404882b915da4734681453f85ea01e403186ad0d56035406d844f08d20bbc576853f207206a40188111050e352c5798da119b632e4048803b02ca423a579c2f501b61aac06a86ad0a7e06a401882871a96044481c807908d22bb457985ab1a59352e8b5918d1a8934b684c8d511b663594047919295e71abc35886ab1b111d061778063195a332c6a8803b235d1c2e1778d3f19be32f42aac16519ad14fe03c846915da0bbc22780db19e233f467f8cfb05721c2a17ac0790dae018c35686ab15e60bd467b8fcb1b0e02540d491190066044465a81650a7e023c16085e11b1a10ec6c5844f08ca0bbc6c78d9107e60754815453f85ea2f9c1648d4885eb2bcc35686b10d56155417a9147059634ac64f80990876478490042f58aaa01e435686ab0a7e0bd404c843b19f600cc0d442f58a7e2bcc8c0855500f21b5c03186ad0ce219948528095207206a469583590206044416482f50aa212646758d2d0bc234f466e8cbb040a0cfc0b2814b0e2e1fa43a085af048934b681c8d4f1996074c6464ceb80c6339c6ab8d4303a60cfc82490bc85eb0b24356809503520444081903900f21b5c0318aed0c2e32346a68d3d19ba32ec102833f02ca29ec0a3826f0e2e26f43f482f50e822b243098244991b1ab404a81a90222040c81c80790dae018c048845d0bc234bc6568ccb02ca0cfc0a387170fd21c1c06480e901c2342c0d68c908c2f01e457686ad012a06a408881032072018c6ab8dc7217a023c81887170fd21c1c69680c88a7f2bcc8c0855500f2018c35686ab0a7e154424c8617013210ec01a80330752409c6828ced21c611841f1879b0f961d0c898807900c6432467746178aaa1ab429f855109321534579918100f21b5c332866f191a40e469584b9059213d4278856505de44a430b896f07e6458c2f08d508c2f44a481c80790dae018c6738d571a86346c19f8616991b43a403c80631a0a33b467e8c9f0b6a0ebc8a183e319d61e6c10087cb0e86090229fc66515e619b42e291810aaa01e403186ad0d562bb429f8099087600cc1d483b1204e33e468290e307da11841ef89290f2e1fdc38282ef019114fe3328af30cda17148c0855500f21b5c338866f21d214fc6a590391a560d6425e82c9183a023c83685e121de36d46468cdca0db1ab404a81a9020640e403c8aed19ce47046a1833f0db634b607480e1194514fe57990e900f22bb48c085550dae018c35686710cca03b46968095207206a46958359020604441648c1d20da023c06487050fee1e5c38a853f217a127c84f4d2d81da43a403c8d0519da33f42da86ec9a571acc3568d2c993f01e48d345558aaa327c06d80d915e6352c81c86ad01aa06a401891e31a55421e665912d1a15352e03c8cfe993f155468e8c9f1b49347606d80d500f21b5c35686ab1a96119467f8db30352178401882871aa1327e3328af30cda17142aa80790cde36fc67f8d3f1b7a16d481c8cdf097a) (ReplayFast.packedGroup 6 0x1e403186ab19da33c4061809720960b4c143828906fe0e0c0ff9084818701e467e826b0176031406386ab193e33bc16d837f07060e1419e81e7018618e43a186310f9616ac3cd8cff23a633ea135c0c704d60ba417782f58aaa081a177c0c704d60bbc17482d707060d2419e837f070a451c04c86ad20c211dc0d4861d1a56040c23390870582361a174c26b01321ab435582e9035200cc21d80db05e90ba61358273829a031c03c8ced19e20adc29f80b884d70bbc06382e905ae0e0c1a4837f228e1acc35786f70e16440413983a7035a1c4485a80c100f21b5c6578d45192635846b2803b02ca09ac1f9913a8e23333c15a8cca84e71ab438580950352040c063910107060cf41bf838500f21b5c03886b320c244a48979087038609cc13580b512811c2e063837f00f21b5c3558c9f19de0ad4139826b19e24184385863323960c1441d470b99fe33a466186650d5e19bc2348d03097a15c45778cfa8def031c17482d706fe01bc03186b30d5a1abc23b809503524404081861d074e07c406e844f0dee0324047809118211bde06382d707060cf403187050fee1c5437b913d028d1bde03c8b568c3b1ab404a81a90206031c88082d707060d2419e837f070a451c037806320c234ac894908701a2113c047905d0192329c01d905885d3031c338866505d2187481c8ca50da70d548ae461d81d603a40638079220a33a2174c0c70ce2199417482b3070611dc81c835488ef01e467a42e9818e0ba488b82f5a07243cc06342e9829a01e46788cfd19da0ba42288cfe85d301e467e8091018e018c064907f0e0a327c67787f705b61cfc8738382829b031c03c86710cca0b341c18acf06a9031e03c80630d5a1aac17a80c719ee35747e58095207206a465280310066040c088814d1b1a10ec6c580db089e119c2328be7050e36546c38d91011e075447380c8829b01e40638fcb19ee1ab404a81a9022232d40b282f5194a446436b8091029a34dc8a38d491a9617846c382e922da07546c883db88d2420a174c4591b1505360488079018e3f2c67b86ad012a06a40888cb502ca0bd4652911919ae1bac40386f7029a071c68981ad013e32620a6c2f5018e357403c8fcb19ee1ab404a81a9022232d40b28ca519ae1ba440287110e020adc048810300c603240a4844f08b612642a88d90818f0bd403c80630d5a0ba40a6806f228e352c2aa83db0176031c57684650aa24824696849907520ec481c84ab19e233ec6828d9b07ba33fc3c98fbf0e810f6e35586ad013201e403186650d5e1ac4337861d1b62358467d8d4d01d640e40d4808f006610ec2278465019236943268dad097a1c0431f83db100a2ffc3d4853508ed187635586ad0132018c332866f0da618740d48ca50066040c088843b089e119425e870b0e76239c064808f0116332c6aa8c91035a238a473c0630e021c1440287f70f521c543a08cdf1b3e36f23a0c3f322ed1cee0318d5719ce33046df808f00760594819470b80f21b5c6b48ccf17ca32bc6a28d65232a00ec0b2808f07e609bc89d89e9016a324a30ec07900c61ab46788cc3213a3414075846101921c043828709100a1fdc3e587a90f2e1fac30e920907520ec467c83ed07ba126424f85511a051b4e03c8063207233c484e8d0501d6118406487010e0a1c2440287f70f961ba43d487970fd61874904803307520ec467c803f07da472230ec0791a0a118467880eb0d5e1ac42328cff0c9a340c30e83da8aab119c841414d8d5a0ba403c8063029a02ec0638aed08ca15449048d2d09320ea41d89039095633e467d8d9b007e335403b414d85ea480c35682e9013201e40a68d6119f634ec07590390352044465c414d85ea0ba4901853f0d561ab404c86710cca19bc2aa903903520d64019843b029a119466f8d3f1b7a12f419f849f15511556901853f00f2018c6828cf119da438c23080eb2312155490483b119f20fb469490a7001a09022aac0791a0a11848718ced0d5a199433685c508ca1c2c67f8c9711e514fe03c806308ce470c90480330762409c67c8cf119f633b4677803f07da03ac03b86e9100a1cec88642e980f21b5c29f82e9228e327c81c908b0aaa368429f82e9228e327c35680950352044417a8ca52072459c03180910da643a406446d380f21b5c8a386db00c61c0440286e90da617846ba8cac8da71c0440286e900c635d466042e98aaa1ac4852903905d2074c0e48cc5035a1122174c2f50a7e15548c090a50d5a02540d48111194a40e4815853f23020bd42aa90a50da60ba422e8d8685d3448404886ad012a06a40888103194a40e403180c90e021c1440287f70dd21c5485e874105d245a46648d6719550ba6048806301921c143fb873f0e0220143ab86f5051201e436b82e90c264104121800704020cfc0508cc70542321a3a0c063199e32bc83b8d308da71ab404a81a90222040c81c8c8d19d5155629f82f500f21b5c2aa9147193e40e465286172116327c35680950352044481c916721d2018c36987411a9e337465d808f007605940648701100a1ba48b180748e831ab404a81a9020640e48b380790dae018c332866f01221b6c06487050fee1c543a085510a9a126425c8565225205223a0d16700c602440648701100a1cb437480790dae40e436d86ad012a06a40888d1d0e82349c2f08c851946))))) (q (q (q (ReplayFast.packedGroup 6 0x76e02786b32041031e35986af0742030c81c86710cca0d640638d790cda19c410a81a500d640e41ed81990dae02543588091083e10846a38cd303a611ac22484450362013469a820520761d0c3e587090dbe1ec42388161010e0f941e280370206005c0ed8ca7008e341a0edc1db1af911c638487190192051c0828ca701e232f2235c33f1a690f6e0328067199105360cc86d72072025403c8c6f18f631ac6338067058602440e4833f029a320c22e85e118e244848a19155051231b463280e3008602820a6c09100ce01e435582cf18fa053422880c90e0a1fdc39f83db048a07fc102828718e10f6e03c85b118f1030e67a8d6f0186451c35986af0d6211ac238835b0852095c1548d7908ee19441ed85131b0e47cc6be45138d56185c6b58d650c762c4a23bc35b0d5a356c6c18519137e0a2c6914471a372030a235c0c304b210a603c8c74834703d435986ad0cca1abc358866f088a06f40d18085081e04fc2b9810f0851068e35981bd0d5a1994357866f010e42dc0c584b9034510a625c854a818733d40618d6e85d30b5431b40c39af2030c28b82e8860f314417ac5c918b50906033824084f301ac13c42ef8c8211d2174c6b30ce219943578351060d09e627a84f1010d09ae22880c901e603c4686420781ea01ac35986650d6219bc0de90b7088a043c0be840f2101068e2b9854a833b13fc2b940c3818645540cdc6b10891028687680a0818719b433286ab018606748d381cf1b1a34dc6a48d870bc217146c584290b6a066c586419d833a33dc8ff8aec833b47fc8a640c39ade19940ce866d0b8a068c8d3867101860d641ad82071a7a33746db90ef067e29d2103c1a3033a469c338866501860d641ad86ad0d56145c57b8a6f0bc2350c19f8cdb19ce1b6c2da8808834706748d386710cca030c1ac8d491a9e34bc665833f0d5a19b43328d4d0b8a367428b8aac833b19c433280c306b2067467b8cfd19da330c19f86ad0cca19bc8ff8cfb097a340c24f85131541067606181a30ce219941ac80c7213a47fc0ce8d6f0cde19948ff84bd23fa0d6c10391c7236a09ac69e8da11b6a0cfc24f8a6c84d719bc33284bd0d6246d428c8d411b5a0cfc536849d1b861124222804d1fa1081e22790cb238e46d4103810d1a7a36846da82791831081e2278519236a346456a810d01e241920cec6710cca0d6403c86ad18de319c63b8c810339068e338866506b235246a78d2f19960cfc66586ad0cca19bc8ff8d4d097a355424f85191541030e84e8d470186469c0d1820701fa01b4338866d0cca1abc35886ab0b8a09ac0c082ef093211ac0fe8553216e0f941a8864702ae040c174835b05ea3632174d0e921960ba40cf87250e461fdc40387970f56485c238863b1b6111ae0c080fd00da19c4332835102ae00ac139c2f701b909ae35686af04d636346c58c9b0a3209cc6c8426b8cca19b42e2835b04d634f46d08db70b6a2c4221dc2f901b909ae35686af04d609ce2a68551095615ca135c35b0d562c541398dc68347030c6a381a3040e0bbc0c080d108d615140fe830b1af2199433685c50d5609ac17acd371b1e361c2d785e10c763152135c6ab06b62c546c341a39a8e030c22780c7213a432c0d18d3d1b4209e48fb8db68347030c84e8d47040e432c22780d1018e068c69b8d8b04d6361c1d785b501921c143fb879707be0f9485b41a3a196113c35686ab06b60ba428b8af70bc2346c07880c90e06201c39181a285d336646d2420780f219b433286ab18de31dc63d8c8306b617842e291eb18f1030e8fe80c301fe0b3c03c866d0cca1aac3378469040e31a417784b305ea0ba2103c4691af2081c6c142e9830207f427890b6840f113c06180ff059e351c84e866d0cca1aac28c8207100e1f14174818105de126429c855303fa0bd618585c10c610bbe0c0806d24250ba628c80790d5a425463b42078a32113c3d082072306362a103c44f040d030e167806d018e01e41748c6919fe33a407e80f10186349406e42e9a3fa351c0638469018609ac13c82731a3203c456a42799b6603c468a427386b61ab428c8afa84d7363c0788d12840f1e843a487230a3209e20a6c07918d603c463e40c7818e0afc15e8d36818f3fac6a440c3a19611a4227909d0192030c063814d19ea113c86580c90e0a1fdc39f8469040e34dc8868d8a840f0cf48ec81a4829b113c86580c90e0a1fdc39f80d5059e05343d28cec829b113c86580c90e0a1fdc39f84690ce219941a8903b1a6e34f46a085190349031e16786ab061644fc31840c38e0e1fa43e48703100e1c8c2278d491a9e33bc6a88d551a1614642ac85390932479203cc0c704d6030c16b837f07060e1419e834900f2053483090a305d21194695414d80f2030c17a80c680f3031c0a690b50186031c03c8207029a025416b806f06fe1abc3598383074e07c406e8469069209ac66781d51ad101e60a680c701860b5c1c18349067a0dfc1c2914720c234ac03c82e908d2361a0a6c0c701860b5c1c18349228e09ac85190ab193e41841ed40c3818e1ab435580c30132053481c81a9006610ec06d90f2829b09cc061c0c3029a031c17780b880f309ac03c86d721fa178487f42ef818e40e416d90f285d31ab404a81a9020640e413582e9225a075468c42e9998a072c67240c3829a09ac05d80c5018e) (ReplayFast.packedGroup 6 0x16242f94cb5991e01d2657c547195b120c2914cab8c1e112a654c0d1019e1fc4653c5890c65329627f856c9947074c19f8146993f120c2a0852295ef17fc57b4c9b872607f264cc0b5037d325e31a8af30c650e962c883a4992718046344c8d80b6098a644c2cd0621321e04782bf22a132161b5833287330e6c1cc86c09907199c3524c8186360cca63fc4550ef931f601c809e98f700e41ff87cb00e931e616783110c8b181c32286c098ef18042fc4c75a0160e22638c5830b4131be03680dc98db15dc2cd4c6b86b6073c0cf474b8c0e1b0213bc20304ee1d2c10f4c698c6a18cc633c5890bf131962b08472983b0eac1ee4c198c460372608c10f02bd2f9e0f0809f0e5f43d43974be58fce0f4a5abc241002a0f7a58ac4690fe12c4e1a683470cf12c3616d8fd695ef160c2fc4af38b121702577c5fd0bf12bb6204856122f22b5686281e0959f1f2c0394aa1862e0d7253ad12513e20d72537c3d30c161122536c3290ec61e0c1c449e98ac207824dfc1491fbe005a4a0c5290aa123ce067837e8fff04343ff48e79fda0902471c77d20bd20ee09a8223006d202e249812e901312ac0ae48078bf2160c2c88238900b0cf41bd47ff8a5a06823fbc20d04711fd667180768fc703ac20487e28fe30b6c31a47ef80620562155c3ab07bd0a9e15586bf054d1fb630086c08fd716c41f047e98796182c7fb85a08e870b6c06e46598e8619623dfcce322f114fe14682b5011e1efc003853e8fcf0ed41d986788fc718fc22b84748fbb1b0c7e647db8c161f661e584448e971ce43a547d3856e1f46072804305221efa3e6c05b027d1f2e37590f5013d0d5e0ac869906a10d3e1a7866b06ad1f2612187c1a1a20f7a1edc06307b514fe15a853e8f7f022c85740a1811602823dec06720811ede0338d528ddb116437641e7856e079a3d9c069214d09d604782748f6303b48f847a788aa42ca3d2c08b22751e860798fd488d7071c235479f838e46aa3cbc1c722e51e4e22991d48f23022c8ef478d857a36ea3c4c67b1f9d01de031807680e7018c039407580c601d20cfc08d033d08fe033823e814b022c0524277811e09da0d0c08d03410f7e03483de813b022c04e4425812210921eec06907b90f8e03483e287c301a41f0424580ce0912121c067048505260328148829701940a5414780ca051a211c0910845027e045809e8147022c05141a98cf606a23b8c7ff0ee11e1e3ff87d08db31fdc36c477f8fee1efa39cc7f70e711c3e3fb870e8efb20148c746d1900a1b423bdc8050fcd1dae402879e8eab1e243c347538f121dea3a4c7890ed51d1e3c487548e871f343de47418f9a1eda39fc7ef0fc51cee3f787d28dbb202c36e473390161f72392c77f0fd91c8e3bf87da8e431dfc3d947198efe1e4238ac7cb0fd51c463e587d88e171fa43e047098fd21cca36ac8070da91c1e403878c8cb31fd432c46dd8fe2196200bc6dd002d1b6636c80168dab1b5400b46d18da2005a210c0e900c61082382c06721a51c0e086806520f51c0604b8ffc8def025c7fa46a98cf61aa236fc67b1fa5168e33e85a2866f19fc19b43398cfe0ce22fac6ab0be9094e0378252850f025c143427f812e09fa140c09705010a0e04b82828db7025c7d84285812e0a12292c6ad0a4917e635585f88a4f1ab429345298d5a14a2291c6ad0a450576036815c82bf01b40af408780d6021a0adc06d02b5056603681588b4319f42d045a98cfa16a22d2c67d0b49169e33e85a68bef1aac2fb45fb8d5617ea2f9c6ab0be50cd633f8334867719fc19d43338cfe0cca352c67b0d491a9e33d86a68a571ab429546d3883a0532359c68f201d1a8e0298fd08cdf01bc7d3465d80f231fa30ec07918f5185e03c8c708aab01e463b453f8e8e09da289c60b0d8111c6087813e88434504039441f80da05ec82b43db8ac210248c543a58b1e00da1cec10f02af01b40ab4377852e09ae3b382078fde1d4a0edc6c90ca106a627b86910d4506962a6854f090614a20d1c2c300ce073c1bb903b0e7e1fdc3be419b874a1ae41ce414d818619c4332814d20721b4a0a6c0c3059a0e0c21480c320c21acc0df80c30cca19c41aa902f20c21acc32e804d040e096c19981a281931dfc3d340c7900a1c82061cd790186066c6b780c3018e10a404881990ce2199481c83530dae1abc359839f034a107c064914704ae352c0a68d4b1ab634440e9806501de0e1c8499036829b024481c90a108e1032606186710cca40e41a986af018e1acc1cf8429019240e40cc86d7240605341ed81a5083e076c03580950d66197435686710cda1ac40d48031020604440e1833501ea02d411c85a10796021c0b08cd303a6051c84b826a81931abc35983a3207219c433283590122066436b81a5083e108481c83db240611c404a86ad0352040c08880c91a12341c653833f0402011c11f8477802e41c43a140c98d5a02540d4811103a6480c81c83db08ee03bc1c380c9206e1c04144880522421cb40ef816319520a2c656447787b634c46578d1f22be080482a846a88e340e46628ccf198e07240778387206e0a241459121199509ae048826b019235940778d1688d704140b18146818f01e4063825918e9031e06180c7033706b40cd414d88d6334a063cd6f0186025435580c70592447c14340c78186053412d80fd018d)) (q (ReplayFast.packedGroup 6 0x183c05a844ca0b30ebc2115057819a05840fe903a997700540038cbaa0ab18142d0503b80da01ac81d50518a6222ea827c6e920d60f72660ccc1013d208634988ee88df2084237882894db0c545364ca78b82329c2e150499c1a05ac6e8503ba06e40ec6e4806d00d641060b18dd0a07701b481b806b1bc540e6012801906d604fa81bd03702d205bc72d50379cc205947454d899b12068281ac1691dc1353e1b68d4ea0671d8c195503180da01ac74f8e0702d23b622d3c5a7066540be037806d06360d52815c06f204316042e050158dde1e641f983dd001201d22f8c5ef0be216ea807c2b70f791ece3d98240a01b0eac1f483dc9f8b08046c6c2c504811fd623987f50f591d3602680f5010d1ca631585890b75147616b8fc484eb1474812419f86b60a3413a819f000a00446c642758e521c9c3a686fb04ea001c04e4d8d856a36323c6c4850c9f0ee433c417b82f60562122c2bd0489192e32586b70c9d1c962168cae85cb16d404885e1040a1ef4120878d0e8a0b94392861aa00713c42b54ffd815611227fdc7330ec13fd634c86789fcf1b347f34ec78d56361c16d86309c9310d42254d2f8b021682633c699096529be35b842f089124261b6860f016a0ab21e7c3c7079e00da47fc099012e319a472cf611c220fb47b448df9bd23c3c1f68f1091a33c1478985e11e35233e34788ee912734bc3ea488d84560cea23dc47b111a3ec4449488d8a62223223dcfb108f5233604c8093005e006c5378446903f03540698099012e199c3478fe888f711ec40f89090a62237a43ac2911c91207e43a8dbd119a207c46848cd90ea36f4298852d119d21d643a88e50a62233243ac8750a6623fc486c099012a149a43ac87506ce1264363883501aa034c1c1854f074207b44864e9b8d1e1a92486c097012a3b1c7ab835b1062051474d48ff91fe14d44864fed875e418a477c6c70d4921d67d8887488f711ec4774feb83f20e9a7dcc0990126180422448ef9f62234443c881f8a5e23ba38ac6050d8111ee38a8099012a3b2c298852d103e233c7dc8dbd0a4e14a43fc88cd0a6611ec3b28ffa9d97024c04a8eca9fd317e42fd85fd0c693f5e11985a29fab137c09590189fa7181c89b4fd1845e0a9a7e7c093012a07027d8c367012602547d84fcb8d2a12e243cc0d5013202546de854f0a4d21d643c87158a6221d230fc61f0e2a3fa27dfc30f22493ec60fa81be9f531a348014fa784de0d842f18eab8e7e1de265ec45919793a1e12d83a69a3319fc68c4dbd81320254423c4830a5120d6451802b02ae050404980951b7a211c7558fa7106a1ae47434fa78056055c0698093012a0dec765c36703da06fa41ac83506ce07b41d04eab8126025435f8e879d0e06fa41ac099018620d4457c67f202920d604c80c31d5620d41b688ab1d9635b436048ab812602540f781be906b3aac7d488351156135c7d388ae906b1a1c18c8093012e02541b88dbf1e56393c1a181d90ede1dc40dd87630f0a048c1c4832b051a20d27d4c87509ae21e47d3c1ef0ae53b2e76584d711560dc443a4ecb915e0dc443c4eab812e02547628f3106b63d526dfc68706320dc480648478056055c6de88a302be034c75586bf0d720db41b3836b06f60264049801b012e36fc44188b5108e0dc47958e4f04de0a3c49888071df53aae04980951b8e3a1e20f81c09b8f024c04a81be9b7f1a443dc4dbd812602540bf8183037536ee82781469b6f084410986789b6b15942a74db38586075c8724db182760cea21ec43d0d8136b6164829b1b4b082413f4da1859a0e4c1bd4d9f8f061e143b187fd1f51367602880869b37175c2e98b92971717342e885c91715307e2978c1e9b3301b425a459b8af2166a6cacce51f55358e3488d62996b32d41ee4d9188a60fcc64783e09b1f14642114d8d851a027488d91329b171f2c03b4d898e4e360e37d809e9af30734086819e9ac713cc6b14d758c161682405c049101535be30085f49ad703ac0394d698daa1baa6b3c0cf06f5322e0328c8a9acb017c01b4d638d8a1ee26b0c0fb031a021a6aec58b0d2e19e26adc0d1019e18ca6abc4610b5a0f7a6aac11702bd354e18d836b0669354618787849a9f02d40e14d4d88d212ea6a5c5010d51352609c83349a8b08ac1994d438d8e1b026a0c4830a491d2e33d86c30e9534fe2fe86c09a7b11a431a4d3b816a0ac269bc6c30d81195632a859a9a631ee433385a29a5f1d2419445a78cea169a696c699097934ae34c83529a530d8c119833a9a4f03fc692cfd90ad5348e36486c09a3f02140cb4d1d8d9215ca68dc3cb082134661b186c09a2f0d8c19a4d15886a14a2689c1ef0ad934463bb830f140d34362c185f29a1707d41d04d09886a148a683c587006d340e35f86b90c8d33fe042841a99f31b2c18583a699ef0b4c1bf4cf58e0e1eaa678c7fb0d4133ae33e85128ca7194c1954ce98b0e161401b46538ca61a82673c6a119cb43341c54cdf83e6037266ec2e30529336e3a3829699af0c5c1b04cd584120a02669c091011e332a667c2fd073d332e2bc85e499930b4c1c14cc780ce1e6c86e904721ca0034120445d812211743be4cc5812603dc06e4cc3998a07346614cc5998a3a0c0ea8eca998b074c0e781d71d0d330e0e881cf1d55330687a8794997b0ebc1fc8cbb87be323e64780769973) (q (ReplayFast.packedGroup 6 0x14c445d51e984660ce28f3c57b0c26178a8f2c5c10b7609343194a2b8bb228aa8f1ca290bb229428f0c4e5099613844b34dc7819607f46e351df81a215228eec1bd038203dc0fe51db85c60e228ecc2c90501475e11a85a4a3ab04bc82681e0a2571a5c12785810b7934de3028d36a23f1a5c8954d2f8c1634ba603d11f0ea12ece60385310a5a2eca603cc07177d474e17191d1843629b28e7c157097947363088648a39709642df51c98d2e163433c51c7810e099a8e2c3152031470e2c382250b450856124858d04294706233864aa37f18148c650098d964022549ca930a5a2a528dec64b0b7e096420c519985ba46625dbcbb70a5a2f0a8ddcbaf0a5a2eea59fc52f167d051e0338146980f14bc2988c06a3730c543f98cf0981714c42978c0a948b14bc2988a44a36b14bc2988c0ca36312fc20c51af8cb6197c2dd51ad8e221e6a36ec47d0db946ae185864a9a0f16a42d183d11a0d46a6185839ea297452c328515ba2b619428d3c69706a946962c091a38d2e460a8d0c5311871467e10d9017a02e3eaa8cdc6c3232546660ec838ca32b136c7d5443b861a10ea8c9c6930d4946462df82590829463e10d864f862a0ca21dbc3b70c9d46363618646a317085c8415189898a135c5f5432f84360cba8c3c46701b946161828650a307093c2e051818772164a8bfc4670c9945ce34a85baa2e310440298418a2df119c31b48bfa0c622fa80bc315202d45ae503832b062a29ca888c3652221170e2e186a0a2d30d946a14d9586e23652460d0631181459e0188033050e036c90351658332335a8b1c033004204fa8b0c0312049457e1e5905ca2ab19ec36286c0a2a3121401b5145a28a1a828a7c6c90ad5453618082b0a26344c452951498772481a8a3c6950965450e10982090b4545062438036a27f13d42594b8189ae136c5c0513d89ae136c5c1513b8ce6199c2594d2f879634ba899c4670c6544c62968a48a25f1604894510385fa440a894c68f0b75447e187832ea1ef136487b511d899613845af45c38b861fea88dc4870cf134b624381551a5935466a8838c9f8303cc7e051198a5e300a69bc67b1a6d445e3648570a22b196c3604d438cf6350a4f8ccd713e24492889c61317ad444617e82b0a21f0f342265085a10a3eaa886c3cb0829442e1e8844ca21317446124b8d89aa135c5c65105845e168a881c22f056143fe73a8e610ab239e287ec193081e063a45dd06311750b460428190841f083c1688286a1f7135426b84c116e543de26a84c112cd43ce2658970a1e30bfc15850ef89aa135c51747f581da1fd2172c2b505c9067e15c819e907708c441d4c87839e321a576c0ed15d90f6e07683daa0fb03bc83e46d981c61b6280ac0ed202936ce0338db2884f03a42134d9181da364229fc0e50a7d1bb607686ec83cf03ac0f350cd8d0a4332865c0932195326e07f8c9aa17f010c83e50a780ce429a702c3f91c0910161fc84049b3717246cd50a581ce027a6a4c2cd11f93416303865098f7039c63d47a781e21e9a3d2c0390f4933f622890be99f70dac6a44cef80824292235c06508d533b607087908f131b143c445c5811a024467e8cfb011e33bc8a38ced2386341433686650b8900a635580d700da00a435680d9240e01bc87980c29a1b17fc68650eb8272354a380c5ed0e011b6e16886daa1d3015c11c50e7a1ae2252871c5b50f65435e046808f19ad336e23482d501b917162da85c51251217e10d829690b7334c10d8cdb0fc9214e42d88530c0e217c30585d510b9216e35b860710be216c431860b0ba6217242dc78910b614c442b50d3803a00cc1e950d18cea1702867c5830bfe168a65dc67706a91ece65d87b2848b081412250cd898a11f425150778d121a1462e4fef8baa173c2ec8c46972b2e5c3098b9a971741dc7f74b898b8e17542e98b9484eb2e345c58b88823f047c13a50cb80d603d458650c984020b0c11f50c38b1a00da85fc3ad084542f602583fd0b320f0a85dc4650a3e1532847c6010b1e10cc2f94d6b86da1b248474631807635aa317c62f01b618c285bce6b1b92096c732500d857203cc320914e99eb0fec02280e708a60eac67a900d0f2a437438387ad078213642394cf587f6011407384c7099a0f0467a8472a16b131c26684d3178536362da8d8c8e7b198432d84bc8db301045f3423d8e7a09020a3c041011604140e390a501c61be437a90ad0db21df411e8146a167075424f8148a15f0b8c1c650ab83721b02210c1c7084142a628f844880e7071c0748072a14f023c10286d4a14b038c04f4cc78c0e168a00ac5b1056e03bc66383e3001e005480750a39c0a381a850c06f15ab1a542e0407382d22b54039509f8c0a34ba84ec7b5092d42661378f80a12f1a14350440d81ae1b341c04405880a10347c85093840a1ef2847c6090d81421e8438e22a0c7423c8499062a12b009400c867f027d1b4e369861ca12701ac1f88e0aa11f102c836508b8052006430583d29c0b0fac702508787d6386a831cf6500d6418a842c7fb0ec6401a005c79921ba3f7c872800b0291420e2c085a2a10301bc0358262a0ff19cc33384b88b871d8c19745bf8b86199c2df4eb1838e3ac283dc039211d41de20683f91ecd41c620283f91eb541b61fc8f64a0cb0fc4831c40b1c0d3d0e796828d1e85417e21a85f2a0bb) (ReplayFast.packedGroup 6 0x98a972c4f520fd4b8e83986ea8b7316e433c52e186ce07d40e14caf995e0372462d06311892c8e5b6852f16f52a3603f81008b0f2a3459142278b0e089c2d152df8c4218a414352dd819e07f296bc1c3037e04443e652bf80ba04fa914d2bf16b941de24283ba9fcf1a649144fbba0ee3f9a11bc2371f754a3e1b581c3037e04d496b504186363572149c26f05252c7e94784c509b62c7a6a0c5411a8140de81b8de3208237227fdcffb0bc54b6e14583888adf13d42a0856ea5b318842fa511b8d2a446a96bc095006d4b5647981fc9deb1ae40e14061826e018243acf2710ea3bd28b0d16104fd4b4e7988f47051a395256bc09915ad4b46356922f1fe94b3e09c81fc93730dac09a81a70381179650d8a6314ca26e42bd826f0bc94a360d3928ca59b0b241414ff589063fd2965c2c9059e17d2964c2c904fd398e02f85a09cbb01148524dcb822e055a570cdcb10312b5e1d8803695a72b4c56b84db15c12b4e26b8ad29baf0b6c1c14dcb9bae398c6e581691cb93a4e08281489bcb0c141584dd79bca375c0b78e929bcb058c0b28de4a58f0b4c1435209a412030a54ac15906a92a3654a84e115193eee1b58fbaa58b0dac33a907f19f60cd409a8156948b291429452c3835a06c40cb52c185b618da957d2af14194afe58d837115954af681281bc9a1b160c3028d0d0bf2082495452bb86363fd295bc43108890d5e1ab834e8f2f3a947068f471e2e1e5c76f4a8d95022a1c26b8a8c9f773eec94892b6a5731a5c9178678a56f04d419a52b5807601d290cc531170d1cce39985e2958b0dc41378ac495a7138456951b5a43246d2959c3552563046c33c52af98c209bc58d52ad8d32446a955c5a30cea0cca954c5f90c4a09fa19cc5a30cea16142c38339139b04d401b49cb939a135c4e55291863a0c7c01b522f864248ba4e9c06f01ae4a4226ac9d313ee13544f152a7a54a4092256c4ad094e19e2952c151031d48be1918036a3ef18dc32551f38d92348c3249023018525a64b4896509ca2d824b4c4df09ae25a2576c17515d92f0e8fb91f3245e2f0a376cf711eda3c5c7aa8f671c1a3de476282c50b6a073c37652a1a04a07028fad2a121ef43dc8fa52a395d6449451f50ef816a11225a3c13906752cae33b8350964743bc54e4a35946a2cac59c84d5168d28d651a84db09ae2c8a950cba117c6135462050f789b6135c5c3495f86e2257a266d0f709994a7e3499296a53b044c08a8678a53706fc94cc0d103f94a5e1918350a52b07ac06e4189837e06240e04a71862e0c54538529383fa06ea882c5830c064412948c06d06fe0d3a946c48b0a493f9e3418bfa94a728f42988a5297fb180c3558fe696e714bc61044dd89a625e2261d28d098613742638b7293af2f7c4d684c717f925c626d84e712e125164eb84c509be25124ebc9d709a6250a947cb1d099e2cba946cbab12f613445b544c392da130c4c349e793c6279c263894aa517055c25c528987da05e2943c68517fd4a163438ac8a50735540de52818b92174c52f527f84ca367412f4c598b96316293ec1451d4949ee2788410a4f31a5c2de5277a4ba0cca93ac4ff1a3949ce27885728837021427f841aa4e31a3c3dcc6c509fa1ee2937c6c509fa15ca936c0d10aa149ae36285010f7149a62728974a4cf132c5d242fb8d960bec1d35265887e0702931c6950cf2430e2c590c2a42316349085261898a2fc28e4d1c9006d2ec62988bb0a4bf181c80451a98d9646a2449c8930b350dde18a8376a4bb088c1188036a4b71a5c12792598b16170280fc699203d495e303844ca4ab12146ae5253985614c45e65251a24e11ca927c1b1088d46e634391b8a49b0c34325497f89be13144bf524b980614bc5dd4c2f919e30ba924cc090a5e2f028dad1b5178927ae4f5852f13b5491e05881c2a427484c61f5245a31e2782921c31502560caa920c531179d48fe2988bdca47b14c451f523b8246085c19c523989ee1a9a4ecc52d0a6227621bbc21b06ed301e2bc85e2852f086c6038296975f14c45d74bb58a622ed291bc01f006204fa5d7c52d175d48d6328923384b61052913c1bd037e489602a813e899b48945af84cd12c92dbe9138b6f098e25a2918c0d10a9d48be2718b6aa45b11a42a4522b84661692914c4850cf1489e26184dd12fd489626484e312e1488e09e8237067148863528fcd0d22141a90fc40f04c5487602c81c0a4370f3c2d052198a5a485e2988bb8a42b19a429452138c2630d2908c2490b81483e2e0920d84ae105a905c6970b8148163029082a40718142d451fd8e4e005a8fdc2350b5147de8fb91f29817135c26d84df12d10dde1bb8328955714bc2988aaa976f302c5db51f987961682885c0b1221547de26c84dd170947d65e284e116d925f65e284e512f943be55b84d515192cc618a8687068128d68fa8b30945f28d45178a5309aa28f251aca3521de13845124a359452136c51a51f589c22c7254aca9509b62a1a8f9c99712da13544bd51f1885a1112522c4650a9d28ce8fa8a450a5a28ca88ed063103143ee8f990fb223a47c25dac52d176947868f990fb23c225ec85a8baaa3e747e48fb91f2a3f32e8c5e184cf16c147de26284db16dd47d65228a34a3e72e142618beea3e32eac2648b6aa3df1a1c3418ac2a3db2634297897aa3d705641a748bf917e)))) (q (q (ReplayFast.packedGroup 6 0x4d6694e8036a6af08bc30685a2a5274a4c01b4bbf88d22efa9aac44321554d4e01c91b29d2b07340e281d11d294d462ac81e4a69f0e1c15c87d0a69b1afc0df534b8d5a1b028eac105038e47529a4d2090762030a9a3c469266943562c490d4a2ef115c8bb53458c1616a29a1c62119714d067a785b11e194cfe1618242a67b10c41dd4b2b8cd22caa99dc6952422496401b50e388c2438a99cc0e100ed3e560e480f1236d3c8616a82868ee73e041b887729e3f3e5478f85ad1e413e562d885af1f291cbe0718cef0e5e07a299bc363074d4cd616d8632a09341240ba81691d494cce0868148a66304340d0532f86ce06fa996cdb704fd4cae6db86f69d07072474147b38b621eca994c3af08b20f7a993c03900e90d7e18c835e847b0af411e5325806a00cc19287e68a7f178429f5323856a0bb2990c053010e103c2b947198e321bfa98fc6930d4d4c761b6860322a927a607889e8a637045c0ac5319809e04fa98bc0fb03f9429e6128bc709ae311a632c3ef18c908f6853823ca62b043c0ad5033825640ca989c1ed06ce33e2988d259245e407a987c45108e94c3602f8238a617189c2de52398d2248e2984c233260e0ccc35f86b91906168a983c66b0cea1a9435b85a293b74a4401b813306690c0e0428302928f08cc2c083330d7e168a4a1c9db128e135c4a149e793c627dc26c894a93b7139426f89da928b25144f350418cfe41023e2c539034241cc3e253058d5618046a1530386c63202980c23b04bd4bfe1b192fd8466320297dc24f04bd4be6337825e8433086489252f79fb612ca97ac05f15ad2d0e5a18531166545de0799176a367018c8d952e383424b8c03a52f388b20ebc1ee4213850609fc10985f287230e5c1c886c0a5cf0eac1f48493078149ae9358782a5b33c5c19f8f54a55703ac03b529b8d0a406a240c1050902128281ac88506e2227a707cea7206a383a3e0c46104021f02935c775062e0d7a932c90b0a622382862c0e903be431403a522380d61052903c531121547e634c902ea3eb160c2ff91f8a3e301bc03691d78cea199c1aa51c7807a1fd28b7c4530fe935a66b48076a2b70c641b88340a29b1a5c817514980de16fa864cdb7050d11de10084772191440e1b29102a0fb010483e501582c6405286ac5fd25b132ae05a8caa968f0dac5a350bf86c633e284fc36b244541163669044a10f039485f4e498c023922113c60d044d05ee087817aa0cf1a4c935400b80ca002a3e0c5b50f82363280ac1c71d2532d61ff803f00e91e7e0b4901507e63f7c3cf8013000a32d2815c0510f0135466a88a06860713e420c42f386060bcc06e4fd7809e021a6a2c3691a8934962d091c3079d33c63428cf0977f0b3c47e4b81a2b6191a5b3c5811fad2b8619183210d2e40ac2c0925b079e475c9174a8d97022d9c2708bbe8fa739dc70681651d491b4e7a38f011caa1f4c78b42f98c0a0be41b5823325550be630282f906da02d4117914c85f30be454688c50da52a3630286c92296191c84f85a1088a160c8b746d38c0a0be47e986c90ca20c34546914b0c8e19f4975910b23860f2401b8ae10a1603742a286271a5a1b4c8e34ae18c0a1b24328830d03de3f6488b4a8d8d923492369c6c90ca20c348a586471fa603742a284670ae211240dc86d2917f024c04c844a85f322fc975910b0a1e0be4012806b00da033409f81fd117623048318c0b15c10be645f92eb221618148e1859505f2168433985850b060a148da8a8d20ce00dc94691f10a9d419e04a80990a512a362878dbd20fe00dc0878155022e040c1be91f51ebe3cc47b38ec51cee3d541d583eb18d601241e187190e551016202908685f322fc28792eb221618148e183c9151a419c33985830b0216748e382f9251a069c294842d0a9e0d660aa907e85f3471c3338673151a143c86a82f906b2152c87d81030a1e4bca1acc43f2292481c94d42f98cce19d408b926506b223cc1bf808705f209828e3d2e7019e0be48e350d5a1aa4b9c0aa84b8a5cf094c973830d04bd419e30291c322164bac45f83c9151a46d424581a70a5210d414286052386442c97583c9151a122c0d38529085a10fc9468103005619f483392d10a9d419e287837d23ea3dc47628f311caa3d9c7aa8453011a073c63582bf01ce01a483352f182aa0d52715cf9d07f238aa243c48709714ab622d851920b14a4e91792ac951b00dc95f80950126032c94948bf917e442c30291c3151a1684339866d0cea16148da92f1006e3f7404a8099034a2432546d10b0c0a470c1e48a8d0ce619d48da92f115ae00dc04a8528a5e304c494681a7024214a40a8842d0a9d4a960a78354a4cb0d4c125837e951b181489b8a8c9a1b0be4314864a951b442c30291c3079200dc2d18d0d24ca1ae4952848b034e14a421f842d22962a32952c103240e4a9428290fb0a964bc4979cf771eda3b1422d81d10a32068439580c908460ebc7b352f18262045c0d78192a54b481c35c8131089206e4328825b25494bbe0d98448a40f481c2338d02a4cb442c30291c3079200dc09891b50916069c9328528a21718148854d0d8c0a160c2d085a31a1a10fc21792ed118a2a3604c80dd252a0c3454652ed85f2189432552eb8c0a40228f9c36703ea33e2369d1f31a46096c12a86d2833f03940cf52e98cea199c1a952e7810e) (ReplayFast.packedGroup 6 0x2336049802b00360254466813f0375233647580cb03fa1aa406581fd09fa2332475c82108f5145e34790110a2d227622c8fec9123182c89b4245848a220e48c893e9083224413788f48f472104296883e86b70d6c2d785ad1e0d0d6e79e85b11e110916122835b1b9a24fa1adcd03048a23ac441938b01aa034c31b835b0f4624c2441c093012e2274306910326ae08bc33382af0d721a94441489d84b6034c065847b062218142d186672022220e069837b005a094c44188b5113a24941b893409ba719d42d24dcf9e863942475cd0311d609121adc0d3048a4e2c06a8637005a094c1ad8dee9b9b4e2c06a80d3225e18cc48fc6c31d351e8e122938b0f46247c1adc5b106b523ee305908291d723ec45188871b9a23ac4244dcd86e24e2c4998093012e09bc7c08e4b1e521ddc148830f1dee193c119886891f711ec45c48eb8126025c7e84245848a23ac47d893e9a07034c1c14ca78cd6434247dc8fb0d86024c00d8095194e02147e68d61031606ea653c8fb0036032c04386c301aa034c35287890d1e207c31b8d032356371a49bc099012a485247dc8fb126e02640498fcd0d6e112249bc0d3005a1a3c129866b0196006c23d89370a021e24043493781a6032c00d802d226e1afc307831104be08e419a818b1b8d23ee47d86a491d723ac48cd19311f71adc89b48eb92323f4c49b85c7124a1a5c127851691871b2c68c487d81a60dfa122c245125621f448e85c7127e466c49c487d848a381c43e835b81a600b41298097012a379c6ed83831bd60d6c451484381aa034c04c80971fd11e8e41a80d3005a094c06a80970bbe18dc3d1884310fb16c449548439bce17846fa47a381a600b412980991c2637546f88f1f067e21f2122c0d310860914295c6970705091612287a30a2f03540698ca6848b230c29582450282210c70380d31b9a19cc25e83832336026404a88fb11d6127c71385171bc137362e087a39086034c3d148c39086034c04c80950a5219a433985c10f47093c1c142459086026404a82450a5614a433486730b763f4c7dc93468a57381c06a802f003615342a88df70a5613c41e98e05118514ae48c8fd3126e175420c88c2848b210c04c8097012a09146ee8dfd1b9e37fc28c852a848b373412280991c1114ae069838301aa034c04c80950d2e0d242df920b192e19cc295901111f5091670383af08b2210c2d5802b1ba6376421187a321ba43e41f183df09320fac0af833d069209146f64dd9875e11642d5802b012a37cc0af8dd90e8a1e741ef83eb1bbe146470e4df3875e11642d580d3012a126470083e29ba7381c1d78459108616ac06980951ba637cc1f283df1c031e6c8238dd9070537ce017801b07a5376619e8349048a376c28c8df29ba70ebc22c802f0036108c3d190dd07be0f941e94dcd8b56381c04c802f003602546e68dd91baa146422f83af08461e8c86e83df07ca0fac1e98dd29087210c49f4df98f3a3e526fbc0d50a9a358c2a848439c4a1a3c06a80d30132024c04b86a511de1adc35c86c311fe31a42df939304aa0ab46fb8df91c2a380431e88429bef37dc45188b9158b2b144244df7812e37da9c9c0d30196024c04b8267055e0c42712c68f1259387e34b892c999f0d94667492d849e170433a83509133080416187bc9087210c496826f113137ee7e98c689bdf38942d78dee8d67035406986330d6618da498d38b012e37ec04c8e1f1c4a1784498912f123d341e3058d06a72300d40198324a71f08ac5a3538d885a150c291538b812e026457b42a986d208ac15453898d6a13d42b9538789f2347a9c2c0fb1b394e0e21785f2a703197c32d9182a6ef1ad435d8650a6eb17244d14a57a502295c2e68a58a6df147c2a45365a40216f20a5c10502954d7e23284690be534ee18082171a754d769b781f320071ad480180dca363114c2394cc1a0d61e2a65acfc325e52f360738cc125e52e360e98e928a8f03b465a44eb892213aa26ac67f0cf628bc33e84d504362f345c68c2a896712fc9b284b30a8e048c35e86b50d7619441868fcf16c71ad435d93670cb619849af454796c6124433e867b0a8d2d8e33e849116c6175c2ec8bca96c719f45b185d316d1151e5e68bdf0baa2daa259c4bf26ca4d9c33e867b0cfe4da49ba8547226212cc9b991b126b94dce33e867b26f912ce9b984b2a0071514801536f8d6a15ca898c4bf0cfa4dbc26f93771a4e44c44cd937b8b9a26729bbc4df09ae264c2e48990a6df12fc33e936d1a4e4d842e4926917754d865de84e512ed46c69bd8a5b0b8e299a4c9c4d709be264a898d36d0ba617249bb44b38966151e09186bd1f9d12ce330865b097e12cc9ba93672362020c06e85450a8e4d84898936d26de4dfe26b84df132944c633e867b0cfe44c49bd937d979a2f7c5eac5c717a94dee33e867b26ba04ac4d693798b8e267a9bbc4df13454dd69b3865f0cb619842dd85c1097212cc12782d908d220d406e808308314dce35a86bb22954dc60f68196a6df19f433d85cd0ba6429a9b6c67d26da17342e98bc6a6db19f49b5cbcb0b922f4a9b4c4bf20094d9e32d866100da12e29b2c4911759349e35a86bb1a4d4d8e5df86469a4f076c6938d1c9303137c4c053618cb61ad435d866101a24d7e7ec84b2a6bb19ec33f89a502562982973c04925cd4d6e18b826f06c1)) (q (ReplayFast.packedGroup 6 0x18248c24c198c4a30626e9cdd320513bde1b1930300b6404a76bc36d03793b2612785be9d77162c2dd4e8b8636407a728c4db1771392e1b4822b190134ee85a8d3b09be13945d14e29813201bc16c91869327264c9b04e238132119406e4d878d6e1afc1cf4d3ba16a2fbc85a84d91755342e7518e7502ca382a4bfc53517fd25ee4bf899712f613044c347d38fa6342c72d81731ba1342e0b681671b9125fe685897f12e5342e26b90f299e319a433b835299971b341b38d0a87ff26f41ff8e22948b1aac9a38d8693930af44e44931a09224c2135c26b06511496522852497e319ac67d4b878262353a3e7d283031d05e66658a5506d61f3c34a8bf11c521a5c55c86810cd61a843fd87f910021ed43b286e523d2048c09c8999178a051423e90cd02f2125c1f68d2f170d332e3e7860b0d2a1a5c55c83150d022fc471487cf0d421fec3b1918b06511f3e34a8bf11c5233c434b8ab90d2a2fc46168e4b14aa46d4714919f13f239441b687df185a332c3048d3b0f9d392e34a8bf11c521a5c55c8fab185a46d434a8bf11c521fec7258e518ba630fa725c7df0f6a0dac34a8bf1178a11f4616866b1996125c91d87ce999730b41de86071fe6111482e8c3b083a27e4665826f16091f3e3e7859b1876181c21a93429c5313145e24e27886a31da70ec60f21dd37d633a866706a11cce309857b0e65366e306822f210531fe0778df488ef041419f84768e570cfc2359053267d0e8e1b383a281931154073851903421cac39380c90df6108c004809e973b03c463f4b8986c6404a13ac2751b362e245ce4e1b80b22b5a70ac62f0c6a119c2fc4e13885e16e2054c0a90ded381637982ef8e420bba29ec5590a7938063d684729bff00fc1ff8af09bfb060c0ac4df787e62bc26fac2bb21c92d5e15b845307e216c456287ad21ba43e45ab4df388ce0b3c45a42ab88a60f9c1554df187f2355a6f7c46526dd37b62f78f209bd70ebc212451b8aa2146c28f8d148b73180465c45b78b6e16e2681c1cb1a05379e22b82c721c931962298c649bc303a40ba80748017002c1ee4ddf87ce30726eec2bb21111c6e38d879d07c1376e24f83e09bb303b48d94dd581fe31ba6e6c451075a10926b4d1ad0bb9359631f8fc09a5704649584d0388aa46724a0c5ef128122d603588b49a03072415c877c9917023c15f90e498d3060c8ac4c0b8fce35925e1c18516cf12ac98d4b3d8b620f7a11fc011047d2bc6076807693cf279c1ef4ac581e6190423c42418b6209024f3d1ad0bb5272604790929387340425e40a986da02a40e149bd937a386c1f98f92937b0f9c1f68e2892d32f0c4b1c9691816139c270897292bf137c2728bba8553182418082a8928724e449f85c9245124fe5aa8b1106e22b0a49ccabf169e0dc45854937939226f41b889c29267256c4af896292633b7c6f1816d1d1524ae7d58abe924b2cec5a484d716b91b8607486e0923b250c4f34919a45e34aa483c3ab1aad2416229856107de11e247bd12708e923d6645800b11e3004c1ee48ed8a6230b2475c54d10f2037246cc37123a1235654f8aeb06e22cea466caf115520dc459e48c78bfa4b2c312864891732d942978b76916b03f406e48b38a0213ec2a548a3804617f43618651118a0c347ec4887803e00d41e9488380ba11c2420c30b04cd20fe0f7927486b7093c132407982723f3a011cfd3004644dc35f860b06b614c44558079120e174c482483185c61dca3d1c60b16cd0d6e03c88d90ba62352011c35b0045145e7d590011f01008e0498095004606ea1adcfd306b601e444885170ba623dc29788d88a2f23c429788d486b701e443c81f51b7a07641ad88b91146221c41888ed028a36fa1adc0d310f207d41bf8095013214a433b8669005636f40ac83528047008c049802f0056006c016928f027d0a8e3038646848b1ae46e341a58c1e3eda03cc88300f1022618d8233190901e6451808908f601e41228071054622d40d288b28547034c044838500f200b4129824500e2032c131826504563f4c18841a581a60dec016825301aa032c04c8097012a098c13288cd04560a8c18886c30d4a1a4440f89370aa218dc78f835b1e3a1464420883e80f30224122807900e2035404c80950b5624fc475868f0a2e1a9412786b70d721b1436188ff034a4e4c293822b1266228c0698381119a231c13787a2919b22e41b88886918f024c04b8e4b0072038404c80971e7232f479b48698cd619d42dd4733852609bc399874e909309bc3b9483598d217da044c245011224fa138ced702d23a720c4c1651cd9022647588b911d6022434786a503121ae43628dc6811323ac06988350702022403880d50036025c016809504a60994131892b04e20c0411c938b0c6e0d6c1518ac511450a8e76485b11d7509c641a88eb00e2034c016825304ca098c495808901aa032c04c80970c6a0c4415185f704e224e241ac08911d601c406a80d30132025c3499193233621f449686b70d7231a49c985f7127224ac138c5c710d2228c499891d062e15ec309822f1f4e2122044c8eb011222e20c4c093012a1a9c35286b90311022646688eb01a60dfc044869323364c7c49689390a0624ac2e788c68113228c03180990126022404b8835110e0dc47a88f4f1d3a3cac72783f908b20ebc0e6810d01c200e46b482712365) (q (ReplayFast.packedGroup 6 0x396c0ea8003236e36cc15982bd058a39b47348e7b07260a040fe8e6502c245d2001c00300ed060e07f8cb31962060c64d81fd1cda0e6c6d9808b012238b47398441215514de2a980670932127c29b85351cb637f40c18c9b0206045c7368e5f0586023483447eb80ce1eb43d587a921ba34e414d8499093e396c6fe802b022e397c04681d10efa0acc1628dd51cf6119c9568e7285370f943f542419b9203b422a8e770aae3f1c3fa40bd9ce239d422a83e505361e543cd90dd0e0e411c3d689591cee155c23980bd01e639ac738825b1cca0804120495980e20f942078e6f075642f485b864101e611d214dc45505351f2673c8e7508aa0f9473090ff01e211cc3d687ab21ba34e44ac82b3057a0adc1628e691cd639ec73882811cca471c6e4829b853639bc2d882aa85370f942078e7709361faa140c20905360a043e485df1bd639ca4acce7521fe39e422a83e51cc203c423987a90f5a43740e580670efa003c73c8e7508aa0f9459e8e7092a701ac0279358896f120c25b49519412171c50144c792a2131c4ac84c512a5131e26384df154d25464a88a9109a62a728a8cc5d18c6171c62944d997c61364620513781ca027a897c37d1ea5449e1e292b69ecf023c15a90e48e8b3de47808f711ece1d1478b4da9a0b236a49795103842e44922dcc4350b7144060cc910086830d041c55101a4d60e2a879c62d19712466069922f123141e6110822d006d3e9e1d58fa692331a6483c89188ca70e2c3c187850ec61ff432950ef95ce1734572435f86e20d7a868c531187d433633a8323243541fe0a8907e857f0b0c15f8f04a17719ac33186710cee432285ac11902bd36de33a866b0ce219dc6db820f1e4216f2554c6871551316634a8c589ba708cc6e94ddb88be376a482c0f112091b860e386e0833f073c0cf505988b241626efc4531bbd3aee34a8eba9be702646f950a18c0e1112849c6ab263940ae9b693729feb03849934fdb80724ce27ddc181262d3e4634a92589f1f1a747dd44cf8c12133a7afc607231931c62ff8c709c4317f49a14e198d56199433685c10c5d385e035902a86730dac19c4de586464aca0a3c163028d0b9623082e487b705d41ed4d8d8cfe4aea65dc6ad1fe9133e1b28de48987133c26140a7814e443a3c0c05b0f01328e0e69332847f42b487c823f19451e4614687908f830db496447bd84121bda3a2c7bd0e8a39523dece170402363487c85b5058a11840738cbb0f791d161008d8d0e8a1e742da82ab1ebe1f0421f8f6c8f830ebc3e04e17840236343a2879d0b6a022c0488e551eda3dc4155843f1ebd1f061f887c0997702ec3d6863b07e211d24dec38f072a1b02483c51f1fb51f2616a85ef19a9187e16287c888130fac48343ff8cd232ea0ebc1d70c3d0fa61ff89bd07ee0fbc1f48e1887ff0ffc204840307f63882204cf8f0812385a1ffc3ff1f2142261b88318a0f70d9c18481f1074d1c5633e87149f530824790431986323ea282fc6cd0ae541562348632825304a43fa4f9789a649f2674c22519d10ffe1ff8f96a0a73174631861318c109c61388e02a09f3b8c75481691c212e8e045806301c241ea5b7c35702ad1f2623085b50f9110e6657843901b92d8608c832496bf160c17c8971879641524b3c5f90be60b5431a49658d9a3462267c965099e25c24b2c96509a6137c5af496592ca13144b34973a6c61942266c4cd16de2d844b984d11745412602e83d2a03f03fc0fe500b8972043c945432d862e0cb2800ced11d3205a46f4423d85ae094a102c20504790d0680583409fd30c643f94ca988a611d238cc04507821c6404f4c8d9c4e19cc68a46e380d21b8a182c4cb212d0bee17d86bb060a407c16d900120460d9c0e18c8d195242ec2244ca98cfa1ad435d867f24e64e247f4844c991b42a493642fb85b60bec1c14b158baa174c5d042fb860a407c811836708d20bec2a786cd15d70c241d342fb85b640048118367038604448128305203e440404a84690d320bec58a8ca91fea0d1492c92d1009e3232322caeb0a622c12321cae90a622c0a2a8cbdf0a6230f2295cc3f0a622f82182c2db2002408c1b381c300de0b6c234852b220e153c1c18699192e1b2c182452b80da0d9c23486cd0a560c142a8904925ca4284826430580de009c1b382db08d2147c1c183a723e2482c58a92c1060a190c954452b8d9a01bc880836705b611a484a904d074e19142958c96a09b11a458a8d3f258141269b384f521291e7e229879ea083071c0f0501f85b62c3404a9001a65e0dfa210c16908413fbe33a832306420f3c82a4fed87964d127f4c05d22c60f4a7ecc09b051a21d27e9c031006a341c1e94fd180ba2f927e6c05917c93ede1b88b2c9f4f023410191fd18d5202e0b889e9209a202a7c9c2c31bb10fb61f68eaa9b1f116c6c74f439bee114c8274f3d837e01540de4eab991e4bca44ec0911139178e13791e6822b04548a8435d8bc63aac1ae4f39863641048e44d3f8d9234fa79bc67f2522482433c4c5989f212e2622c5f9087e0aba13ac2751fde31642eb85d1188931667f78c59189d3ca6300905e98b316547f78c589e3f00d413f828505aa423a371c90708c21b8a6c4c04501c63622674cce90b4933fe27c8cfe9e3b181c6914d3f8d5634fa692cd25238633a41e791fa9e13140c98f4f078d96) (ReplayFast.packedGroup 6 0xc97a474380061d0a45bc0032005227e00192b8911f000c475488580064d72139c00304e521fe001933a90ef000c6934871800644c2179c00305e521be00189da90c3000c5df48598006349242ac0032529212e0018cae8673000c19c483b80062b5a41bc00325a108de0018236905f000c948482d800648ba414c00324b9208e0018d06879f000c1e7481b80062bd240cc00311f920460018d48901b000c66248018006337a3e3c00310751b960018b0c81bb000c06e4037800600da301c433209112ee2bc84a184de0d7223fc531170511be1c4826905ba242221ecad315b90fa61b39304874b183c8b442518c1e02d41574143816a0702094d2cb01f20c42093c6950a19036600183a481af000c93b406f8c061b02036c00319d101ae001813d139900a63648646804f094493c4025821e056200ccd2b02b1000e7348019024e2034094802700064524840802507d204fa001c43d00522034001801902520094013813f0616036406b806f00da01ac0a189310976325c34a8508887b00640018129004a009c09f880d0616332c3e39347208900a640690810252009c84a81270032000c01483990c02009409f830b01b2035c319914907d1049e21e83cb024d009e0018367101a01bc0138d290676345c65383e8804f10f409383cb004d10f6911812687d3128421e4143825220444164127901a000c094802900da01ac0a1890b0a1e049c49887d3073642547d9908b07d24142093c1290286143c4608963101a000c185802900de01b4035881908de0fa47918ead1b72422c09389bd1f11050e094911d1182000c0fa812900da01ac0128019207624c4091813f097e142c8fc849920c640c445d886f1f5614bc3fd8801117a1ed43728541028611fa21ec80d00060c2c49a843d12292046094880d00060c2c414806f00d6174c13182331045009e406800300de01ac00c802705fa08e413144a18466000c185881b1022128440dc5c90ba62482408c003061608cc488480d80de01ac13247c7800600a430089648ddb085c1ff46818d9a0d9c65041e98256406a0f1c607118505de0f480bb03c5050e0a18ea7039605da23fc553000601b4035847f03ea383a23fc45f08fd14e622983dc88ff14bc29c87c721ba30741ee847f092d16d6048808d1d09131e1b892db1f0112862e6890e887b171c491440d85ba0ffe1b680b50c1e0ac21b9c0bb00e9000e0018373103604a6094926486e7000c4178531121604a646284ff118a01ac20c412780de01b41b7833f069e2042066c1ef0329000e4628e69116e01b40358025003205840668127027e1f4c81b90570aca13c4001886111d204ac72d8e71093e39e2001c06d00d600640b08025027e1f4c27890370aca01bc09483730256000c733437380d601b400c8161004a04fc81b81d900de1032094c06d00d600640b08025027e342c3e984f10aa612fc1f286871f561fec3fc87630eca490c42c847d028a128474f8dd11cb6117c0944127819a058446283e5116e01bc036806b004a00641ff8855027e20343e9903720ae07642788d0b11923ebc3fd88030ec61d541c5836f069e21c4803814506e6049c74f8dd11d32114c7c9440d909621641a78faf06de33921ffce6911b509c696c8ea4819b2384066806b00da10347078161207640e4498903100de400433f8e69116e00a406b843d04e20e041ff91f1229a363449385090b6a4134827443d80de01b41b7834f2069103645b8161019a01b403589311cd214cc21e85090ae2274c206903504e110f6066806d00d624c446284f1240d0336734893b110a048c0ec88b7087a033441b86870d4220043728177028a365444740cd819a05840fe88c500d613c420c443d819a058444281ab03fa0dac33f88c50052036406b806f00d6131c2788d990ace104c3608f1d0c0210f4319837f13a61bb426f8870898f03340b08885036a048c0fe836b03b219fc73488b700de01b4263834f205e0dbc3408ce7106f137c26988c8898f00a4730887710e2131c350847d0ff6200c3da8755092e0ef45018f1d106e42bc43f4885819a05840fe81d9118a01b403587d31aa613c444288b71cd2035c1bd893b00d6227c0c481451199227e6df889e9cd323143c492649ccb017490e4e618d0a1a1c43b4e5f8be617e416a932c85a70b4c85d4e45879635d2716c2171fd937ae27d86910d4d372601980251aa620ec6404db3838634ee35f844c980b309c1378afc977b1aec35a864685170a2c72248f591f60f4a007cc050a5e2ef2005c8f5001e002a38dc71b0291118623083e095531a145544cdb8c12076a62ccfe7252525ee69d897a96b301a423090de967b1ab433c8aa789162a9a563cc59090a4502553c489006d2a467bc863f1e8d29165638b5906e22c5a501c60f0899256622b863f08f122362c187eba1e6259a0fbca45018504060fb81008f931f240e281cd1d111f267588e7e8f67180c2c8827d0be914de29b81cd038e074c75a45378a6e07140e78e8c8a6f3a0c73e44dd8c7626749ba89ac86d319bc2fa41898312380a14dc36911190a069098c3684831b6c81f83508307131426e40bd8916048203bc09719b5000e3e48e791cea11541f28e71017a37240768241000639ac15b87b2800703b422a806707ca03fc3f584730aa614dc14d879521ba1e7469c86f30306)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b2470780230546341430382cf0ca6365618d836b1b923214457825523fe3652329c077097e17245fd89a714c6194c5eb498389be13144c14e1f89e201da5a5ce1f169617445c74bb1897e01da5a5c0511c3e3122592cb4b0ba22c924c8c5d7221114b62968bb092eb264426b8974949f293c6169241149f17240288c350b9201445274e23986a293e2988bd69473293c2988a389c3f01442e485d7172d386e2988b649c1f497c0a94df586ce46a26f2c2130bed36fe69283549b7317f431086469b3f499c5dd4d958ae215ac1bf8dfd069d349618d8159021e0cd216dcea302d2382a03fc4451f9a1122028c69702a6008c127807f1f220b6c1858d251e0e097c1ad8051242208e203bc0230d9201da151c6c905452d263648d0496772cec2988b489b1b18a406e4b7d93422df45e74cdb8602336a68ec8011a39165e04180dc80ff054c16d824f0d2e008c1858f0725f60d6c0288d8d00fe165c9c290bf047101fe185835b25f6014412786970046365470f807f11d20de498580dc9b1b0144127869724b602146928597047134ae51885d714b9304e5b685d7179d165e018832115290c162988a5485eb093c34b929723d5065e6c68a4c82a7054c0cb85d305e907762988c30832f065c0a985d70d3a0c120cbc19702a6165c940831b0ba617245fc81dd13463ebc3fd87b509a6008c1b58d53190a372406b8123027a2f4c111852f08fa304c24b89271a55165e0a985d3032e17245fc81dd1346134c3298bd283bb054c2e981970b922f4c0cb81530ba6172458781530b92174c0cb8bf9250e0774875928083bb11f426290970b2e1fea0cbc2db032e008c0ee4b158d42170c80c87fb0b32195c84e45978ec60c5c89285970fe5194e23e812b0d0a425c3fd87b50ca6170a575caeb1861065e0a985c90ba6065c58a8c30984b11a45c1c2cf01b92c562e985c915d714c45e9492d8a5a304a0cbc1530ba6175c0cb8b830ba6175c57547f786b228ea329c599092d065e0cb81530ba6236c9438a69135e2c640f48be086b314c45284197832e1a5c329892c832f1a5c1278d950046496c042826310521fda0a9cc51184a1a742ec8b15032e054c27886990046093c92d91a31d9248442c48359227600dc82a807d059e105c02f82609b33134c262897485b70b6c70f4d9586464a920cbc197184a3142695c3bd0862493c2944c258b9a31220cbc19718a12fae27f8c18832f2f3c0cb88db16fb137c52e8bf702564a6c585419782a6008c0cb81dd99961a0418490450dca3b220cbc9a10bb2054c34e8b1503de093c34b802324b613fc0428197026e20b4329835082a7054c61485cd184a2df40ee81531776054c61485cd184a236c5268beb0d0a2df48c490970ff61d8c695899103d22bf2695c24f010a098c8818afc817b069c05e48db8d2e43ac1b5831b0046354c6e48c81049e236c3e3415382a614c45e5415382a643ac1b585cd0046354c6e48c810f8e365418d8697049e236e7c88a9482a7173462485d90d3a054c182cb1503bb093c7c8869700464e048d18ec90cda19d42c4858d1bea4d1c99a8d2d1fba01f413188bd0829054e0ee81530bb21a7458a8bf71a56363458583170d0a496c127869706ce008c35090190ff6048c3b19125042e4bec131807d105a0d441aa8393263606f20a9c1dd0b9a36540f6815306091fde127869706ce07b4042835b04c60bf48d186730cda197c2c687f721d204dc0e143058bb20c146c64153849e1a5c011815311b604dc03d818e860b093c34e8305042e098c0428b14860b2fdc18287fb0ec6449458541dd83ba17346cac531178d36362988a369a93367c1c441dd9a9234ac70f836f169e26840ee8a5c9a931a5c49685d90d3a2c54329c085226a0d6a0eec1dd0ca604ac5e74d2b89ae49a2693c8e912690b6e1bf82db1d91349618d8b891a0e043c1aa4d199bca2a525becb7d0bb230a2683c829260533a65c18aeb8a622da2242c48511c107ee0fd8aea95232a447b84b8582c647525b5cb850a622daa673c56f174133961858d0499bf0d8c8d444b78a8212da662c68122ba332a543c6071a312a065408531150d15be5478b1515be2e3c5b6856f243132f61b68c988adf1b2465e8a310d0e07a44b781ef0a5e2dec662856f16e93316262929b233e048c6a789d483d3137c0f44cbd8d9214bc5bd86ad0c0e22ba657c6cd1fd532860f785410ad9253e54084df129d316681e81bc983307d482f4b15971e2c545cf4c0b83de06f481e8192977f2a042978a8496ef18ac31680dc959b2cf45668a7c80e700f40394acd967a3edc5664b3d95be0dc45474b0d84de299257acc7521112b7617882ff01b92b5e3fb826695a703b465e4ac7a04a4cba553c91904a1103680b8687042e10348a249db9a9e46641ff49d396fe14b45bb425186da09424e6c26312ca097a4b9c26304be014c4b2c0fd010d258e6e591dc9277097c45a826284e70c2413940778c0e453c48785728007000c03b493580062cf2493c003154d248e0018c589243000c563478180061e0248cc00320f1245600189189223000c8664439800610e2487c00312e510ee001843a9217000c7f748fd8006388a475c0031fa50456001811491d3000c86148e18006498a46dc003262123260018f36918b000c79c48c380063062460c0031c3522f60018c0a9177) (ReplayFast.packedGroup 6 0x31545168b5103ea0d9c044449187161a748f982f9087b17442eb832b13f6310c5838a2d16490e2e2e885d90bae0cac028869d15760be456042e18656014434e894f0ade1a7c4e58a2f0b0e10f44b48a8d02c2086451a9313150244f426b85cd16fd086613783151f020dc43b987770eea0b8418787710f06281c10c8343071612442ae91d48adf253c2b78a250a6228a22b7c94f1376014434e856f0656421480b821714fa182c2d185752372123c540cb650b9a2da253ec051144f1a7417c856e93770144540494f8656253c2e885d906562d2c575496b953214c4559494f8ba2175c5e3890b8a622642044d01b0d42048c3fd81bd0eea0222424c233168d1bb683890a28b3f41948368e0a896f303c29a8bf686571bb46cd84b706562db225bc32b162a17645f0432b86561bb41198b9286572eb451889bb098a1bb458a859f175a01442978491096e21244a7831506561d8c3c1890b13aa0b8c5668388921716040118b1f1642182c48585411735253e25f894f177e328454148498d3a161c5468a3513960b8c424843c896f14bc26f84c5097e160433e913d16e225ac5bc86950c1635d41e886ad096e120c64f908302a2083441d49bb975a28c4376859f175a2abc5138051137629f4171860b2106085c5668d48975b2eb458a85d914d12eb626d85d9155f2c5455786ec9737420c9468980968b30dc5a28ab513ea28b45804aaf955e289e5139016955f01445644a858a622ad2513c21711f5167e2cf84bf183243da2cfcb93162a1bb42c0867d155e2a146ba859f0a5e289c3568b7d0a62478a542c2170cfa014480b8d750b3e14bc54286ad16fa2a02557cb150bb201445c982170dda19f4557852f148e1ab42988b9b14a12abe33e90170a5e2abc3568531156a2e6e3058b7c972723ec3764a3f947e405c54f4b1596961bb2587c6711e392b6e55f8b4f189a27fc5858a2d84de145a376c6ed145a0db4028869d15b615bc2eb85d918a12b6e33f822b055236dc1994a5f8d0e0c547ea46ed945a014434e8c131a561bb426d856e8ddb014452f8abf171e176462883010dd9297e02885d717362a3c2bc8687162a123c8dc46ed8dda405a516c0510d3a15bc2eb85d9157e31345e789ff1616314426d826f0c5237d428b8b4e8c530df41c18629235528ae34e85d719cd27ae34e856e93b32c3c2e88ada93a3161448549838ba217344e8497993b227aa485c3c91ae9195e02b805b038511fe4c985cd09c9054e3058982817b02f42e68a2a817b28b42e88a5e811306649ad40518112014405e831b0466251c7f68bac817b02f404485cd02a6298a066c6cd0fd102260288089121629a405ec47f019a17642e680bd00a2054c5eb816109a63e3c09581e90b86085c7f68ad888ff11fc06685cd02a62f5a23fc0cd0bb217340288153134e2e5c2988c35032b0f2c20d414f810a1052066c0bd121601449438195219e085c0668be10256137c2e140cd80a20654638890b02a603345e985d107962da2066c051032a17fc05e890b004611fc32b84bf098a136c5b8898510b202140a780cc8caf06540288c711216195c2e883cb173d195e23f819502a6014463890cf042e17fc05e890b250e008c4d185c3024607bc32b90fd029e216232bc90b1a462e4a23fc051032a31c40a986570ba2242c1e5847e832b06544858be0832b054c0ca80bd12164a1c028812b09be316c4bc8e2d0b8525e62e8890b173d06564858153017a25e45f0890b0c5e4a1c5ff89af18b6131423e85d1173e021427f90971ef21fe42d6876503de128c0a08194978b1afc42c4b7d8d9a3eca4bcc90b17c2242c8684911924e148a32bc90b15d502f60288b7d017a195c3418bac8caf014448580bd0cae2df448885d10d06022451649118112297a3dac2fd0d01195e32b85d90b9a02f40288b7d172e1a0e2788d1a8caf02f40288bc512162df40118c5b0ba2195c25f868309be346c5b4468392f225ac297898b0c16150494688588caf242c0288b7d178a316c3418657042e26bc35085c30ff604ac3b1912521dd195e0288bc512162df462d85d11222195c26f8fed16d1195e3418be10d421fec3da812b2032195c24b83bd268924467f6896a817b01444858b7d1b2a08cc05e87f70b9a28e205ec05116fa02f42e68e22817b242c0288bc509ca3654112821719d22df4011860b122221640aa8aeb0d0636642e1812302562f0405e8bb49b33265429889789b2b33a47f6805089cb4dfc5e084e512f1348e2e88c5a99d3242c0288b7d19d217342ec8e1b16fd33a657585d119d12f16181805112162df45d68c5b0ba22e7a5d6c5cd0bb22e5a5bec69916f9260611a8225006d242e0288605121626040ed83cb2466480a5d3c36b1a452e961cc857096fb16048c1490b9302014434e890a922b01ac6a944cb978a132c5d6490b879610447f6910b12e216140118ba524be242c2848b7d12292e96042910c96fb14244b885850cce19b4339867d02aa385c8864b4b8d3a0be2527ce0d1cee05bc76f4983804616a41e48822922b1a641a9891506fd260634e82f900a10b967678f9d1f423c947a58f3f1f463a5417249778a6a30d20a9d1a500a3054c5278b4b1c3e20fc02886c91c1e008c1518d0516fa0b3c30386c91b29194e6cc89811749134e4c18ba709a625da028c15300a2293c5a58e1f107e)) (q (ReplayFast.packedGroup 6 0x1fec3fc81d90c121d8c19b853114762cdc5e5840d24891a0e0a781ed0112029c0bc813302a20d641d1c60905d10d6604480a7029e05e409982d102a21a1c35087fb0ff218243b183370a6228ec5e591c5231e048c6a789e0866f30dc6148bc114a22fb42bc83150db90b460a7808926d205e405380510112053c099815105a2008c21e8cfb0cea19dc9c78b45176a0f1499e42d199f604e404281ed0c1242d40c741518fbe14c49b541338112053c0bc80a7004604cc25f8fad0796182c6ba88590ce619d4098815105a204840d6844c826704cc0448179014e3fb410b8be1202e0d6206bc86f0062035a0bcc921029d04ce044814f004608cc1e78337066604cc5e2414f814e2f841d180a700a21a7c0a783a30d06029c011843d0a6214bc3ef81791812162c39291e48d070e8c05380510d061a7e5428d9914be0d62341c3a300a2029c6cc8a85014e0e8c34e850900a2008c21e803302b614c47cb8bec8747029c5f0814f014e01441d18683124a1a5429783c713151a0e053805115921a0c0118089014e0e8c278814f14be1a7c34a927b22e214bc90883c5148e107401b4683804602241d1927b078a10f21e3c54112150e8e053818300a24a140a783a312ae26a44ce89850af211f47d587fb1fd225721d1c0a700a22b24053818300460e8c5ff80a71f561fe43b68b1921122d6a1d1c68119964114166830901ba150c5b9414f878e029c1d184e5011201440a78fed042e1a0c4ab901712991a0e05380510a622ad452f8a50878f029c1d184e50112014454d895f147638b480b414f814e02240288023078e0f3c84f814f0c1a14c45a243a3811234bc0448683074510760d38d408747257c02880a70112060c8af8fed0fb6085c20e83a2879f19d418e831f079e48aa1e3cd292052374c09e83c692eb044409f495f8112256e1198fec929f2fd42e48bf8924b4dd44ce4921811213fc80243c7878e20ba48ecd2f01111fce2418541228d060e0c18ba909be26123efcc290b9230c23ecc051157a1724560469fa5022962342c36505fa32ba304c695004633fc90883c5079a00dc0a889208bcb1a143438aa48b2f19a433991e48b0f0c5453c44919d3a05b4701438b80a22a6c2e98a9685d33eb42e9838a814f029c2488e1d0602242432591c105d1124605380b506da0c04248864a8aeb3d4c7a88f571d7a0324727455ba24a193c53944918602182415882ad04424b7a19cc33915c50e2e8c48d9e86732a5c5e489dd21322cca0a7c0230671029e044838b0c0a029c0288fed07961f6410b841d029e08cc1d184bf08210e8e8f786a1147e1fec3ef85e50b86405c095895a867308cc19c438b814e02241d1838b107e12421d1c0a70ab60e8c1e8805115b617245028c5716aa28b458843a38d920d9c0fa904506160e8c9bb904d0c95156e053925f00a22b6c2e48e228997264c2e482a2892312442e48bcf09be2682248cbd709be269a1e8c051157e1724561438b86e217245e784d718590dc65eb84d718690a8e4af8974814f022469780890046029c25f869f014e022434e82a300460f4424842a38112029c028869d24be34341be8283124a161c1b882a3060b132c2989260854712fc34a83030822484448e930d1ea63cac77d855b180a086c5868a16814f029c364802305460e2c68240a781121a740118305236a181c1e88d0d014e14242ba869d0b2d029e01186950e4a484406e901d0156029c1e289b9006d165e28491bc887b15741188223087915d63138d0d0046165c20c430580a2497c044894f15521a843fd87f910061d8c3b687550fe62cec1c4856f05ba15d411d825f042e193c18292a28fe72aa435087fb0ec624dc49c88d5119a2644298847d0af2295453887f29323299410d9017224a29da4c1c0b1221d253e686860700461a548da86ad09061c9421d80dd26ee020c0538ad69217120c94691ce8d3f343468e8627237918a633b831f2515161e55c84d7153d15d68ad8b31143515be55c8531153d15761b58c85067604f4417443d86d610f2270c629235112461b58023097e25ec20884190d2a014c1e29211087b20bc035833487a3021467d8b47063a0c7c11890e1006d0e2e313843a86e30dc446a84d71609075e23181d686571a54810408986560e2c044869d04ea08cc011860b268a0f4419c438b80a2289c044832b071617442eb80510d3a181c17c8abb201210f425f84e100ee26421c5c05105c30aa4115830125f102f634286871545022604480bd05c217345cf42e186562e5a05eca7d01130cac2ec85d118b6022466d8089065602f42e885d7178e0c0410cc22f07fd02f634e82f90656242a044c32b05c20e2c04484bf043201dc05e42198d3e12fc1958bb10aba15bc54084df183212442e689831732086459444919722273c10c8b2681130e2c02882e10656022453280bd1366283c50a8a2d0d92339450e408987160b84195857515020cac2ae86870ade022424891c5091e17348dc857b17310226195855d0d0e07d41b385870b9a260c0448b988b0f2e4404489ce8aeb0e2c53e456f93b2173456c455d80a22a242e68a8a89232e444e78ad9145a2c9a1c5c2e1065617642e8838b097e136c03b8bd287170e2c2e882e10656014453280bd136a286450886c9145a3394510438b8ba21764170832b07161a1c24889d91402) (q (ReplayFast.packedGroup 6 0x23bc4da81ed01ba1c9495e49b9990a19ac1b1805f168e0cec09a88ef136b19ac33b8956932f3e4413a496d883e270a498c69111dd111e0498099088d0b5e16b838291233a8c7a9833f1e2922167f88263063a094a32ec9690cb908a635585890451133634a8af2880b17f43284229a236121401b405f86c6017c11489cb139d0f269c289fa8453017c1148c190d02096c5a3850a8453017c1b18505080a04e409a813d1fca1d3404380cf06120e9c0cd86b7089a112411483c8880b017c1b18b8906760cd412d831f080a0e9c77a815f03261d32202c1ed27090f26981838280bf0f24410805f07921b1c4da8cc50a0d0f2602f85050d9a26d4285405f8dbe101402f83c9112208da02fc405145230648f0865d1372017c26683d3005e00cc1d98931110a09d2498ca290b8625b449887d292db28a45c5896c926326e42028a29183247842e1805f07a60ec41d984cd126206ac2948ce70a9638ac4cb85d912fd26e61b1833b026a054c98188db9716339a202cdd313721b3487d84cd080a28b446d8274945b27ac5b54a2982724dc2138c271153a14c455b49b9936a130c266840519ce26e413a44cd899a1b2c4da91f30a0d133636589b51832133432e8a86936b07b409c89b4944f375c2fd4a259b4a17e41c18d8687e70fcc6f449b9849e26e2510c259194d28763008e5e9437026421980d6943319a41dd416d9e2e05b474c4a178c02423c2c782d50bf125b64f5896c8b5f285c2d785b11ed1285e78885ad1e352856126843701ba26246c3443796ee093465c843701b90fce78883f31e2917d670a85f4942310dc2f942d585aa09fa2fbc5f50bee026406c4a0f86c61b1c1d349fb9fca0cea0c3c6cb06c6096c0c3839f2026375c32549b586c626d41d049dd81c6416a4eccef31c8e0a3c78249cf8d8e23bc910866b03f6367419949cb86c61b7c477818b0cd60cd22d3c60b0792169a4ddc42b01b926e61b1831b0d2e36fa114c8bb076208a41e949b5866a23140c749b3972a2e7a4cbcc630baa314a0fdc6cd03f5261e4cb84e30992261a4cbc99709a22fba4bfc97f187d26a633a83ba933b431c500499384de278a4c8c4690a9d25fe4bf8c209317153c4c4c0db070518a68298628830f061c7434985986e14c45ec489f9aba23a444f496b87fe094416490c892c70ffc484905d1c3a082445d928d22cd257e1de8a02898b2f3c2628bf692bb03c4239495ba3762ebc88c495981da01d2326c43b0c99255e287928a92ab417441d8e1c92830eac43746298c5e3de2251c66b0c51125e24b84a292430b2c129491d81e22e12487c6051f79125e9448496920719fc5d3490186d63722476c0f312b123ae3318db68f2303843c847f3805a1fca29ec4550a7923860788c648d3f03c434f479f81d21e7a411c9d11045009e2c6802691931b1c66748c5868e42d223bc06708ed2276034889c910b19fc462487188d225023e2c1d10f8921be1f98f4287db00fc1f6485985ba3f623f9c01f11d51f6e0778d008f9f072c5ce453d839614f2064c1d101911cde27888848e4f412c99542c5858a438a36ec02310e11a7e0e59350846f08dc2ae4683a62a258a2e1d31502b60c7c68b42af8c1e02b4878428785620a1c157457f84a20ffc143c2f1050d15f679085be89a7243c8a7448f878a0f34464447f898a2ffa20ec085078d10363568dbd090623821d1c31b0d2e093c1aa867f02aa49544144359a47e30ea19cc8ed179d0ba6118805d06750a8e0428139078d06565558a9282f30f1420b40d7905e035a099c42b23c902f60fa92e102224cba053c24d011341548e740178112029c00b81950545005e04481330b9a029c00b805100460a8c1748179153228444aa812b09be14bc5568fed0c16085c42c85c3083a02f2174c08912b6029a151c1330b9a005c028896b02f32474053c0510266174c55f801782f204cc2e685d3014e022434e801707460a8c853401785d205e434381330b9a174c044805107460d640428017146e2f1c80b90850d42085c09186090ff6200c3ba8755078e2d0c4ed8338878f0d9c0f687ce802f1a1c2978531149a24044818c27202e42143508047091e04943fd91b90eea15fc2be80170da21c9c39b821f15fa30149ad8aa1039e06821d1c92106b30ba40bc81330ba62f3c09985d302f2268409981790ba6297c52e42a387460a8a174c2e906b205e409985d30112008c2068bbb078e2eba206c5d30112008c297853118060f1e21e83378b160f14244933c85d30d640448337097e0ba40bc81330ba601443298695078e2f3c29784df13110cde1ac8089066e04cc0bc85d3179e174c4d080890ba6008c053840d0a5e1a1c35087f90eda02245a78c0f08fe2fdc27887f288ff4224585440d8d9a07d421e8ccb0d0215c41e2934723210d66099817905a10cde27f82e983de04e468f42d18b9a174c6244179811234bc04482e9010a04cc2e6817912be0b441e584bf082d0ba64af8089014e04cc2e6817908fe0b467f68217202e28e20bcc0891a5e02240ca808900460f2c3ed860b1aea216433986670b0a05e4278841d25ed05e64af80891fda085c09985cd09a6405c5314133814e0144099817902a32ad42988a9a829f0ba430487df09ae4daa099c089014e053c0bc813302a20e8c05382d10d0602240a781790266054434386a106b2) (ReplayFast.packedGroup 6 0x4ca2aec2671242098a09dc6ab06760ccc09d86770cd619d42ae42d58c0231dc16a85f28abb19fc50d8a1c8a7f26b49bc89a489c33d047868f5316ae3d3a21bc62f086d0b461689150892312447aa44d9a02219943a544bd92f63d52256c5c71359128e2e98924891f112c00b447b9f0a3cec2f08f8a88971aac3f64447a45210de8298f5888570c1c56641278d1e049a20fc0cf04a50e0e283850f0d224042151c82f1e3e0a8a1b1cf4f07e23d4a183c93f0b9624e2151c67504e220ba02fc05f21d6017c02b80851452017c02b84f90546015a168c2d1060d0d4e1c1897e85af2ddc2df41158b1e09c2053cdad04e101ae13f85f480bf017c0358b89198901ae02f8057014e088c3408fb1085601aa053c05f06c63204662405fa4be04545c480a700ae0d8c19a866b11de017c23d8231105e14241a940a786c6045419a831f00be2e2423d8231105e015c25180a713120b5c8ae8157083e12f2053c05706c6017c111822b046204545c4833508f620bc18f84a30cd619d433b80a701b6055c24784bc814f029c129842b0336107c0f889bb20ed105e13f8270814f170420b80a722e5105e2e082818db609c208ad25f026a015c08a88210502142401183531a0d0ede2a584e086a70f1420842e59086248a140c05700be088c1188115026a0a041bc82e50d322084198867f0046014468383530f1a2edc425808321c10d4e35590531d8d0b968d1824f0b7e162c2c48fdd0c650a0608a8699026a017c198836306a2095412b839f0d5e0a0401182e485030d8c02f81150d320cc41a88255073e1abc6c3822b049e092c36d8353026a08c411982230cfe12b419b85930fce0a0219bc58f0bee3f7431a42e58446015c33f88bd082d09c62198c76822b497c08a417989be266208ac11500be11ec111806b02f2111c19882310cfe09c435689270a4a06ac0cd8a0f13161a6c1db852284e304542e1813500be08ac23d822300d605e422383310466015c1b183850cfe152c13886df12f61a6c19b83c51e3e0a0411e8989204a1fc405c83b705ca06d41c18f4b1f4239647d1853f1e7d0b962a5838305c90a061cf82810d5e0eda19bc6df12f6152c26c42819b0e066c0da844a84e304542e1805f08f6088c0358179088e08cc1b185090d8e0e7c4c487f1211e0a04138895b0b8e14b2138c27124950a062a5897f176a2ad44ca828117da051475742718b8e003a08ac27100be11ec111806b00ae111c08a92c508620cda08ac6ad046211ec111811500d60cc41b1867f0862211c29181b1035612a41d387e70d6e112a138c4370dbe09c45db443780ae09c421b44b58a6230ca21bc4f7176d09c61388016883f103c1324337878a41da138c05f046211ec1118115026a03643e3805702f2111c115827113121bdc3f88d6e84e3066c6c3841f04e212d42a69107142109c62d3840f117617ec132417980be11ec3e38057066e015c467867f00be08c4111833108f604d43e3853512f614242e188e9088e08ac2a58437002e15440bc8dc31e96157431e86691f4616dc6eb8270886f1aac2ae84370dee210445d8a26908319a42d3c433077510de0cd8d8703e22ddc21b85be8abb1f9c9074535822a21fc34a8229014e3aea270c1791eed13664bf8f76896f13644d8444780be015c23d87c70857096c87043cf87364cba1c1c3830792171c25b43c9982e14d45fd4383986a171c61641fb983e2f7a0f1d1ef0d41017e1b193031fe20c7402f830b19be097c270823c82f3310461185351801017e02f81fb07fd017e0fd825f0db6015c7f8866b11de4c0c02f807d08f60f3c18e831f02f2094c11e81e305b2361c2fb417984be19fc1b1833b1fe219c43358675063a4c0c23d895300ae020c33b824d10d228548998178846f005c5db41fb9fe2017c3358a2111de07ec11b850912f6005c314423780ae3fc402f867f06c60cec338866b0cea0c74981847b12a60bdc12c86770946103c1dd842b127507ee7f8805f0cea0c7451082f705fa09fc46d41e3802e454202fc84104ce015c7f8930308f60c7c17b855d00be22120bcc3c50775017e18482f70cd623bc33b886900be14240bc405f96ee022202bc05700bd061e6ce8087009e0cea02bc6710d5e015c1b18ff1066a096c7f2933680bf015c02f8363030e078c9818b891dee096c12b8fe5141e3a2c04392fd01960e8c13a41e3830e015c02f847b087a078c4e58b471092095c4cb41e388f610f4010805706c60f2404380cf06120e0c0cd4187a17e015c1b18fe50792061c19d405780be015c0f18ccb06f207ea0f1c05721d6078c410823683c7078c02b92ff00ae017c34c831b1dee19fc5f284470b4d236e30085f48b4f015c02f93030746208413a43ed93663d247b48e111ec23dbc07583ec80af015c3408ccb059a017c0fdcfb106c607ec06e85452089015e02f80570ce233ec49882378a1e197202bc47b00ae08dc1b182330b4d1216019869512ad015e02b8cfb00be24c428788da80af121423d805f06c626d40f68139168e28a40c783a71dea12ac02b81bd105e4a9c2188cac936b0c7c335867700be24c44ab44bd8cea19ac33b9077097a10c42a645fb8db6289416c85fa890b0c2c23d89b506c60cd409e813500be19fc21e8485126209d24dac47b136a26e20c4c1891d3926d6198831f0cd6017c1b182f70612)))) (q (q (ReplayFast.packedGroup 6 0x10c429481b10891107e3038d53026a0dac64090eb0636240c20b866515290a8e63182a3083e171c62e441f9612311c4fe841f189507ee59f81fb0a5e305457c89ed1836107e1718732846308c41a9441784aa2d221c1c2570706021a206c0cb010d0f1634986c50d490eee132913506ad0ee6278856c876b433c00b43b3807a37da1c1c8f306a10d8e30383c5088a48d4357878c80ff1e3403f42719976460464f4231846209545a48332827309c409c42318462088c355831b00be19fc34c82e506aa0d442c7815510fa20a21a9c31b190904e606c813884e321f4421815925d100d618d8c850446354c09e81350c023ee401a827112290cee5bb8d6e866f0144017433588d2259a199c36b00be01e425e4331957a173455d42e186be0b847c0431f960214c4573431d8a5a003a189cbb524910c1e310858922e50ba621a8ffd08710b86134819919190aa6392843512cd0a8e5a985c716990a6e107857c850302d41e28a0284cf27d429889e08307060c4eb423391861932115c053010d00be1b5802e830f164401a413984e200da06bc58921e636942fc403581b20cdc04b85f6805f017c01a867f005e34fc00b86c906fa035c78e8665202248a42aa825b1a09035e01a867f005e2c3c199402f80be035c00b803502721e24914837d005e10da09cc02f02724c2406b805f06fa10ac3178f5906c626ca09dccc31d3a3af40868574827300bc06b862f00be005c1be844681af00d435580d70c02455206bc0d71f7210f206bc08901ae3214119802f04e9035e09c938f01ad04e60178675108610f4010813b005e19d4421843d063a00840448138827708ac15141398aba273420f8186814f020c5bb4089878a18042198444805f0ba402f802f1a8a3214053813b011200d40ad8cfb128e005c914813906fa154c870825709c104ee12a85bf1ab6170a09cc37d19ce130c28583ba814f162c0178d45190a088c05382570b7e18b420b40a7805e162c6a28c850502162c0538264805f00d4044802f02722d1c0f781bd1aaa063c12b8ca6805f0ba4133833b053619dc01a815b011221a465382d904ae00bc82a91330a4604ea133c869194e0b6417091330626356c18e833104ce0f140c3426780be356c13383b30b8506260c185d30ca5056e3628e9a8277017c00b9229063e056c1be818923d900be010802f0545022601a867f0112321467d8335044608c409a840d027610f47ee9025012606fc34a896d1f72165a09dc02f0a69022634a80350cee0aa409d808905d3008c21e40898d2a19dc18f8ebb1f220b6404482e1804200bc15184331c390aa62a0913f121504ee09c84f5181504ce5e785b70ba62f52093c0db070100d602f813b05d204cc7af8035078a04cc174908f002e181c1a9403585d204cc84780351a8a0aa447582e0806b017c174838305f2339c099908f002e48a401a837d050a0c1c1d883b5024e0ee4929412780663aec2df88690b76321467d812704ae261c0ad849108f626aa183c035050a017c00b837d121e0e0c673922924a60c1c75d83b997c6172c25a4307a1f614147be83071e750e0e3ee901117e20e0a1a9d2b7176d0c1e1df83b885d304cc02f908f05d2274418383c508561362183c133211e0ba402f83070a0612ec4e8837d094212241a9854b1f1912861f2908f002e0df491c84a08a07274419c8035211e0ecc78f805f06fa15dc4d98503077e3cd42e585d5133a31522bbc05f06fa3d62183c133211e0ba425d805f02660ba48478017245227441838acd24721544244c431091214a4189924f066915461a9854b1ef513661be8f590977140c298921306b1128684790531f0612643198f871b5214445db43b997b6264c57443b3845615fa174c1330b160ee41e283b322520ba21dcc1330f46423c00b83b919ce15442ea92528773162c89443b38b1628642dd43138cee26a2174c3b1077216fc4349173190a33ec284920c848b1264437413b887a01e603c8dc68267184402f837d0266030c09d86070e96112470e8445012602c4055843d078a17ec4e88ce7002e48a41228cfb06260ba41d9925287773dfc1f88f8887670ecc2988c33160627dc61c857709410ece5ed8ae90976278a174c0930c4e3632122c74d0a1e2e2a09dc13300be0eec98484d90c5e3a6c34786b7088a0ba41d9843d07a604ec12243b382660eec26c862f0d1e3a6c35b844507660ed48f284690a4646d226cd30900be19fc22584d905d217ec21e83d3048a207c09d45fb806a00cc1da895505a9136630088bf195612f621e84858b1e09c678f82708777017c1be8133018619fc367844b115e005c3178d5b24520eec221848519f604e433b866b0cea0c7c950852308d24792242c13300be371c0fe843d037e00cc1d983c5204a12142fd43bb897a33ec09c86770cea3f3c1dd843c897b017c6e3843d0b1641dc28484bc826704cc26c8099087a10cc00b863388622eda099c05f013210f421984310066119c319862f1ab60b6431a869b0d1e04ca34dc05f0d9e38644574635a04a11049a692cf254117ee4c885228bdb00f456945e7819e034431a43378c5e03642f685e701a60cda2e1c2cf0621169e4a18f548a072f848898bdc87930f2461a413b8a061a9a014c6210051035e2d38a1b1f7204ec06b8223142d16de9b58bde8b4f08c46d841338b16) (ReplayFast.packedGroup 6 0x7a612791a680b7016c11c419d849e2ddc2de419193f214c44f24189a47a2952037c6ab00dd02ce05983cd140504de963820f06a1022630782211176145448c407780620c841238a94806b07bc0ce400f801e00d400b8301121238742f7864a801f00d400b8595001e1b242e480771b7212fc1e88a05233e0daa03cc1f30111003e0078035002e1a742ca807912f60c1c265407983ba1a742ca8017006a008400780790a1204dc86a86211c424934325842f103504de1be85a680f3005c2ca80350b920c1c8f786a10ff61d8c5eb83d1134e490c531400f806a005c300800f03d6008c97680788113180435c81b908920264217823280f321542178078801f16545159005006a005c01185c909f2021400786211c42192c217843a801f18044c18595011210d42a583c9001e3b842af8f72811300841d182630aba19bc2c88aee80f3230c6f24035811200d400b80791f72008482e8e1d085e111c053c0b506da353c23b81be80f300d400b8fb901120db40f781371a9e04c403c4089866a005c7dc8089067e12fc2ca8189014e174c34e85950946137c2db40a78b1245cc05384188253038c5f340898b2a28ac00b8035067e12fc0f785730d7222ac689813703d200843008595010a064404483a3083610fc1244089867e12fc01a81dd002e07bc2b986b9026e02244558d1303d202140c8803701b2106c0948249a04a06fa094c601025210fc1308249029d06460988c5903210cfe1ec833f016a008401a8553002e1aac7dc841f1afe06942268a6f088d113605a836d1a9e06fc96b8edf02224c646e58f011c1a01cc752441f867e02d41b68035002e07bc09b8d4f037e044403cc0d906da180482e807912a90f6619f80b506da008401a80170b2a3ee42268d4f037e04441ec92bf083d0f6605a836d09fe0f62226ce1d085e111e4008add04f624221ecc6010892113430181c2874708e41048806867f00842e9833e86c70b1c30d433f867e29a2055c601089217cc63b80ab00050cd62ca8a2a83d3180421a8543089202ac06e87eb0ce603640d38d14829f0cd42f940358b2a175c4f585d3006a053c272403586c6005c20e80210746174c01a8217032a405c5344035802e0f641b18251006a1a542f88e1c806b1a740ee80210ba60d8c1b685090bca1a0c75287f7063e36640f4803487470d8c00b83a3083b10d470e43a38b2a005c01085d713d60d8c2e9802307b218242f286a10ff61d8c3fb841d042e0e8a20ec3ff1c3a10bc56e43d98b92174c2ca892d0fbd0d8e2e983d909ca0d8a1ecc5950bae27ac2e9814f06c716540ee80170c0200841b18589236a10d471380d70db6097c094844887470e8c1944337a2723f6a0eec02102a101fe03f897c82a307741ec81dd23e6077436681f502a2175c2e9859513d64a149399045031214cc20e8a3b14821a8423e87f90eca0cda20ec1dd0bae16544f581510d9a07d493981890ba60cfa0eec151002e008c0ee838b816a18048888367088e4b5a0eed25f02a2174c27281510ba61fdc2e9859503ba2a141c541dd8ba6467c84289e1025625220a8c5d70b2a05445f589ea82a34c4c2e485d70ba616544f581511f5a18240ee936a82a3174c2ca85d713d607b420e812302a242143fb44878c0210bc222441da70e1072154c601055111ee07980eb1c1511de08892be888f07c417e890904f603742178e1c887b44cc70e44378c0e1b2c7fb44338cca445209bc137248d10ae300854d220e4e0a20fce492049105e087922687db07d405a932f0c1e42a21ecc0b50c1e07d41b3868525ae444203cc22100f10eee16e8b4887470c5c2c343838b12468a1b5c02114c50d8e2e485d314ae1f648cf8a0086630144198433f9416467c56443379482284c7fc894c80db007c03640db8bfe036a11fc33f047d0cce3668ba48587448499641d7858e075a15ec3eb0dc50a8e023847684fb03c468142779a4a0572036c02d00d9036e06d888c847f0b0c11f4271838a3622118cfb1271a0372111c4f11f9504066fc83dc8103020408041fb86ce4d2a0edc83b1221055634c8155090d0186057806082f30d9c0f683a680bf0c2c02f413d8cfa168c33686c0817b07d405e8ac681730bf405c4139919a2b341ec893e826b0af413b407f89ae05e2014c5fd005101e613e8c4480bf18140ed40359752051454d402f98e2005a010c021006a1a5402f802f0636093c1a8887d00420c6c02f8695049e0d4462f83a306a500d601790eb004200bc34b831b049e2a540158900804300d4017931f006a01fc34890111ac600bc725833300be4c241b58c811aa601e421e90eb0636008401984990cfe13dc1c1813523260eec35782550f1a18bc1f6862f0976239209acfd10d5e1a9203fc0352612017c1b5802f1c96466c6a98c81027a088c1e28079066610f48c9862f0d6e10ac25d8550806b017c33f836b026a00bc18d90eb1aa64bf46408699027a088c01a8607027201e448a83630a1e0e0c32e807e8273181c1b58c810636017c36484170c8e408c1a8403586d600bc97e833726fa00d42988c3d1856171c619403580be0cdc01a836b005e320410b8e4b25fa4df4111831b026a19fc13881fa806b00bc7258135046200d209ac36b066e017c0178e4b21d6354c97e8c81027a04d410b822302720a8c303841f00f210f45db842b924e)) (q (ReplayFast.packedGroup 6 0x7e406c8d2d1a9a11941a940d981b2236a0fccdad0db6487c2434155861210e400e902504e60d9c732848680fb0c2421c83670606055481281f900fa399420941f9861210e40ce8155204a0d9c01086ab027e03642158c670cc219dc172824706ae41840de419d80421aac66581f90046012c6b1868106160c2483082730a8a067419183b904e90c8e66586ab0d020e3c0d1419d8d3216240ce41f999960de434281f9064602641a2830b06960d4e3008de48697035404c809719250d1606a8099012e0e8c6fd8de486471b340bc8ccb04e60d140fc868506f21b3430083231bc90d160fc86cd0ae615c427a84650a350c8e234857081af17fc6388d9b13a2260409881c3087e035a176c26f1ff6281a00dc01b081901fe03f84b685cf082c5b042a98cf2083408e88ba84c301a4048845921c9092e1a992be8473070c0df81112631086620291f68163112422280b107a50816028800e83e70f2c17c40db95ee036c6d241e9843631b20f3c36703471b3467540eb84360c5c44940cd88a21ec205ec3e7195102ae848906b093e117c47890b280e700fc03a854701d23b4a035c5e703f9017e0958a4280b7074c8d9404b8096016c035805100be12d4039406ba4be2084028850912f612d4035405b80a2016c025867d067e2084055850b183102ae410850d23c24bac41091a5076e18a42c18260810717fc250405b849e012c02d805100e70334410897b0a124bac035d1f50c51016e02580511042130c285824f0496091c17c86290b0617fc035805585fa0862025c82101d61b3402d807306ce0b9c8f987b503e61a040fa907b092202f413980ab244a0154822903f0062040c19181e90dca119411c83550866110c1768f1b1e063dbc7b08f330b5e0eb4025820480e7016c07586cd03ce2084039808303460de406e868105fa0c2c12d8393071e07cc82281bd264202ac3728465204a4584764810305520bb6028905285533c6c73d8f031ede3d8479985af008e0eb4102425d8dca16ba0d1cccb01d501ce0758821199601cc1858393071e09cc0f99045092211a481b8ec900a214fa039c26500b703ac2a98247049e068c8b183670f6a07cc34081f51996016c246825909220d141a580bd244a02ac7ff86791a4231cc687807319a1068e0d182590d01068e665824f1042014428e868106160e4c81b853e81d7079c075807d034620844bd8509236a35fc34b925b049e01dc41683831269068e92f882100a225ec28482a90c5103ae0f3882107ca03ac34b824f06b601dc17e826300b6068a075c1e710420f941c2833d01d60bf412e897b0a1238340d182e70726009476f83651d490b9e1b3834f263605ec20b41a392f6142470683851cee00ec0d183931dbe293c24490c483473c5c19e834f1eaa4c6c76281a31e621fbc964425d81d60c2c17e882104aa25ec2848f0100a2494c4a8821b066903ae0f3882107ca0cf420f8379084209744bd85091e8e383417380250f9a1e5c752803101d50b9e7068f4706f20e141768e77069a00ec03b92ab22fa0b9a19fc669067d108620f837903ce20841f28385067a091c28e897b0a123d1c7068ea505da03ac1b28ede81d703ac6bf83e5035606d40f88ec51caa03741c8808d039a00e422791b305760ad47bc8f310bd23c82176ce0d1e8e03ac75284210fa603140ea91791eee1bc42a784690eba2a44176441f84ca066c0f3882107ca092c20f897b0a123d547a38e0d1d4a03ac15c81d3084207c40d58ec501ba06d4046844f26a63952210cea51c1a0cf43e98e770c6204146dd441fa636056408d83cd8a4a46d20f3c1e70d9a0f3425e8572879b07d40f342f59e22117c78c41e7904214348f0836705ea079c13a85ab0d2e093c03b83cd08421d3420f91a706464c640e144219dbe122478b8e0d084203a417e92c904e63cc422789c88913071c0e28ea526363b12210c367067a10843cb43cd9e2e0de41c2833d07263d1c15b824321f21d6c173874d270a1b4a173cf171e8e0adc706825d01d60b9c1448da521d24b4a0f3c37906ce0e14365830b19f241ec7a380dd03ce38343a693851caa3c0426787d1079a0ad479841e7889e3d1c36586391afe0e140f38f31034a0f3636583cd207d079e0758063067a023c0f382b526463c5c3ac87570a3a43d43be8ea50f22073472a81ad1d890bd617a91a904e90ab667b91350559108698d848886cb44b40028420815b0d940cd906f06f202b21ecc69907b1132e0f78b86897b208428544b58cfa1a5c570824f0b0244ac70c8d18894718148e1910b13a200da250c5830be9124681e8489804a06f2226c5fd1186191a223d1a117b502b605680dc85d3180417443cd86ce0e9c1cf81f106f20f3220fc02503850f6619192f087a30d9c1a78d870336083c0d682ac879b17f406e88c322fe37921d1c6b70d7e0e9a1c5cc410a622f8a1c1c67323ae0dae98d85248157180436686811fee09cc21780ab208907ce34081f304e50aa60108bb707160e8c92f83c907060aa4334848300ee249a154c60105520dac13043c9879a02c472443a3890a0e8c1e98ff28747180421a80b108910aa630082a906d734540d38186867f19cc33b8d1883d30c8c08781e8866b299c2e38a6084c334247948e272462000a124cf291a12188c3129231111d08ce3008d09086a053a0f9c5432089) (q (ReplayFast.packedGroup 6 0xb741b08d510332076464c41438042294a08fc051044e003c19c406180c20642057c1a709163452030d1b510f2018420e836d0d5a19ec113860f016a02bc8938e1d085a2b741ff82211232258c2c981a70a9e0704348929c815f21e4113836d20ba387486983b1085a246412883ff055e206a030c68f083a018410785c10b1a0a6a030c879083a0ab40108061251a02bc9c88aa6815f0ab420e8061251a21e4347867b015e09441168d2680c3050c03080af84420852030c8790d1e0db433d80610b16047c0d38037123202bc14386b70d49047e3398529046e2422030c36d0d5a19e449a811f015e08b4732909b1e7a0a9c030901e82871a3c010836d0d5a19ec33a8309064a069c94e814286131a3c90842ad883a0c241b6860f016a0ab419a820f04aa242219ac221045a4a7c4aa43098d261ab433d83ff04a225ac178820f06fe2caa181c303059e10f2181c3ff1f522422162c9790c0e4d2a160c9f30a62277a121c64f042e0ed211fc68f0d2a142a11bc42d15b9089e88280b506da18341178227050d08c61188123140e1d843b190b90f0611bc5504231816a0db46a781c103b244020fcc1ed06ce0e9c0199044832723fc5bb41558c5e0b6433785f4824319cc33a8120827b062c95f4131866a296a05fc59500a2172400b81dd25021f645a885df062a1a1c1b1834080673b2c019846904e500ce0198c1903f21b7c18580bf07ca472c0988ecb04b609d430585a31046069c83f854a80670c2c05f81ed07ca07e48e58ecb04b60d9c0198823027a0e843638274827b02fc18583e51d9605548e58243026200cc1ca830905ee409408f8231109626248c98504806702fc1f291cb061604c40d380330c1622cc13a403385ee0bf40aa80bf07ca096c8e5830b0262069c6f28033199622cc11b403380660d9c1ca813d016104c6765825b03da0d9c8608131031606f2098c3e503da064c09886df104609d20fcc59f017d05de00b9052818b18ec6ab85ad13ce1e6c0ee87110bb902fe06280bf02aa07b417b830b1bc63b7476d8085173e18ec771823f1db1031605f80c51c0e03140fc809103da0c2c042825904b62e7c0bb8d4d0b56091c7a78f651e223bf40e4845101e22262123d0cb05f5090e765827282ef3d9431d8f68818b07e405f816105ee0c2c1c2823f031e4ca406287990f361c2482381770486410c0e481c7048e380a0c7c18f04b216ba0c7c5ad1c21031618582f703f208fc1d780bf02c20e1499487990f361c248238177018a090c8218561038e091c6e8818f1c19091e2b0808504b2096c5cf87450c76061475442439c163dd412c825b1e2a3f1477f40c582c20cf406290431c163dd412c861f1e29031619e80c5038e090c123808504b22e7c78d863b1e29091e6e883491bd108fe6a685ab26521e5469c8459075e4154109c5df0849063e255818e83f307e40aa8f6283f305540fc838502c205dc39a87211ed603c48d841f9817e05540b0830906160e140fc8ea11c123dac0e3808504b203c40ef8b9f1e261cc4011863b047e3dbc3728f5083f302fc0aa8e091ed606142b08f6c817f05540f6816106120e1403880bf03f245e437787090426077c0bb81c9038a091c7608f6b1ea202542b086e51eda3dbc2558f63058a063c1a48f12848f05840f681f922f21bbc3848385042605dc2a981df038a072437590f50dd21dac83a906b017e0bf412392f30932152c2889058848f01c4123818f067a3d3c75f8d7306920d3408f87271e221c14796424789563d940388c7d0ac2395c9618ecc842707b40aa8edb02c207b40fc91790dd643d463e8213048e11a413980931c75091e0f68ee2842707b40fc8ed902c245e4374906b0605063e60883c6817f05540f682fd031e02fc07480e101da3bbc720809304e611a47768ef1075e37c43ca8d39084a177c2f092cd1da9063e0f68071031e05540b0830922f21ba4375906b21ea091c1a58213012a06c437283451db631f41818e3c84270d2c123816122f21bac87a86e902aa07b417e82f706aa4d3417d83570582084c1a942c198fa38da109c34500c6073422e82c1042631f471c435783da3b6a1aac34b048e05848bc86f30e421ba406381ed02aa0c2404982730dca113c1aa8eef1d6e3a3c23981cd0ffd0d5617e81ed02c245e437987210dd21dac83582f71db23b8c1d79329084a177c30985e108ea0a0c76a434b82c245e43778709070a077c37081c51d0205848bc86ef0e120e1437082470dd643d4374906b03da01c40c78155061202540d886e51d4231f471a83031c65091e0b091790dde1c2437590f50dd241ac03881ed031e055418482f7070a332c4478469048e14dc0d8834b0dc2072463e8e3086970d141a581d306a731f4717434b9dce3b94181c3af1be1091e17b8309199607b44478469089e05848bc86ef0e121bac87a86e90ed641ac038818f00c605541c281df048e06c41a283031dce3b9422e83af26521864212434598fa390a181c063058e2e8c22e8e3e848f05848bc86ef0e120e140ef82f70612332c0f6888f08d2113c379872119c6018c0aa8303048e16d47488de71d2d0c0e7748eeb05cb18ec23a4247870a45e4377870903be1ba4063909119c63b6476d8eb304c21c0c1ba8d7883f303a40768edc82ab0264232827281b314442a5407d85fa0c2c139807d02aa) (ReplayFast.packedGroup 6 0x3c4478a845301f63b4407a8e47000a3c5c06d88e10f5a1eac86e90f519de399c0d3800907ba126424e8e9902fa00920d3c0f50412391a002cf1501be3c440d38e47041a03f478580051e1e011432080bd0f56088687a8208800b083407e8f0b034e391c78a8f1108a6036c06f80051de6421c17786fe800b08340d38e471e2201dc6998d35044203ec7688f1508a6036c06f923124da154c28884730f5641cc69c90f50412416467780051e26399c28f818b004a3ae43e481a08443103c02984a9094a19e42ce8be4841b069c7238de901b6037c1068fda842b12646ef420d80721f2a0c3cf0b1de6061c89c908680c3391c6f48f1508a6036c06f80610f5a11cc2af8f148413037c04f41a780ee036c07a80f71bd23b44056917b1e2a3c4422980db01be1bcc39081a708e907b624c84ab0f3e3a620d3c0f91e16190478a4197887e3c4a0cac36f070e1f6c0cd88a6815b3b440568de883130624723419188ae0b9203bcf1501a2033c78c845500ee156476880fb101a03fc6f48e471e16054606d8f1501be38147ed414f81b60cdc67640779e323c440c48e4700ee3b4407d814e80ef022c0348f1508aa036c06f819500ee3c5422a80db032237a407e8f0b056a3c140a887ad0f56437469c90f5032e3c4c1d792f31b1e108c24f8eb90a2240f474c4197a10e3bcc1048dec83233c5422a80db01be3804030c03900e2076406d8f15019634cc69a90dd19c63fd46f08161200205bc0308f171cce043c01284990d32129c6ef85391e1e0ea43c0824a80ef3c6c0c88f0b01fa37a407f8ed100d2036c78a8197034e1e9c3d687a919c61f0c7fa853d02c240040b7849900ed069e0c88f0b01fe3b4407e8de91e2a115406d80df0c2a380406d90dd19c611846ed8ff509323a640b0816f00ed065e768808b1e2a115406d80df032b1f3c86c4191811601a478a80db01be0aec31f88ed04fa1eac76890f501f631f46f4418981f203d413241879bd20ecc779415385421ef20a8c0db1e2a037c239414f9bd200e478a845501b61fd20a1c4071e2d04de0328e9881b73c541f88f1081733ae45e18e988163061474c40ad82c240040b784ab00ef009473340619da237a4800816f073a399a02ac0b900c2050c03b86450162015409b806104de1dcc056814f0c160b7406d414f80c202e4056814f028700843fb40ad815a005c0a1414f80421b0c303864500ee015409b826f0ee60b7484c87790e7e01840cb91cd180d04de03080b9015a005c5d9898514ca111c35686070d8622ba030c061167602b41ac81370c8a01dc02a90990eee0c3c8c78338826f02e429580611676015405680770c8a0d64305909904de1ddc3b9830f05ba449410b8fed05f2036e36186508173191402a80ad00ee02c4171877304de0d62058c061167502b63008055051202b48da84350672160c057caf722860b52056d1b500ee018402a864516760b843bb830f231e00840c440778ade02e429591b5015a180421a80771ffa16e4300819280ef46d405680af00aa0a24242887901b604dc34980b107923c2491c8077006d02c621a80550512121430080b0826f02bc30080610d9e04dc0c383c904e904de21a86010466053c330852725de112a056c0550512018459d83590c8a0b8c13780ad097618bc71185cd0b8e1ccc1c58339042e1a4c98382411e6502b602a82890c8a0d641378061015a389481f88f319123c9a05cd19b015b01441c5406180c204dc0568879017104de056815100a204da0a8c06100aa0a24056801701b710d405780db02a504de05681dd067102e630386cb1f6a02e400b40ad80420624056838b00c21ab433e83670d8e144a056c339015a01841b386ad1a860e2a05cc4370d96092446382e8815b02e402a821b0c02181c0c88317015a09bc09b836f14e904de09b8150815b26142e380ac83230c7c2e388cf15ca14c457f4151862e015410d826b052502e602a821b0c02190c22380b905263efc3a840b980aa181c3218601088e02e41b7813785ba361a05cc57904de0c5c10d8aa106ba1ddc3bc830f0f0e081c196859b0526125431e8bde815b02b42988c2e815b233c5e8406180c21804303860b0626256c00b8bb7119e171c18e40618042018405c8bb7026e0c7447d80ac826f02e45db85c912b64bac2e6831281af177c00b40b986ce02e2030c36700c22edc05cc6c7086623ba030c02100c202b64ad805102a1018634e8217004228cc1b38023002e01445af8c71032a0c4c1e590170bb217344b489d303da035a02ac215017201540288bb680ab0884030819110f2015435a80b50c1e0d9c056822d05e502b6837839e80ab21e4110821500c21ab40c880b50c1e01541b3934b015a19cc33a866712d6083409b8909079e0e6470e81a70cae227c8c040ad832202b4116c42d1c3902b60308191042a1ab443c8221046e10c413380ad0d3220dc116896a815b21e4307829b05e602b214dc6ad03da0e441cc836b07a21492133c60f06ce1ab405a84830a4232640e0839102f633c211bce1d0321088620e8190842b01840c8805501720ce40ee838a817302e4030867b06ce1b1c1628267042a0b044bc86ad0a26171c38f4215919e018205cc06107d20e944678f07119218bc05c411f838209a48b2406180c2064408f838a841f281c3b090b9062e0db412883ff04d2))))) (q (q (q (ReplayFast.packedGroup 6 0x20472387190a5e09c2040c05b1d3205840b18e67007e37a4027800102d63c5c0308f0f1e2a3c441f3802112ea3ae422981c700ca017402d8e9902c200fc6f4800102d63c5c0308f0f1e2a3c441d583e701e2114c12d8ef3217a1e3c3d6855f08e501760468f0b04be19047e082b9056a3c340a98f0480b7058402e803f1bd2016c0408f1480b7058402e8117007e37a478b817100b6399a040c0f126361264000806116ce3c447878f1905ea0fac6ef85591f85017601f8de902c2000475c805d1cce041c0b88f1700c23c3c040802b003a021c1f28f151e2203c41d580cb0142028a065cf1100d2114c000880900a202b437280031e1a321c78240ad9e223c6c2d78d570c7635a2051c001010200740438f1100d23c5422980f100420f9408d802b006201847878eb91cce041c0e2808d03b234cc69a8f190ab2006472380a31e1a0574589804b015a3c2c12f86411f820ad415d8f051e360a8438040ad80020184787825b1de6166400e80871dae096c6448fed222e30b2051c08d201a321c7858f0505920a7413f40818002018478791591e3202041f28f1505ea03c42ac80191c8e01340ac80a184f20152040c1d90e9a06ea030c40f00a6273412d927e80bb00fc6f48161021e016e0109318807f01c40ec81751e2e02b417a8f1102de399c800810f01d205840ac849900424afc78788df007e323c60e4043811609fc6f682891e36027416390ec800b008409f40018312001478c80cb1da23c542ac845501b6037c04584730f561ea43d790f50e121a7c04f8001008600e43e78ef31bd2096c78582df014500669288e5c800b01740658019000a03d49a6901c800b006475c805d1e1e001402d80cb1da202a406d8f1501be37a409e8073007e31ec37486ef218a391c063870901f207847858553070e477c7868511118a06840868e98803301747878f15003237a409e8c7b0311006602e8f0f000a016c0658ed1015219d433580db1e2a037c6998d3501fa03d47858e47008a397404086fb0dfa1bfc384875d0e4245dc78d82471e1a0e1c15c81e503be0bac0b0846d003204dc050405d800a016c0658ed10152036c78a80df00ba37a407e80f51e16391c04580611e2e103c788806908a6040473381bb0082020404e86f5032a1df478682bb05f63c6a030c061000a016c0658ed101523c544f487350e42238478840a98392071c78688c51d3101860658ed100b6001433a866b1a6634d40b0816b00323a6202ec0cb1da2046474c81c700e204f403180051e2a037c788845300c203e4785805d19c63d9c7828211015202440468f131d72047446040a9800a01c40658ed11e22018407c8f0b00c6046474c81c71e2a114c06f813d00ba338c7b38f050422016c33b814f1e1a31fc78d82d310e206c4054414f80e2032c7688f1100c203e47858f1508a604f403187db0dd201da08cc071027a018c0658ed100b6001406d8f1501be231408c815f1e1a0c840a78e67007601d478886e908a6018407c88c11e163c4c04887da829f001402d8119118a3c340ac80cb1da205fc78b81c915da3c5209ec0cb00b6001433a866b1a6634d40b080192001032e06780d1101a391c07d8de9019620647858005029e0a24148828d1de63c14105827e810300143358677019e34cc144828d0101044e8358ddf1e21016e0898f1100b63c3c07a8e47008a3c5424c8ddf0f2a43d40d341138932016c7878f151bd23c4401f894080b73c5402d80f788a63c42040c2c31e0901de6f4805d81b645ea02dc4991e2a016c0408f1709563a6402e8de900ee3b442b281eb03e24b5202ec05d1e22001433580db01be034406780fd01f63c2c76881c700160aec15a8f1b1e0a084413f8cf71e0e325a02ec00500ba03ec09e8ed080bb058400280cf1bd202b40b28e670226017409f81f106360dea040c05b097e00143358677097200141a3902c80b7126400286750cd619dc06d8f1501a2033c0658d331a6a3c3407b8e4701023b4407d88191bd23c2c15c805b1e2e05440e78eb91e22066c7fa86e920d64bcc78982a9030d066e0b981ab1ccd05466f480390116036c06f91b280b73c3406580d1019e020476888191e160ae407b8e4701f637a401c808b01b6037c255805b1d3102067868499000a036c06f81d9039205446f480fd00a63c2c0cd82b901023c5c2558f111d32002c09ec1631cce04060108113027902060a88de901fa3c2c1c382b9039203dc723808b0932001406d8f1501961584040816102e205ac7338e99073a3c44416806907520402040c08b13ba22b44528081102905460e480f71c8e036c78a803900ee3c5c2b08de10dde1c2421340f79e2a03d407c80f71bd23c2c7688387039201dc1ed8f1680ef07b478840058312001478b8f1500ee3c3c0a88cf51e21054603b8f0f01960344067820d1da2206478582091bd2001478b80db1e2a3fd43d286e90de60a24148828d0ed61c847798f050fc6335478d85df0bde3734789407781960344067820d1da2206478582091bd2001478b80db1e2a01dc7fa87a50de60a24148828d0e423bcc78287e319aa3c6c2f781510443114478940778196034403b80cf041a3b4440c82091bd2001478b8f151a6634d40b0816d02e6399c012810f096212bc3f38781030e3c42106c2091bd200e40028f1701b6378411086ea8413) (ReplayFast.packedGroup 6 0x1041f88100829303bc38b41378932127c058931b1d3103360008053010e3c5478883f116ea03340588f1908d2150c2d785bf117102c624d849f01623c5a066cf1507e2008c00080cd00462e7c21d8b48819b18ec3208f1b17063c2a03bc547232e033200cc03f00ee3c3c78a80191c8e06d476881b11d72071402a855301e2078439a8721010246c478840778032391c0da8ed103623ae40e280550aa600fc78a80f103c21cc467180771e2a3c4422980191c8e06d476880550aa600fc0788001026e3c5c1f7814881f310fc110847280330064022cde91e2a00e401f840b02d9006600c8f0f00aa00fc00081371e2e011478a814f1da206ac7f28eb907ca3c440118453000a3a6424e81cd021a002c7f1871b05662f342d780f91001053e78a805500323c3c0228001026e3c5c2a9803f1e220fbc22981498292001474c4149838e410424e81490e59006600c804581ce3c5200cc0550aa600040228f1702e6053c78a8f1107ca114c00c4173807e37a463d8f14808b05cc74c8045000a37a2022c045007e100c0b6417382e612747884173808a360c02a8553007e3f7c3848ca320823ae40d58ed082db3fd407087ca82cf0acc06e415f88d203720a4d06b21220f740098148800b043c027817d0009054e6f4803f0f7d054601180010f5a098415980dd08d2064478d414f83163f5a09ec605237e228c36184691d362e0209bc18b00c104762b08ed081ef0eac3ca90dd0e0e1eb485e8ef304b63c2c0798641017902fe056937b133d02b62e484ac81030f9c788405b87ca362a021c0210096057201fcf151e22114c021803f1da205840008d35036a06b47338eb900b637a41f9816502e600ec74c8f17010207f405f80ad1e1e0eac07b40f988ce3c4a07bc03b03720914049816102ba09dc02540bf807e3b440b081d11e3231a4255811b06d6152a056cde9011a34cc69a844307220e647868f0b05723762040c043007e3b440da8e6700b637a42a9803b07e645bc788405b808600fc76881b51cce06b475c810703723c442298d331a6a020402d8e9902ce3c5c05685530aca15a478c86c1093e1f1428c84411e2502b60b08001007e3b440fe808182c2010c3a683e5007e3b440da8e67035a3ae408381b91e2201a46998d3500be0e641c9839b04b60bf417b8f0d1de6110c225804705063c3c7d38f0480bf3b441c280211e22114c0348f0b01e6190402f8f1b0b5e192c2df8ddd0eae1d7c391877b0bb602fc2ee405f9e1606b475c808d0372190402f83971e1a073c15c8fc080bf3ae41cf90cb1e32074402e405b807e3b4402181610e9a0f9402681ad1d7206e4788845300d200046998d351f76016c03082790aca15a4787815d1e321b041d5805103a202b402e82a518f1016e02181610e9a00fc7688fbb0f12154c01083e5036a399c0d68eb903723c4422980931e2e016c24c8d41082202043cc90dd0e161eb45628f0b04b6017c09584df149202848e585af18b902864308df31e321464789405f8aa6017c27440819e224bcc0cb405f812600046998017076a0b5c69f813280b7058401f8ed11f7605740218161007e3b443a681b51a6a3c5c3c480211cce3c44699841100a24d542b38f190936017c5d5404380863a640408e47007e3b4407b805b1e2e05b40b38de91cce3f941f280a11b423c32050cf11093a008c050806501ce022c0e980f91e32218478d85af1bce437423040f99e22039c045855701f237cc65a8f1281f33c6c2d7863b03ad016e02d8f0f0102010c07b8e9900ca391c073803f1da205840008d331a6a01846f481651cce368478680f9203e06ac0db85650ad23ae43608f19021a047207cc081007e3b441cd80431d3234cc000816100b63c3c07b80611bd205947338da11e1a074c0328e4701ce34d40d58fb31d72043407c8f19023b11540648c871e263c142f582c9053e0a0a07cc0e7011600047888453190e3c140018f1b058e43b463e40f7807e3b44830834e8087016c7878081008603e46f483f301ee391a07cc161007e3b440ac803102ba4c6c0bd86a304b63c5c98f81c106da1f044ec89448087391c01f8ed102c203e41ce8e67008202040ab802b0142007424c80e700023c4403480431e262f341f2808707e5010e01f8ed102c20e7473380411b963ae40ab81030062047478681cf190e3c141648042823b055c0158393024e204207cc4990102016c7878e47007e3b440b0869907b203e473380410046014409b88111936358c788811d07e248445e68c5d1e26119c2d741379c8e016c787808101f2399c02083d9093205845b78321023b008c0008f1107e22f34789883b00a637a46c885af02330b3c2338c6e81f3016c78781610042220a040cf0b0102099407c8e99007e3b4402d8f0f0d463c5c788849d08a6190472387a1020103e6723816100b63c3c010826501f2399c0208f1108a63c2c32080810203039c47b809e81f3014c23840f780722bc437590f5214902060b0800107ca49fa02dc3fd1c8e02046f48dff00b61baa06fcdfd1d31032e2048f1081030204723825b1de6032c3c790bd07563c42065c6f91cb9028622b84551e36218478c40819c8e039c785864101ee11d43d5805ba1ea397201fc161000200fc6f4805b1d3205ac0b18f171cce01840278f111e1e3c541d583e7004203c44ba8eb9021a)) (q (ReplayFast.packedGroup 6 0x182024c037009201860a18f1480b342346f0404980923c3c0268f0d058e00dc78b8f1100d23c540058f13012203c42b080591f29012601b8f17080200dc78b80490f1641ac065404980163c4c1d680191cce124c02483c080b31c8407c404d806e3c5c78a80011e32004472380930dca3c6c0a18f1100163c4c1d7863b1aae43743d68904806f3c4401b83f11e2900de01f80191cce3c640388de9007603a403a86f30e421ba47888f150022391c01b8e99038e020201bcf1900e60044723805901263c54026806116ea3c440058f1308b20ebc01f80191cce01c46f4803b01d201d4374906b07be1a24379872100d212fc04880011a6634d404081c50152072475c8f0d022e3554372834d1e361f9c2d9803703fe1b44084810b0cb21202040c09300163c4c22c83af20d60f7c034809100021df415980dd08d23c6c30a847480e301cc030804d019a00447238f1501e202e4038806100163c4c788845900d2024404084691e36028c785818f265243740a840a385763592040c09301e2002c78983af08b201a404880010a92037428882b30a7501ce0058f131e2211641d780611e1e02ac04087ab0dd6028c1ef806903b2024401f8f1500e603c49878de9015a454c05cc1c5038e02e2056c6390b560acc30a8d3d1e3502ae787804d00163c4c78884590032399c01f85531e2a03c403b84731bd21eac3d790f50e1233bc723874d030a410474c40a380c2002c7898f11075e11643ca90dd0f5a02042a9895d1e29020669c800b1e26036421140619e22002c78980190146399a026cf1100163c4c00c8e6707ca0184040804d0147126425592f301463a62040c0191cce0184787804907ca002c7898f11075e116401f855309fa13fc78a80f108e61eb486e878f05560f0c85080ac80c30f940058f131e220ebc22c80690032399c01f8001081e3c546f480f1007601d401181530dd241ac1ef85af0dca3c340e48c8b00063c12026cf0f00163c4c78a80f11e22004c05e87ad0f56437469c82ab19fa16bc288922c8027008c00086410c763c2c6128f1a8017014c788804d1da2002c75c81c5011a02ac78a8099007e00040b3845300d203c42af88e2801702040558f1500c23c3c1f38453009a3b4407884410026026401f80011a6634d406e82b303661b042b18def093212ac74c81c70015020678a804d1da203c401f808081573c540268ed101e200fc23280819e3202040e5855903c1028e7f0901481033c4439680e7010200fc0308f0f0e62338c2a38de921ba3c640268ed1002600646ef8137016202ac04ec0a31d31020603080811e1d013678a8f11007e0184787804d1bd2151c37987210dd241ac67180ed00c6027400982ab01be3a640228eb9011a03dc0e88f1908ca36d207bc45300c23c3c04c800121ca0acc06e84671e36185405e40df88a6004c04e805d007e0184787804d1bd2151c374909119c603b4031800121663c642b28def11fa3ae4159808d039a439202ec0191cce040c08280de809b004472380611e1e004c04c8001009a063404383e51e2201a41d5845301ee05d41ef85af08ce1d0c0808f0d2122044c0d68eb9039e0172089c099007e000408c88611d3242cc78c41018756006473380490f161ea485e83c31de6171c12d80bd01e63c2a03ec07d1e1d02760308f0f007e039c3748547013a37a2073c49900c2044c787409d893201847878f1100fb03dc6ef4061887e014e0088e46808b045c6fe40138022391c0098f191e2e00647338f11093610fc78a8f0f1bbe330497340138022391c21f8f0f088234cc69a80131da242ac2b38054802700647338f1700263ae408381c510163c52009cf151e2e0044723843f1e1e006473384930092004c74c81ad1da2158448e40138026011478c40139e2a00447238f17035a3b44009843f1e1d004e0788557007e072c0f087310efe0fec00940458a3e40f2009c5570032399c01f8f11093613aa008c045002200647338061020a3a640838eb90206053c78a803f0002096c7858641002636745cf81850285004e042931b02ae48e402889ac802300647338061020a3a640838eb9012a040c0b9814f1e2a026c0008ef3008a014c008828913b20a4478582c906220e1400980852636055c43f807d0505004e00c8e67007e25cc0c281811e2e3b442b0872e8023011477980191cce01840838eb9020a3a64008801302e6053c78a80e7008200fc04e86f921ba1ce43bf821d043e04940808973030a3c5c2038b9f0ba6060408e84ee82030f940428f112636126429c40619e2a3c4422980611e2e05f40c380e70032399c020803f0002027c08086f90dfe43743878721025e11cc2ab84c11e320f8447e86410b5e0b3c785418787de3c420bec0611e2e3c5407380191cce010401f809f0df21c3c09784070032399c0208f151e2e3c4c073809f0dfe1c84228847309822f3478840619e2a039c00c8e67008200fc0308acf1bd101860b98f150032399c01f80010d46018476881851d32071c2af86d882e73c5400c8e67008200fc7878c7b1cba37a437c90dd0e1e05cc1fd8f1702ea125409741739e2a3c3c00c8e6700823c4472e86f90f1e43740b983ab0556171c1e141758032399c08281071d323ae40c2931b042a3c420b9c45302e5053e0a78f1082e70f9c080414f9e2a114c31c80191cce) (q (ReplayFast.packedGroup 6 0xdc05291550c0233ac46b80a311a502a614486df09fa015c280867b0152214c5be836703ea00dc05240a98dbe140427e805705121b34054836703ea00dc05291550c0233ac41380a3104902a6144808b011e04ac14b812b013e1b7c27e80570a020d9c0fa8037014a079c44a40a5811e171489086168143028402a80a5125e2ff433088dd0a5e23e41f68d08814b008443180a5122e334c3f2875321ae226a052c22701432114050892f00aa022c047802110c602943a7829505ba1a02052c08d21724d6c44d40a38116023c42d40a1908a0154045808f0646245c010819d10c60ddc440409f9a22435a04ec0970132034c06a8834810f3f9404380f5037d02568ab82b0812732c465986c08103171c2e58b9e80fb02042e9807d0fb102060408331028a2fca040c5c90b9a0cc403ec145129d002e03c8021001604ac0994079817e268c4cd80778ba63172037c36d00dd01d63c4805480e70c3c1214071839a4cc2036c03100d901a63158e1280c724340ed40618a02306202fc05300bb01445d0405986322dd2029c3c500a901364a589b70256278a024c4fd00a9011627e86de8087004c02a40418b5216842c28980807f398c2d14013807e445c009926f0279004e36482f903e6004c7f6403f8d9218143288041007e096c2148715037207cc92b403f8c0a010c2d0803f0d9246fc3288049008a1acc2694049a0c2030c2339348808b140430280430b421a8c2b284fd0d9219448a591bf1ac600fc33e8d37066606e48c98e9b02ba2e041c084670b3e06bc566813a80871b2464140418086331c33686c90c0a34c469b8d63008a14040ae91bf240a00fc0db81af024201042514045878a010e0f992028083034c06a8636807f00fc33e86c900f2112a01fc58312e2445c4518b5e807705fc44140378e9a08e2015d27100a900662a980548027181491a401186da02d408f82508017295c0984003819e0b3c9b2400180023c440058f130032399c01f8f1501b64bcc3ce86f3000637a401d89588007002c78980011e22036c97987990e161e5469c80030aa60ebc22c803f00223c5c2768213002d004601b8ed100023c4478a86a300f9000e00c8e67006e3b440088e47035a3ae408380931e2a00040018f1100163c4c01f8d331a6a4bcc3ca9073002602ec07680f3034237a478581810e9a3eec050839907360c2c8e580431e3606a430584dc802700dc768800b1e26000478892f30022391c86e87ad0f2a34e40d68eb91e2a1164956847500263c62000c499006e3b44001800b1e260064733803f000237a401d802b1bfa0174022811b1d720f342b28f191e2a0fcc0e8851901da4b8a015cf111e2e00046f483f70032399c01d803f005605b4723402b803200dc7688f111e2e00046f483f71cce00ec0058f1308b200fc0d68eb9020e3c5407680750dd61bcc3868721025e13042394001893200dc76880031e22002c00c80011a6634d40c0815d2636056419f8d531d7200ac00e808700963eec3c4852900823c5c24d8f190ace104400893551c8d010601b8ed100163c4c01f85651e321464028898c8007002c7898f11075e116401b8ed1000234d474c80490006126424f849d1e323c5c0c6856503fa014c049874d07ca00840258f1500be03144308f1a800700647338e99020a002c7898f11075e116403480371da2024402c87131a7243d482c84250bbe000c78c85191d7206b47238041013e039405286d51e160a240ff826d23b23c12001cf1100163c4c74c80590e2634e482c851121ea41cc02680371da2018475c800303ea441a030c0371da200647338095035a21847238f0b008244da001c00100063c1400c8e67020a31ac8118f0c809b3c440058f13075e116474c804d0b5e0f8a02cc00b1e263c4474c804d075e11641f180191cce041401f80012166328c5c68f191d723c3404a825c809b0064733810500163c4c1d78459007e00043ca87991a723f7c212814b2166328c5c6833d1e323ae478680950dca332446840499d323c440058f130032399c01f8de9007601341f9804925e501366f48e991e22126424f849d1e323c5c1fc80371da2159400c8e670076002c7898f11075e116401f8f1501da01d437486f320d61dac390932920b2109423a86130a2248b478d40498f321e747ef86f306e63a4a01bc0491d3200dc03080111c8e3c54788805907e60fbc026874c80b3002c78983af19c6437478a80f10032399c01f853900b24ad46f44037806e3c542ac80f1039600fc0314049806e3c542ac80f1039600fc02490ad00c71cc40f040498032399c0828037007e0122030cf1107ca004472380371e2a1564078800b1e260ebc0388f0f00c63c5c24d853921ba0182038c00b1e260ebc01b8f150ab203c422d803f00ee11cc6f487ad00b2437429c406387ca004472380371e2a1564078840f02a601863d680f880b3126401b85330032126c09b849f0162027478b404d830a3c5a024d0b31e2100de0058f13006e1164788403780923c6c0268f0d1e32000402c8061006e000c15f406180d23c4202cc0f11e2900de0268f0d006e3c5c0e4800b1e2602443be872d007e27a478a4049809a3c340e480371e2e002c78980910032399c01f8611058e0124723804101c6018402c8f1100d20ebc5ac845d031e1cb40a48f0a80b3018c02c4061806e) (ReplayFast.packedGroup 6 0x1ad435d8c73007a05bc01280928007197c32d80ff0142005c00180710b5635cc2e091af04aa09642338d2118e635ec2f68d7680e303fc040867b0142005c001844f07ca317402f800104aa09646908c7300e20c2c0fe8d7b0aa6471a038c02d0cfa1af435a867b0d76002c8158093036a06ac0bd8c9519e633447ed86e9018e14bc03840038cbe196c139843b01ba480400180728143197c35d92cb0cf6020407f802d0cfa196c35e86b501ba025c39480a1001636046bd8093036a06ac0bd8c9519e6334408680c9085e35da050c65f0d764d7a04bc0d108990206042805509fe106201ec09719a100b601680a1010209546908c73007a16ac24c8d731b2235ea040c0810059028601680998cbe196c12c85c08103197c32d85c080e7197c32d86630cf61aec16692cb059e0d4491490531b2500b6016807305ee008c040409798e605a4687407380aa00b4011867d0cf609d4278809700e6026417f82f1116d026632d866301320b34165835081331ad47e4857280e713c424c865b0cc2402c03940978cf600b433e827509e24012040c67d0cf609d439b80548063175c02a873700b100b6016867b00623174000805f8b6235ca018c30d177a008c4618016805b0964016803109f20164639805d87f235ca018c30b04b20b2c35e86b50d7619fc639805d04a6007c018813f0126055c668816506fa24cc6b6405d84b219ec63982551a4200f4186849900a231746b985ad07f236147148d7b1aee03b4755402d84aa0b2c180802d04a635fc02e802310ed00b6186802d16c50176690805108321352025c02100950046091801080b3016402e86c7010219ec04b81fb0091016602c805f1645025e2978b6c80bf020402e86ad00aa0db48aa405980be2a3c4ea8055004228c4596805d00b22e3c0218d4b173e358c4b782e316ea2b3457a8ade80b301748c7876101421db46b1896f159a016456f4081804228c404c860f13aa02045968097151e03045cf8acd23a5030635f86b10e96017204bc6b723260172040c097010202663058b8e810318e404c8081172d0266467805c812f497c5cf405d9742005c04b8b8f17420174007409780ba010c04b8b9f01320b8c5d08021151e0ed410b8b3d14da28c204ccba1076a08bc4ea409780aa0c8c596408b812e026463b40338a2e131c09a915a805f21d4045828b1c9900ae0198178805300a40158053167100ae028802980522cdc0178b350056173c58e402f805e2ce40148b370056176458e402f82b60152015c02f167200ac02a87b90cce3912017c02f005700ac59c800f166500ae060802b166903060148b370b8e2cca014c05519b6004c59989c50042287c0608b3900522cd48cd8a7f1ac6352c18a918f0d162cbc4b08761028a1db446a834281832ccc01485c9166900a648f8b3900aa00a400b40bf871a0e2414c81c90251003600689be817b00347e040bb801a0af205cc00d054502de006916c8163003480740ad801a1b52055c00d0f6d01ce0398d7e8153049c2a740a589f22b5483f88e8814713cc02a401180221b9c4ed409184d63e92047cc75166101260518c2300921b7c5a0809116f6023c68d8c0e8093028c611809100922dea051c09116f6028c607802f879600ba051c055002e174c2e48c210052305a04fd105002d02460488c23013e02866a580548123008452580910bb2014400b85d10bae308455885fd182e303c8c59016813f027c6118021131e292c5dc8a5f00a22ac204fc98f013e2fa40108a4b177204ac23e809100aa0f1455883150d1a051492190330ed21c743dd8741092d027e6b1921718190246048898f09ce138c2688c23181a358c5f44091897e39446118deb0d522fa42648c0c811f023c1028c22811f023c02a8b4905ba00848cd8cdb15f6292c55888d913dd023e0478c230ba63082047cc21011e015493885c7182d023e61085d516f50236046846308aa3e6a046cf9908ae3e7a045c87510b20a3c77c4073896632c202bc6bf08864d3423b81c2801b015c02888a1013e023c045808d1f021ddc18780570ee60244343876f22b602dc00680c100e617242e9918f11cd01ce0478057011602347c0877700e6246a046c0a500ae02340478021109a27c410b800f219e21ea048c0210122085c050409180ae01443ba87630116023404840a181460282048c0a906be435c04840a9909e193c43540a18eea015c01082050141029600b805681470ed402b409180422132045c02110ce029405180570116077402b808d011e02a449480170b9a244c44b8091219d02a6046808f1236228404888fa814b497c04540a380a2015a050d0e710b9022e02b805101160c9c4368057014622c403987770141028e00780568143214486b8888813f00844334091842e27c202bc93d00ae0152045c02110a1015e33d86c500ae424c0d280910116023c35685c5016a32440548c9c80af015c01088671a96027c6b186c50141027e43380a30256027c45040a38116023c40b880f1026435c3bc820710be3374412801310550286454881d1196222c86b87770ee242248c9887280af015436680a10dbe13f4280805701460d9c0fa8037014a20f4419880f0256027c41c40a58122023c84980a50d5a171430b861d0153459c81340a58cf60692051c6df09fa015c28080a910ae0a24366836703ea)))) (q (q (ReplayFast.packedGroup 6 0xef401680c502560cbc3b3820716920b7414c809b24ad012e1de8217268a001410d808c805b0ef4009841b005901164bb8bfa806f025400c8e0a8063085c10d88fb000900ae0158680805b0024002402b80561b3466583931f6209cc2b8802d22ba1194127814d009500b636682730a8a15c2015c02d006e00c406186cd00561fa401a40318c1600da015c30b05fa02640108a6901860bdc01591c300624b24041802502ee15ec1764037805a0c2c168402d808a00840fa8367006e1a04665842900ae01f2015c6cd03ea15c48f9812303ea0d9c0de8199005600b4665402b8d9a00ac3da8fb10d0209cc23285450096199436b81f7216201ba016c36f2246048c04280c90d9a00ac06280210f6a01340fa8367037a06640d18005002e086c09590db00590326010804500ad031e75181631db902ee28586c50167142c11f86a480b30f5402c40a787ae016204fc3e700b1025e2058058812b0fe402c406387ea0162030c3eb00b1012621a804880bb1ab4024400d80ca0032008c01114d20184356809e802301543078010804f009c02e4011818e01641b6809f0176025c05a80b31406387400880a7085a159c56e809500c5031e11385d50009027e024852f013d00160028c52818b00144d8404d800a0132061c00518b903060029228817b001495740bb800a2192052c00515a102860028a22813f001451e4099800a2822047c005138d02360028a0c811300145ae4073800a318a038c005163501460028aca807f00145f14033800a2702018c005162d00b60028ae8804b00146304017800a29aa007d28d00910016007809f002e0014102805100e1005e007809f00a2003c0198055016600462658088801f0154016800f000a01440088217006229ec80b84db004a005a018c031001e01440088235044a085c0028021224a1d244018017271601cc350803f155202342ec867705ce088c02c4073801e005c01684db004900c600b800f00a2004410b800500262b243278749100600b48ca8024805b003c0098be1005a005a008cfed00e5003e0288205002224e40198055000a27fc0388abf169e20fc62882e323b6023c3c285cd001d0016010803100420264534802d040a001204cc20500aa004c002408b8b12022c067827b0675022614080990112417204cc1ef04a202d41b681bf0c1e3294140844912aa241c2f787b280ff045448c40618102015201fc05103c5003e11d833d00c2003c00b86390d0e1ff401186a1047600fa030c6870ffa1a8400b80610d3a131426682d080c30cf4007403f807e13146288307189100fe34e85ff0b0600fc030801300fe0dc4052830480c3316c5f0832b08fd015e02c86bf0d6207d40308057006e1bb2037c6710d5609046a34063a51a018a001c00300dd025e001934a8127000c225408d800608a2042c00316f902060018d6a80fb000c4de407980064c9203bc003253901ce1da8033801e004402c8021169e297401984db179d00ce00b85df12561fec3fc88030ec61dd43b687550ab645ac0238abf0d0e00cc5854071957e268452f8bce8023000c1b3801100a9015e0018b7d03ea015a02fc6ed00b100f68338054806b173c02c403181ae2992016c5d9004b47d402c40118d9a123a005c011041d00261df8058800b008452e40038cc219ec32d8009004a002c25f8035010a46bc00280350012009400186bb0d6a1924042800b0cf6060c6c2863d1ab1001624c84b90966001465f8cb70dba01c2005c02500061ad435d8649005a35fc0128009235e061433e86bd0d6a19ec35d800b000a024a016cd7f0062009400480030cfa1ad433d86bb0c9246bc01a83e5081e00b402a84f10aca01e402f8073007a343a039c0030cfa19ec6668d5f00fa01c62d68c5c807b017c668867b0cfa01e403e803d18ba16b46cb405f804a361201ec0650c7a0aec07781c70176368c22b80bc806b009400186bb0d6a192401e4031806a017c038873d006101c6012800307ca357c6d78cd91b56368c046863d057601940ea80bc80bf369c01ac0250e7a46bc01a8dc519c2370424f85ad17f500d6004873d0062103c01280031b0a33446c08d7b1ae2356415d81d501e602ea018c0090d6a19ec2858505031a15c2012c02500a900b60428008804b35ec012805907e235ca012c3e5000635646bd80f3004a154c004867d0cf61904016840f1ae635c42298b5708f200043d6825721ba348415585990b56017c627402d800635646bd864100460094004865b0cc61af435a867b0d7615cc6bf856b01f61b940af839f1ada0b641a88a45002e02140c986dc80130024012c00326ed00260018265001219f433d82d08013000c6ac80090c8235ea004c5ab18e600b41f2824d1af600943eb872320d61bcc6b98af100121e4a012c3e5004616ac32d86b50bb6177400b803100aa1ca44008035004a26ba02fc65f0d76014400b815506d101762e38076807b19f433d91af04e900b602e8058800735ec6b9800300330fc402c4003804619ec0408003005a006401e802504b20004038805f18b901c601680810006006401e80250cfa197c35a86bb00a2005c0ae92cb19a222d404b807c807b020433e86b50cf626c403c8017061a113200cc0030cf6020468783e5005a0264639802501d226c48bc80510dde05743848cd100324102012cd0f0d7a) (ReplayFast.packedGroup 5 0x22747ae8f6b0fe610fc11e8e53269e3d4a014c02900633dc40318f64805300a4015402d800601042d286b7190500a601486a3004500a6001800500aa1b146b1802d1eca00a48c98037045623cc09c8f52805300a402f874d1b6500b60018d63017500a67b28003000a003c010803700c2013c7eb8f5d257e044404386b9232624cc6b38f52801f00a400780238016382a007c0210052382c20a8419001e3b740b782db007639d2007c00500063d9400785ad1eea16c400082d90b561e240118161253201ac3618219005a3754751400f800600140148419082a008401187892472382c0b0802d1d4600ec73a816f1dba4a6496e8db502ba37f46ea8f73001e0d6c022402d8052382c0a081691a163b740da8e5301c200e402d4029800601d40028021005200b40638e75009e05847eb874d12ca033c7298f45263248dc0888ec3010e0db41bf827f1ea6067c797402d800600b4051800300ea000c0b0802d0a0e0f140ae402d804200a476e81611ee205ac0b88ea31cea043c98c4029800603ec0b080290f1208ac015cf5d00c23d92014c00502c24c5a013c15b000500960298002802f358c00140138fe601b2008c0371c0e002e01b80971ec9000e001800580aa1b340fc802a8007008400b8025000a160c0018601007e14bc02480ae800b0014005821b00060232005c003000a01c40128033005a44942e38761018642e42c4803f0a5e012463b82d504d20c84550836f223d000e01280130c020274355802100e200cc0168011044e000c00286cf0016085c89285c70ec2030c85c86970b1201a40458801197a353c0cc807719ae09a403f400b816a18040058043005100960108071002600cc0168025006200441b6860f044e02d418b8005060600d410b8027050d00d64af8892806300940108071006602341378017062e00d40448031012100d601280c30bc6171c3f08005061e449410b8fed0069010e224852f009100ce0098072805b00fc0098073009601c4016805101820224046883123a614bc13480bd000a012457b402d8112030403882310095004e02a803f0042005c00980050d9200b402687670e7601740218033043607a42cd805680bb14bc02e808100260014364808d01d607a402bc0251b72030a026c013000a0134892821b00860232026c04d0026001401680430066086c02b83290faa195202bc7470eaa004c002855304360cbc095812d077602fa026c0210142029418b8029005a015400986c9000a14bc02e8081011e086c89288930ece009439d8db903d2030a016c03f005a012e0108016805b00b402a8043810214bc02e402d80960234021800500aa)) (q (ReplayFast.packedGroup 4 0x40148031004606140c5818d1d4639d476e80070b561cac897400780060014018802900460614751818d1dba071c0068f45001e002c000850109f600d47b58f6508b216c400a8037000d0036006825b0045003e018802908f603bc0c68edc800f002c00082b7006200a400780b10156001c44880b7030a382a005c00d04ae382c12b800a801b000c01880290056247c8cd8023030a062c0c68ea31cea3b740e38105001a00cc12c8f44801b000c00280310052008c0c28ea3031639d40828eff008e063476e81c70056466c48f850109f6003c0008201006a3dac7b283af017200347a98037893e02a47b9402b805608ec1318005006e3dac77f802b0402019c0188029030a062c0c68ea31cea3b74023810500723d941d780b9015a3d4c38982cd100a11aa01cd301005500de015823b007200d60018029006213ec7b28037006a16c40c2818b031a394c5fd8ea31cea3b740538059028d00e6001868f04be16fc2e082cf0b1244ca015c001004600e4015800300521a3c127807b1afa008403c88f48073001401182591e8a00c4014818d1dba03bc0c28ea3038e062c73a810500ca3bfc019833d08d61c4c85690f520fa394c01a8f6b1eca11641308f6705723cbc67b8f52806b10fc015403381de3bfc023866f1e5e3d9410182b500c2) (q (ReplayFast.packedGroup 3 0x8ac000902d00323d3a002c003001e003400b80270e9a0084003822b0d46033c07e823906da008c0028dcf002609fa003c003001a003c00d80170016001c00f825b12ca02cc00e802d0002005400280091eb5007e001800d001e1d34010801f1fca34ec11c401f8002001c001800d001e1d34005905d1b6634ec6b093850126007c142802f004600567a6809f1e9d0046001800f0021000e00180548027221c1128012801300540048028800b001409c4029800a24e2011c005126d005600288d480071aa4001400f89fa000a006c5010005002e3628002800f00141be4001800601d40018001007a00a2000c0050016) (ReplayFast.packedGroup 0 0x9402a8011000a001c001800f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34123 : (runProg 6 (evenMask 217) (s34123,get4 s34123 0) p34123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h78 h79 h84 h92 h93 h99 h102 h104 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s34123 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3863,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z814 1),Z5304,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1832 52),(R (R Z5816 u63 63) u127 127),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6830,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z185,Z4363,Z185,Z185⟩,⟨Z1072,(R Z5444 u106 106),Z1072,Z1072⟩,⟨(R u57 Z2099 57),Z6020,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3018,(R (R Z7178 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R Z386 u104 104),Z4649,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u84 Z1221 84),(R Z5569 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2287,Z6280,Z2287,Z2287⟩,⟨Z3382,(R (R Z7527 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z577,Z4870,Z577,Z577⟩,⟨(R (R Z1604 u79 79) u127 127),Z5689,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u121 Z2535 121),(R (R Z6558 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3614,(R Z7779 u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4022,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),Z5347,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1888,(R (R Z5836 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2852,(R (R Z6864 u99 99) u104 104),Z2852,Z2852⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4419 u63 63) u93 93) u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1108,Z5473,Z1108,Z1108⟩,⟨Z2212,Z6092,Z2212,Z2212⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7251 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z436,Z4698,Z436,Z436⟩,⟨(R u121 Z1276 121),Z5590,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2339,(R (R Z6362 u28 28) u92 92),Z2339,Z2339⟩,⟨Z3441,Z7622,Z3441,Z3441⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4893 u63 63) u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1655 u92 92),(R (R Z5707 u63 63) u127 127),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2607 u116 116),(R Z6632 u99 99),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3663,Z7837,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4228,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z5387,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1960 102),(R (R Z5852 u63 63) u127 127),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u52 Z2897 52),(R Z6941 u104 104),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z309 7),Z4506,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),Z5500,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2243,Z6168,Z2243,Z2243⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z7356 u28 28) u92 92),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z493,(R Z4770 u93 93),Z493,Z493⟩,⟨(R Z1363 u28 28),(R (R Z5631 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2428,Z6440,Z2428,Z2428⟩,⟨Z3503,(R (R Z7688 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5233 u93 93),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1734 u38 38),(R Z5771 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6690,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3729⟩⟩,⟨⟨⟨Z87,Z4306,Z87,Z87⟩,⟨(R (R u84 Z1019 84) u116 116),Z5410,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1996 7),(R (R Z5871 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),(R (R Z7072 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4586 u63 63) u106 106) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1196,(R (R Z5544 u93 93) u106 106),Z1196,Z1196⟩,⟨Z2259,Z6218,Z2259,Z2259⟩,⟨Z3326,(R (R Z7450 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z546,(R Z4828 u106 106),Z546,Z546⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5665 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2472,(R Z6508 u99 99),Z2472,Z2472⟩,⟨Z3563,(R (R Z7747 u28 28) u92 92),Z3563,Z3563⟩⟩,⟨⟨(R Z780 u14 14),(R Z5274 u106 106),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1790,(R (R (R Z5787 u63 63) u106 106) u127 127),Z1790,Z1790⟩,⟨Z2735,Z6776,Z2735,Z2735⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z5310,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,Z5820,Z1836,Z1836⟩,⟨(R u126 Z2813 126),(R (R Z6842 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z194,(R Z4371 u93 93),Z194,Z194⟩,⟨Z1076,Z5449,Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z6040,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),Z7189,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4668,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u84 Z1225 84),(R Z5575 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2291 u106 106),Z6300,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3388,Z7577,Z3388,Z3388⟩⟩,⟨⟨Z585,Z4877,Z585,Z585⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5693,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z6572,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3620,(R Z7787 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4038,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z899,Z5356,Z899,Z899⟩,⟨Z1897,Z5840,Z1897,Z1897⟩,⟨Z2858,(R Z6874 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u78 Z287 78),(R Z4431 u106 106),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1124,(R (R Z5480 u63 63) u127 127),Z1124,Z1124⟩,⟨Z2221,Z6116,Z2221,Z2221⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z7256 u28 28) u92 92),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z455,(R (R Z4707 u63 63) u127 127),Z455,Z455⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5595,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2346 u110 110),Z6380,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3447,Z7634,Z3447,Z3447⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4898,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1659,(R Z5758 u106 106),Z1659,Z1659⟩,⟨(R Z2612 u116 116),(R Z6640 u99 99),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4252 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z947 84),Z5395,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R Z5856 u63 63) u127 127),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R Z2926 u116 116),(R (R Z6972 u28 28) u92 92),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4554 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R (R Z5507 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2247,Z6184,Z2247,Z2247⟩,⟨(R u126 Z3304 126),(R Z7363 u99 99),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z515,Z4781,Z515,Z515⟩,⟨Z1384,(R (R Z5637 u63 63) u127 127),Z1384,Z1384⟩,⟨(R Z2449 u79 79),Z6460,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3519,(R (R Z7696 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5246 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u102 Z1744 102),(R Z5775 u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u52 Z2668 52),(R (R Z6738 u28 28) u92 92),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4312 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z5416 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z5968,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),(R (R Z7108 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4614,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1205 u20 20),(R (R Z5549 u93 93) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2263,Z6236,Z2263,Z2263⟩,⟨Z3351,(R Z7456 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z551,Z4842,Z551,Z551⟩,⟨(R u126 Z1544 126),(R Z5669 u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2499,Z6524,Z2499,Z2499⟩,⟨Z3569,(R (R (R Z7753 u28 28) u92 92) u99 99),Z3569,Z3569⟩⟩,⟨⟨(R Z784 u14 14),(R (R Z5284 u63 63) u127 127),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1820,(R (R Z5795 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2749,(R (R Z6808 u28 28) u92 92),Z2749,Z2749⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3990,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z5322,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z5828,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨Z2825,(R (R Z6847 u28 28) u92 92),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4392 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5464 u106 106),Z1088,Z1088⟩,⟨(R u46 Z2149 46),Z6056,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z3047 121),(R Z7197 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4682,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1232,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1232,Z1232⟩,⟨Z2295,(R (R Z6312 u28 28) u92 92),Z2295,Z2295⟩,⟨Z3422,(R (R (R Z7590 u28 28) u92 92) u99 99),Z3422,Z3422⟩⟩,⟨⟨Z594,Z4883,Z594,Z594⟩,⟨Z1635,Z5698,Z1635,Z1635⟩,⟨(R u121 Z2551 121),Z6592,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3641,(R Z7799 u99 99),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4048 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),(R (R Z5362 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1902 102),Z5844,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2873 u127 127),Z6908,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4447,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1128,(R (R Z5487 u63 63) u127 127),Z1128,Z1128⟩,⟨Z2234,(R (R Z6130 u28 28) u92 92),Z2234,Z2234⟩,⟨(R u126 Z3197 126),Z7294,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u78 Z467 78),Z4716,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1322,(R Z5610 u106 106),Z1322,Z1322⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6408,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3471,(R (R Z7648 u28 28) u92 92),Z3471,Z3471⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4903 u63 63) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1692 65),(R Z5763 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2623 52),(R Z6652 u99 99),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4263,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,Z5400,Z958,Z958⟩,⟨(R u7 Z1981 7),(R (R Z5861 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R (R Z6994 u28 28) u92 92) u99 99),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4564 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z5519 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2251,(R (R Z6194 u28 28) u92 92),Z2251,Z2251⟩,⟨Z3317,(R (R Z7413 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z523,(R Z4803 u106 106),Z523,Z523⟩,⟨(R Z1389 u92 92),Z5644,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6476 u104 104),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3530,(R (R Z7735 u28 28) u92 92),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z720 7),Z5255,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1757 102),(R Z5779 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u52 Z2674 52),(R (R Z6754 u28 28) u92 92),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3778⟩⟩,⟨⟨⟨Z141,(R Z4330 u106 106),Z141,Z141⟩,⟨Z1034,(R Z5424 u93 93),Z1034,Z1034⟩,⟨(R Z2051 u38 38),Z5984,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u121 Z2960 121),(R (R (R Z7130 u28 28) u92 92) u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4628,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1209 84),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2273,Z6252,Z2273,Z2273⟩,⟨Z3357,(R Z7482 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z559,(R Z4859 u106 106),Z559,Z559⟩,⟨Z1554,Z5677,Z1554,Z1554⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z6538 u28 28) u92 92),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3575,(R (R (R Z7759 u28 28) u92 92) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u78 Z798 78),Z5292,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u52 Z1824 52),(R (R Z5801 u63 63) u127 127),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2764,Z6812,Z2764,Z2764⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4002,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z881,(R Z5335 u93 93),Z881,Z881⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z5832,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨Z2838,(R Z6858 u104 104),Z2838,Z2838⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4412 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5468 u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2189,Z6068,Z2189,Z2189⟩,⟨(R u121 Z3060 121),(R (R Z7217 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4688,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,Z6340,Z2310,Z2310⟩,⟨Z3428,(R (R Z7594 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z599,(R (R Z4888 u63 63) u127 127),Z599,Z599⟩,⟨Z1646,Z5702,Z1646,Z1646⟩,⟨(R u52 Z2576 52),(R Z6604 u99 99),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3647,(R (R Z7824 u99 99) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4199 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z915,(R Z5377 u106 106),Z915,Z915⟩,⟨Z1911,Z5848,Z1911,Z1911⟩,⟨Z2878,Z6934,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4468 u63 63) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1137 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2239 u99 99),(R Z6144 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u126 Z3203 126),(R (R Z7322 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4728 u63 63) u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1339,(R Z5615 u106 106),Z1339,Z1339⟩,⟨Z2423,Z6420,Z2423,Z2423⟩,⟨Z3491,Z7654,Z3491,Z3491⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z5207 u63 63) u127 127),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1704 65),(R (R (R Z5767 u63 63) u106 106) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2657,(R Z6674 u104 104),Z2657,Z2657⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4278,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),Z5405,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1990 7),Z5866,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7031,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4580 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5527 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2255,(R Z6206 u99 99),Z2255,Z2255⟩,⟨Z3321,(R (R (R Z7446 u28 28) u92 92) u99 99),Z3321,Z3321⟩⟩,⟨⟨(R Z541 u79 79),Z4811,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1393,Z5650,Z1393,Z1393⟩,⟨Z2463,(R (R Z6494 u28 28) u92 92),Z2463,Z2463⟩,⟨Z3546,(R (R Z7740 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨Z758,(R Z5269 u106 106),Z758,Z758⟩,⟨Z1773,(R Z5783 u106 106),Z1773,Z1773⟩,⟨(R u52 Z2683 52),Z6761,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3799⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4344,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1049,(R Z5428 u93 93),Z1049,Z1049⟩,⟨Z2055,(R Z6004 u99 99),Z2055,Z2055⟩,⟨(R u121 Z2964 121),(R (R Z7134 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4643,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1215 84),(R Z5564 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2277,Z6264,Z2277,Z2277⟩,⟨Z3375,(R (R Z7512 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R Z570 u28 28),(R Z4865 u106 106),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1584,Z5684,Z1584,Z1584⟩,⟨(R u57 Z2512 57),(R (R Z6548 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,(R (R Z7765 u28 28) u92 92),Z3594,Z3594⟩⟩,⟨⟨Z803,(R (R Z5297 u63 63) u127 127),Z803,Z803⟩,⟨(R u52 Z1828 52),Z5808,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2770,Z6820,Z2770,Z2770⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3864,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),Z5305,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,Z5817,Z1833,Z1833⟩,⟨(R u126 Z2807 126),(R (R Z6839 u28 28) u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u84 Z186 84),Z4364,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1073 u93 93),Z5445,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2121 121),Z6028,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3020 57),Z7179,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,Z4651,Z387,Z387⟩,⟨Z1222,(R Z5570 u93 93),Z1222,Z1222⟩,⟨Z2288,Z6284,Z2288,Z2288⟩,⟨Z3384,(R (R Z7530 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨Z579,Z4871,Z579,Z579⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5690,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2538 121),(R (R Z6560 u28 28) u92 92),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3615,(R Z7781 u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4026,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z892 84),Z5350,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1893 u38 38),(R (R Z5837 u63 63) u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2854,(R Z6865 u99 99),Z2854,Z2854⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R (R (R Z4420 u63 63) u93 93) u127 127),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1115,Z5476,Z1115,Z1115⟩,⟨Z2213,Z6100,Z2213,Z2213⟩,⟨(R Z3118 u116 116),(R (R (R Z7252 u28 28) u92 92) u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z440,Z4702,Z440,Z440⟩,⟨(R u121 Z1277 121),Z5591,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2342 u110 110),(R (R Z6364 u28 28) u92 92),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3443,(R Z7623 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R Z623 u14 14),Z4895,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1656,(R Z5754 u106 106),Z1656,Z1656⟩,⟨(R Z2608 u116 116),(R (R Z6634 u99 99) u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3665,Z7850,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4244,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),Z5388,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1969 102),Z5853,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2908,Z6945,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z311 7),Z4508,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1146 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2244,Z6172,Z2244,Z2244⟩,⟨(R u126 Z3301 126),(R (R (R Z7357 u28 28) u92 92) u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z499,(R Z4774 u106 106),Z499,Z499⟩,⟨(R Z1364 u28 28),Z5632,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2429,Z6448,Z2429,Z2429⟩,⟨Z3505,(R (R (R Z7690 u28 28) u92 92) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R (R Z5234 u63 63) u93 93) u127 127),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1735 u38 38),(R Z5772 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6692,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4307,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R Z5411 u63 63) u127 127),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u7 Z1997 7),(R (R Z5872 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z7078,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4595,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1197,(R (R Z5545 u93 93) u106 106),Z1197,Z1197⟩,⟨Z2260,Z6220,Z2260,Z2260⟩,⟨Z3328,(R (R Z7452 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z547,(R (R Z4837 u63 63) u127 127),Z547,Z547⟩,⟨(R u126 Z1539 126),(R Z5666 u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2486,Z6512,Z2486,Z2486⟩,⟨Z3564,(R (R (R Z7748 u28 28) u92 92) u99 99),Z3564,Z3564⟩⟩,⟨⟨(R Z781 u14 14),(R Z5275 u106 106),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1791,(R (R (R Z5788 u63 63) u106 106) u127 127),Z1791,Z1791⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6783 u28 28) u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R Z5311 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1837 52),Z5821,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R (R Z6843 u28 28) u92 92) u104 104),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4383 u93 93) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z5451,Z1077,Z1077⟩,⟨(R u121 Z2128 121),Z6044,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),(R (R Z7192 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4670 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1226 84),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2292 u106 106),Z6304,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3390,(R (R Z7578 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z587,Z4880,Z587,Z587⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5695,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6576 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,Z7793,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4039,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z901 84),Z5358,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1898 102),Z5841,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2863,Z6878,Z2863,Z2863⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R Z4432 u106 106),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1125,Z5481,Z1125,Z1125⟩,⟨Z2222,Z6120,Z2222,Z2222⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7262,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z456,(R (R Z4708 u63 63) u127 127),Z456,Z456⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5596,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2347,Z6392,Z2347,Z2347⟩,⟨Z3449,(R (R Z7643 u28 28) u92 92),Z3449,Z3449⟩⟩,⟨⟨(R u78 Z679 78),Z4899,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u1 Z1663 1),(R Z5759 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6642 u99 99),Z2613,Z2613⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4254,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R (R Z5396 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5858,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R (R Z2927 u104 104) u116 116),Z6973,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4555 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R (R Z5508 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2248,Z6188,Z2248,Z2248⟩,⟨(R u126 Z3305 126),Z7367,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z517,Z4782,Z517,Z517⟩,⟨Z1385,Z5638,Z1385,Z1385⟩,⟨(R (R Z2450 u79 79) u127 127),Z6464,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3521,Z7727,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z714 7),(R Z5248 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u102 Z1750 102),(R Z5776 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u52 Z2669 52),Z6744,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4315 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1027,(R (R Z5417 u63 63) u127 127),Z1027,Z1027⟩,⟨(R (R Z2024 u99 99) u104 104),Z5972,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2957 121),(R (R Z7118 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4616,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1206,(R (R (R (R Z5550 u63 63) u93 93) u106 106) u127 127),Z1206,Z1206⟩,⟨Z2264,Z6240,Z2264,Z2264⟩,⟨Z3352,Z7460,Z3352,Z3352⟩⟩,⟨⟨Z553,Z4846,Z553,Z553⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5670 u106 106),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6532,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3570,(R (R (R Z7754 u28 28) u92 92) u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u78 Z795 78),Z5285,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u52 Z1821 52),Z5796,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2755,Z6809,Z2755,Z2755⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3995 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z5324,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5829,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2826,Z6850,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4396 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5465 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2151,Z6060,Z2151,Z2151⟩,⟨(R u121 Z3048 121),Z7198,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4683,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5581 u93 93),Z1235,Z1235⟩,⟨(R u46 Z2297 46),Z6316,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3424,(R (R Z7591 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨(R Z595 u92 92),Z4884,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1640,Z5699,Z1640,Z1640⟩,⟨Z2556,Z6598,Z2556,Z2556⟩,⟨Z3642,(R Z7808 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4191,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z905 84),(R Z5374 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1903 102),Z5845,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2875 u127 127),(R Z6910 u99 99),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u102 Z292 102),Z4452,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1129,Z5489,Z1129,Z1129⟩,⟨(R Z2236 u99 99),(R (R Z6132 u28 28) u92 92),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u126 Z3199 126),(R (R Z7297 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z469,(R (R Z4720 u63 63) u127 127),Z469,Z469⟩,⟨(R Z1336 u92 92),(R Z5611 u106 106),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2401,(R (R Z6410 u28 28) u92 92),Z2401,Z2401⟩,⟨Z3472,(R (R Z7651 u28 28) u92 92),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z686 78),Z5196,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1694 65),(R Z5764 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2625,(R Z6656 u104 104),Z2625,Z2625⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4267,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,Z5401,Z969,Z969⟩,⟨(R u7 Z1984 7),(R (R Z5862 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),(R (R (R Z6996 u28 28) u92 92) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4567 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R Z5522 u93 93) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2252,(R (R Z6196 u28 28) u92 92),Z2252,Z2252⟩,⟨Z3318,(R Z7418 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z529,Z4804,Z529,Z529⟩,⟨(R Z1390 u92 92),Z5645,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2454,Z6480,Z2454,Z2454⟩,⟨Z3531,(R (R (R Z7736 u28 28) u92 92) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z722 7),Z5256,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1762 u106 106),(R Z5780 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 Z2677 52),Z6756,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3780⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4331 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1038,(R Z5425 u93 93),Z1038,Z1038⟩,⟨(R Z2052 u38 38),(R (R Z5990 u28 28) u92 92),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2961 121),(R (R Z7131 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4631,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1210,(R Z5559 u93 93),Z1210,Z1210⟩,⟨Z2274,(R (R Z6254 u28 28) u92 92),Z2274,Z2274⟩,⟨Z3359,(R (R Z7491 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z561,(R Z4861 u106 106),Z561,Z561⟩,⟨Z1559,Z5678,Z1559,Z1559⟩,⟨(R (R Z2506 u104 104) u110 110),(R (R (R Z6542 u28 28) u92 92) u99 99),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3589,(R (R (R Z7760 u28 28) u92 92) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u78 Z799 78),Z5293,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1825,Z5802,Z1825,Z1825⟩,⟨Z2766,Z6815,Z2766,Z2766⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4010 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z882,(R (R (R Z5339 u63 63) u93 93) u127 127),Z882,Z882⟩,⟨(R (R Z1870 u104 104) u116 116),Z5833,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2848,Z6859,Z2848,Z2848⟩⟩,⟨⟨Z247,(R Z4415 u93 93),Z247,Z247⟩,⟨Z1103,(R Z5470 u106 106),Z1103,Z1103⟩,⟨Z2194,(R Z6076 u99 99),Z2194,Z2194⟩,⟨(R Z3069 u127 127),Z7235,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4691 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2332,Z6348,Z2332,Z2332⟩,⟨Z3430,(R (R Z7596 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨Z615,Z4889,Z615,Z615⟩,⟨Z1652,(R (R Z5704 u63 63) u127 127),Z1652,Z1652⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6612 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3649,(R (R Z7826 u99 99) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4200 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R Z5379 u106 106),Z917,Z917⟩,⟨Z1923,(R (R Z5849 u63 63) u127 127),Z1923,Z1923⟩,⟨(R u52 Z2884 52),(R (R Z6936 u28 28) u92 92),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4474 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z5494,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2240 u99 99),Z6148,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u126 Z3204 126),Z7323,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z480,(R (R Z4730 u63 63) u127 127),Z480,Z480⟩,⟨(R Z1340 u92 92),(R (R (R Z5616 u63 63) u106 106) u127 127),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2425 u63 63),(R Z6424 u99 99),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3498,Z7656,Z3498,Z3498⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5210,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1706 u99 99),(R Z5768 u106 106),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6676 u104 104),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4287,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),Z5406,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1992 7),(R (R Z5867 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),(R (R Z7043 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4582 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R Z5529 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2256,(R Z6208 u99 99),Z2256,Z2256⟩,⟨Z3322,(R (R Z7447 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z543,(R (R Z4812 u63 63) u127 127),Z543,Z543⟩,⟨Z1461,(R (R Z5651 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u46 Z2465 46),(R (R Z6496 u28 28) u92 92),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3547,(R (R (R Z7741 u28 28) u92 92) u99 99),Z3547,Z3547⟩⟩,⟨⟨Z765,(R Z5270 u106 106),Z765,Z765⟩,⟨Z1779,(R Z5784 u106 106),Z1779,Z1779⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6766,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3800⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4347,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1053,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1053,Z1053⟩,⟨Z2083,Z6008,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7136 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4644,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1217,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1217,Z1217⟩,⟨Z2278,(R Z6268 u99 99),Z2278,Z2278⟩,⟨Z3376,(R (R Z7522 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z573,(R Z4866 u106 106),Z573,Z573⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5686 u63 63) u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u57 Z2518 57),(R (R (R Z6550 u28 28) u92 92) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,(R (R Z7767 u28 28) u92 92),Z3596,Z3596⟩⟩,⟨⟨Z804,Z5298,Z804,Z804⟩,⟨Z1829,(R (R Z5810 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2771,(R Z6822 u99 99),Z2771,Z2771⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R (R Z5306 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1834 52),Z5818,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 Z2809 126),(R (R Z6840 u28 28) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4366 u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1074 u93 93),Z5446,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2123 121),Z6032,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),Z7182,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4652,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1223,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1223,Z1223⟩,⟨(R Z2289 u106 106),Z6292,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3385,(R (R Z7568 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z581,Z4873,Z581,Z581⟩,⟨Z1606,Z5691,Z1606,Z1606⟩,⟨(R u121 Z2541 121),(R (R Z6566 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,Z7783,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),(R Z5353 u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1894 u38 38),Z5838,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2855,(R Z6868 u99 99),Z2855,Z2855⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4421,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1118,Z5478,Z1118,Z1118⟩,⟨Z2216,Z6104,Z2216,Z2216⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7253 u28 28) u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z450,Z4704,Z450,Z450⟩,⟨(R Z1282 u93 93),Z5592,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2344 u110 110),Z6368,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3445,Z7627,Z3445,Z3445⟩⟩,⟨⟨Z625,Z4896,Z625,Z625⟩,⟨(R Z1657 u92 92),(R Z5755 u106 106),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R Z2610 u116 116),(R (R Z6636 u99 99) u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4247,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,Z5390,Z943,Z943⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5854,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨Z2913,(R (R Z6949 u28 28) u92 92),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4510 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R (R Z5505 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2245,Z6176,Z2245,Z2245⟩,⟨(R u126 Z3302 126),(R (R Z7358 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z503,Z4775,Z503,Z503⟩,⟨Z1378,Z5635,Z1378,Z1378⟩,⟨Z2432,Z6452,Z2432,Z2432⟩,⟨Z3506,(R (R (R Z7692 u28 28) u92 92) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z707 7),(R Z5237 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u102 Z1739 102),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2665 u99 99),Z6698,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4308,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R Z5414 u63 63) u127 127),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u71 Z2018 71),Z5956,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2954 121),(R (R Z7085 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4596,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1198,(R (R Z5546 u93 93) u106 106),Z1198,Z1198⟩,⟨Z2261,Z6224,Z2261,Z2261⟩,⟨Z3337,(R Z7454 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z548,(R Z4839 u106 106),Z548,Z548⟩,⟨(R u126 Z1541 126),(R Z5667 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2487,(R Z6516 u104 104),Z2487,Z2487⟩,⟨Z3566,(R (R (R (R Z7749 u28 28) u92 92) u99 99) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R Z782 u14 14),(R (R (R Z5276 u63 63) u106 106) u127 127),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1818,Z5789,Z1818,Z1818⟩,⟨(R (R Z2744 u54 54) u61 61),Z6789,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3935 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z5312 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1838 52),(R (R Z5822 u63 63) u127 127),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u126 Z2816 126),(R (R Z6844 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4384 u93 93) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z5452,Z1079,Z1079⟩,⟨(R Z2131 u106 106),Z6048,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3034 57),Z7193,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4672 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1227 84),(R Z5577 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2293,Z6308,Z2293,Z2293⟩,⟨Z3413,(R (R Z7588 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨Z590,Z4881,Z590,Z590⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5696,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6580,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,Z7795,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4042,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z902 84),Z5360,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1899 102),(R (R Z5842 u63 63) u127 127),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2864,(R (R Z6891 u28 28) u92 92),Z2864,Z2864⟩⟩,⟨⟨(R u102 Z289 102),Z4441,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1126,Z5483,Z1126,Z1126⟩,⟨Z2225,Z6124,Z2225,Z2225⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7283 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z460,Z4712,Z460,Z460⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5597 u63 63) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6400,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3469,(R (R (R Z7645 u28 28) u92 92) u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z680 78),Z4901,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u1 Z1666 1),(R (R (R Z5760 u63 63) u106 106) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2619 52),(R Z6644 u99 99),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4255,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z950 84),Z5397,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R Z5859 u63 63) u127 127),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R Z2928 u104 104),(R (R Z6982 u28 28) u92 92),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4556 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z5509 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2249,Z6190,Z2249,Z2249⟩,⟨(R u126 Z3306 126),(R Z7379 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z519,Z4796,Z519,Z519⟩,⟨Z1386,Z5641,Z1386,Z1386⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6468 u99 99),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3524,(R (R Z7733 u28 28) u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),Z5251,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1751 102),(R Z5777 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u52 Z2671 52),Z6748,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4319,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1030,(R Z5422 u93 93),Z1030,Z1030⟩,⟨Z2038,Z5976,Z2038,Z2038⟩,⟨(R u121 Z2958 121),(R (R Z7128 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4620 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1207 u20 20),(R Z5551 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2267,Z6244,Z2267,Z2267⟩,⟨Z3353,(R (R Z7469 u99 99) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z555,Z4847,Z555,Z555⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R (R Z5671 u63 63) u106 106) u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z6534 u28 28) u92 92),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3572,(R (R Z7755 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u78 Z796 78),Z5290,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1822,Z5799,Z1822,Z1822⟩,⟨Z2758,Z6810,Z2758,Z2758⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3997,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R Z5328 u93 93),Z859,Z859⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5830,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2832,Z6855,Z2832,Z2832⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4399 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5466 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u46 Z2154 46),(R (R Z6062 u28 28) u92 92),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3058 121),Z7199,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4686,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5583 u63 63) u93 93) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2299 46),Z6328,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3425,(R (R (R Z7592 u28 28) u92 92) u104 104),Z3425,Z3425⟩⟩,⟨⟨(R Z597 u92 92),Z4886,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1641,Z5700,Z1641,Z1641⟩,⟨Z2560,Z6600,Z2560,Z2560⟩,⟨Z3644,(R Z7822 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4192,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z906 84),(R Z5375 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1905 102),(R (R Z5846 u63 63) u127 127),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2876 u127 127),Z6916,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4464,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u7 Z1132 7),Z5491,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2237 u99 99),Z6136,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u126 Z3200 126),Z7298,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z472 78),Z4722,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1337 u92 92),(R Z5612 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2402,(R (R Z6412 u28 28) u92 92),Z2402,Z2402⟩,⟨Z3475,Z7652,Z3475,Z3475⟩⟩,⟨⟨(R u78 Z689 78),Z5203,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1695 65),(R Z5765 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z6664,Z2632,Z2632⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4274 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z997 84),(R (R Z5402 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1986 7),Z5863,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R (R Z6997 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4568 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5524 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2253,Z6200,Z2253,Z2253⟩,⟨Z3319,(R Z7429 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z535,Z4808,Z535,Z535⟩,⟨(R Z1391 u92 92),(R (R Z5646 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u46 Z2456 46),Z6484,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3534,(R (R Z7737 u28 28) u92 92),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5257 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1767,(R Z5781 u106 106),Z1767,Z1767⟩,⟨(R u52 Z2678 52),Z6758,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3783⟩⟩,⟨⟨⟨Z163,(R Z4332 u106 106),Z163,Z163⟩,⟨Z1044,(R Z5426 u93 93),Z1044,Z1044⟩,⟨(R Z2053 u38 38),(R (R Z5992 u28 28) u92 92),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2962 121),(R (R (R Z7132 u28 28) u92 92) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4636,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,(R Z5561 u93 93),Z1212,Z1212⟩,⟨Z2275,(R (R Z6256 u28 28) u92 92),Z2275,Z2275⟩,⟨Z3372,(R (R Z7502 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z564,(R Z4862 u106 106),Z564,Z564⟩,⟨Z1564,(R (R Z5679 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2507,(R (R (R Z6544 u28 28) u92 92) u99 99),Z2507,Z2507⟩,⟨Z3591,(R (R (R Z7762 u28 28) u92 92) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u78 Z800 78),Z5295,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u52 Z1826 52),Z5804,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2767,Z6817,Z2767,Z2767⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4011 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),Z5340,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1871,(R (R Z5834 u63 63) u127 127),Z1871,Z1871⟩,⟨(R Z2849 u63 63),Z6860,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4416 u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1105,(R Z5471 u106 106),Z1105,Z1105⟩,⟨Z2198,Z6080,Z2198,Z2198⟩,⟨Z3071,(R (R Z7248 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4692 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z5588 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2334,Z6352,Z2334,Z2334⟩,⟨Z3433,Z7602,Z3433,Z3433⟩⟩,⟨⟨Z618,Z4891,Z618,Z618⟩,⟨(R Z1653 u92 92),Z5705,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2596,Z6616,Z2596,Z2596⟩,⟨Z3651,(R Z7827 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4215 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z928,(R Z5380 u106 106),Z928,Z928⟩,⟨(R u102 Z1956 102),Z5850,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u52 Z2885 52),(R Z6939 u99 99),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z305 7),Z4482,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),Z5496,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2241 u99 99),(R Z6152 u104 104),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3206 126),(R (R Z7353 u28 28) u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z483 78),(R (R Z4731 u63 63) u127 127),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1341,(R (R Z5624 u63 63) u127 127),Z1341,Z1341⟩,⟨(R Z2426 u63 63),Z6428,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3500,(R Z7672 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5221 u63 63) u127 127),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1712,(R Z5769 u106 106),Z1712,Z1712⟩,⟨(R Z2661 u116 116),(R Z6680 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4291,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5407 u63 63) u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1993 7),(R (R Z5868 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2950 121),Z7049,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4583 u106 106),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1182,(R Z5530 u93 93),Z1182,Z1182⟩,⟨Z2257,Z6212,Z2257,Z2257⟩,⟨Z3323,(R (R (R Z7448 u28 28) u92 92) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R Z544 u79 79),(R Z4823 u93 93),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5652 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2467 46),Z6500,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3550,(R (R (R Z7743 u28 28) u92 92) u104 104),Z3550,Z3550⟩⟩,⟨⟨Z777,(R Z5271 u106 106),Z777,Z777⟩,⟨Z1787,(R (R (R Z5785 u63 63) u106 106) u127 127),Z1787,Z1787⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6767,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z3801⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4352,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1056,Z5431,Z1056,Z1056⟩,⟨(R u57 Z2086 57),(R Z6012 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7173,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4646 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1219 84),(R Z5566 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2285,Z6272,Z2285,Z2285⟩,⟨Z3378,(R (R (R Z7524 u28 28) u92 92) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z574,(R (R (R Z4867 u63 63) u106 106) u127 127),Z574,Z574⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5687,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2524 57),(R (R (R Z6552 u28 28) u92 92) u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3609,Z7772,Z3609,Z3609⟩⟩,⟨⟨(R Z809 u79 79),Z5301,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u52 Z1830 52),Z5814,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u126 Z2800 126),Z6823,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R (R Z5309 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1835 52),Z5819,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R (R Z6841 u28 28) u92 92) u99 99),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z189,(R (R Z4368 u63 63) u127 127),Z189,Z189⟩,⟨(R Z1075 u93 93),Z5447,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2125 121),Z6036,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3022 57),Z7185,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4664,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,(R Z5572 u93 93),Z1224,Z1224⟩,⟨(R Z2290 u106 106),Z6296,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3386,(R Z7571 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z583,Z4874,Z583,Z583⟩,⟨Z1614,(R (R Z5692 u63 63) u127 127),Z1614,Z1614⟩,⟨(R u121 Z2542 121),(R (R Z6568 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,Z7786,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4035,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z5355,Z897,Z897⟩,⟨(R Z1895 u38 38),Z5839,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2857,Z6871,Z2857,Z2857⟩⟩,⟨⟨(R u102 Z286 102),Z4423,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1123,Z5479,Z1123,Z1123⟩,⟨Z2219,Z6112,Z2219,Z2219⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z7254 u28 28) u92 92),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z454,(R (R Z4706 u63 63) u127 127),Z454,Z454⟩,⟨Z1288,Z5593,Z1288,Z1288⟩,⟨(R Z2345 u110 110),(R Z6376 u99 99),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3446,(R (R Z7633 u28 28) u92 92),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4897 u63 63) u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1658 u92 92),(R Z5756 u106 106),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2611,(R Z6638 u99 99),Z2611,Z2611⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4248,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z945 84),Z5394,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5855,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R (R Z2925 u104 104) u116 116),(R (R Z6961 u28 28) u92 92),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4512 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),Z5506,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2246,Z6180,Z2246,Z2246⟩,⟨(R u126 Z3303 126),(R (R Z7359 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z514,Z4777,Z514,Z514⟩,⟨Z1379,Z5636,Z1379,Z1379⟩,⟨Z2438,(R (R Z6456 u28 28) u92 92),Z2438,Z2438⟩,⟨Z3517,(R (R Z7693 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z710 7),Z5245,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1741,(R Z5774 u106 106),Z1741,Z1741⟩,⟨(R u52 Z2667 52),Z6708,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4311 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z5415,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u71 Z2019 71),Z5964,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),(R (R Z7097 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4603,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1203 u20 20),(R (R Z5548 u93 93) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2262,Z6232,Z2262,Z2262⟩,⟨Z3341,Z7455,Z3341,Z3341⟩⟩,⟨⟨Z550,Z4840,Z550,Z550⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5668 u106 106),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2490,Z6520,Z2490,Z2490⟩,⟨Z3568,(R (R (R Z7750 u28 28) u92 92) u99 99),Z3568,Z3568⟩⟩,⟨⟨Z783,Z5283,Z783,Z783⟩,⟨Z1819,Z5792,Z1819,Z1819⟩,⟨Z2746,Z6806,Z2746,Z2746⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3983,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z5315,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1859,(R (R Z5827 u63 63) u127 127),Z1859,Z1859⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z6845 u28 28) u92 92),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4386 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R (R Z5453 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u46 Z2143 46),Z6052,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z3046 121),Z7196,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4674,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1228,(R Z5578 u93 93),Z1228,Z1228⟩,⟨(R Z2294 u106 106),(R (R Z6310 u28 28) u92 92),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3415,(R (R Z7589 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4882 u63 63) u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1634,(R (R Z5697 u63 63) u127 127),Z1634,Z1634⟩,⟨(R u121 Z2550 121),(R Z6584 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3635,(R (R Z7798 u99 99) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4046 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z903 84),Z5361,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1900 102),Z5843,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2872 u127 127),Z6902,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u78 Z290 78),Z4444,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1127,Z5485,Z1127,Z1127⟩,⟨Z2228,Z6128,Z2228,Z2228⟩,⟨(R u126 Z3195 126),Z7291,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z462 u14 14),Z4715,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5608 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6404,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3470,(R (R (R Z7647 u28 28) u92 92) u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4902 u63 63) u127 127),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u1 Z1672 1),(R Z5762 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2620 52),(R Z6650 u99 99),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4259 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z952 84),Z5398,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1977,Z5860,Z1977,Z1977⟩,⟨(R (R Z2929 u104 104) u116 116),(R (R Z6992 u28 28) u92 92),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4560 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5517 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2250,Z6192,Z2250,Z2250⟩,⟨(R Z3315 u127 127),Z7392,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z522,Z4801,Z522,Z522⟩,⟨(R Z1388 u92 92),(R (R Z5642 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6472,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3527,(R (R (R Z7734 u28 28) u92 92) u99 99),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z719 7),Z5253,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1754,(R (R (R Z5778 u63 63) u106 106) u127 127),Z1754,Z1754⟩,⟨(R u52 Z2672 52),Z6752,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4322,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,(R Z5423 u93 93),Z1032,Z1032⟩,⟨Z2047,Z5980,Z2047,Z2047⟩,⟨(R u121 Z2959 121),(R (R Z7129 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4624,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1208 u20 20),(R Z5552 u93 93),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2268,Z6248,Z2268,Z2268⟩,⟨Z3355,(R Z7474 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z557,(R (R Z4848 u63 63) u127 127),Z557,Z557⟩,⟨Z1553,Z5673,Z1553,Z1553⟩,⟨(R Z2503 u110 110),(R (R Z6536 u28 28) u92 92),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3574,(R (R Z7758 u28 28) u92 92),Z3574,Z3574⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z5291 u63 63) u127 127),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1823,Z5800,Z1823,Z1823⟩,⟨Z2761,(R Z6811 u99 99),Z2761,Z2761⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3999,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R Z5333 u93 93),Z864,Z864⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z5831 u63 63) u127 127),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2837,(R Z6856 u99 99),Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4411 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5467 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2160 u58 58),(R (R Z6064 u28 28) u92 92),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3059 121),Z7201,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4687,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z5584 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2304 46),(R Z6332 u104 104),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3427,(R (R Z7593 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R Z598 u92 92),Z4887,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1642,(R (R Z5701 u63 63) u127 127),Z1642,Z1642⟩,⟨(R u52 Z2564 52),(R Z6602 u99 99),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3645,(R (R Z7823 u99 99) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4194,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z910,(R Z5376 u106 106),Z910,Z910⟩,⟨Z1909,Z5847,Z1909,Z1909⟩,⟨(R Z2877 u127 127),Z6917,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4466 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),Z5492,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2238,(R Z6142 u99 99),Z2238,Z2238⟩,⟨(R u126 Z3201 126),Z7301,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u78 Z477 78),Z4724,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1338 u92 92),(R Z5614 u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2408,Z6416,Z2408,Z2408⟩,⟨Z3488,(R Z7653 u99 99),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z690 78),Z5206,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1703 65),(R Z5766 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,Z6672,Z2652,Z2652⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4275 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),Z5403,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1987 7),(R (R Z5865 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R Z7018 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4575 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z5525 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2254,Z6204,Z2254,Z2254⟩,⟨Z3320,(R (R Z7444 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R Z540 u79 79),Z4810,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1392 u92 92),(R (R Z5649 u63 63) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2459,Z6492,Z2459,Z2459⟩,⟨Z3545,(R (R Z7738 u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z725 7),(R Z5268 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1770,(R (R (R Z5782 u63 63) u106 106) u127 127),Z1770,Z1770⟩,⟨(R u52 Z2680 52),Z6760,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3793⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4334,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1046,(R Z5427 u93 93),Z1046,Z1046⟩,⟨(R Z2054 u38 38),Z5996,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u121 Z2963 121),(R (R Z7133 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4640,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1213 84),(R Z5562 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2276,Z6260,Z2276,Z2276⟩,⟨Z3373,Z7503,Z3373,Z3373⟩⟩,⟨⟨(R Z569 u28 28),(R Z4863 u106 106),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1574,Z5682,Z1574,Z1574⟩,⟨(R u57 Z2509 57),(R (R Z6546 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,(R (R Z7763 u28 28) u92 92),Z3593,Z3593⟩⟩,⟨⟨Z802,Z5296,Z802,Z802⟩,⟨Z1827,(R (R Z5806 u63 63) u127 127),Z1827,Z1827⟩,⟨Z2769,(R (R Z6819 u28 28) u92 92),Z2769,Z2769⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4012 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),(R Z5342 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,Z5835,Z1885,Z1885⟩,⟨(R Z2850 u63 63),(R Z6863 u99 99),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R (R Z4418 u63 63) u93 93) u127 127),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1106,(R (R (R Z5472 u63 63) u106 106) u127 127),Z1106,Z1106⟩,⟨Z2207,(R Z6084 u104 104),Z2207,Z2207⟩,⟨(R u52 Z3079 52),(R (R (R Z7250 u28 28) u92 92) u99 99),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u65 Z431 65),Z4696,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z5589,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2336,Z6360,Z2336,Z2336⟩,⟨Z3437,(R Z7612 u99 99),Z3437,Z3437⟩⟩,⟨⟨(R Z620 u14 14),Z4892,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1654 u92 92),(R (R Z5706 u63 63) u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2605,Z6628,Z2605,Z2605⟩,⟨Z3661,(R Z7831 u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4224,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5381 u63 63) u106 106) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1957 102),(R (R Z5851 u63 63) u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2888,Z6940,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z306 7),Z4486,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R (R Z5498 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,Z6166,Z2242,Z2242⟩,⟨(R u126 Z3208 126),(R (R (R Z7355 u28 28) u92 92) u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4732 u63 63) u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1358,Z5630,Z1358,Z1358⟩,⟨(R Z2427 u63 63),(R Z6432 u104 104),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3501,Z7682,Z3501,Z3501⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5227 u93 93),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1726,(R Z5770 u106 106),Z1726,Z1726⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6688 u104 104),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4303,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5409,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u7 Z1995 7),(R (R Z5870 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),(R (R Z7058 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,(R Z4584 u106 106),Z334,Z334⟩,⟨Z1184,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1184,Z1184⟩,⟨Z2258,(R Z6216 u104 104),Z2258,Z2258⟩,⟨Z3325,(R (R Z7449 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R Z545 u79 79),(R (R (R Z4825 u63 63) u93 93) u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5663 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2469 46),(R Z6506 u99 99),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3551,(R (R Z7744 u28 28) u92 92),Z3551,Z3551⟩⟩,⟨⟨(R Z779 u14 14),(R Z5272 u106 106),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1788,(R Z5786 u106 106),Z1788,Z1788⟩,⟨Z2719,Z6771,Z2719,Z2719⟩,Z3803⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4358,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1070 u93 93),(R Z5433 u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2091 57),Z6016,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7175,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4648 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1220 84),(R Z5567 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2286,(R Z6276 u104 104),Z2286,Z2286⟩,⟨Z3380,(R (R (R Z7526 u28 28) u92 92) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z576,Z4869,Z576,Z576⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5688,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2525 57),(R (R Z6554 u28 28) u92 92),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3613,(R Z7778 u99 99),Z3613,Z3613⟩⟩,⟨⟨Z811,(R (R Z5302 u63 63) u127 127),Z811,Z811⟩,⟨Z1831,(R (R Z5815 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u126 Z2803 126),Z6826,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34123 ok34123)
