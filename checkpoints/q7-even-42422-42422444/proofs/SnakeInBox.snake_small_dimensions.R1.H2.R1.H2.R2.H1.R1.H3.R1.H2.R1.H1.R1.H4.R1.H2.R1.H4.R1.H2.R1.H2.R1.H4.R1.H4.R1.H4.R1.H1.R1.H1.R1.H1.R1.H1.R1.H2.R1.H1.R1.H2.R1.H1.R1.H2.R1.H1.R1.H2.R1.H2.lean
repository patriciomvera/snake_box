import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s29791 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 425995) (lf 155653) (lf 155653)) (node (lf 125355869642914) (lf 918828889097732140) (lf 125355869642914) (lf 125355869642914)) (node (lf 1835208) (lf 1144037459111002208) (lf 1835208) (lf 1835208)) (node (lf 9445854497302812229816) (lf 7231799293808627335180) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 106507) (lf 126452897726548) (lf 106507) (lf 106507)) (node (lf 12953444525) (lf 1026943867054456884) (lf 12953444525) (lf 12953444525)) (node (lf 105785658228184424664121374) (lf 1130507970007253012) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293453) (lf 891813891221798932) (lf 3293453) (lf 3293453))) (node (node (lf 10000416900) (lf 868376) (lf 10000416900) (lf 10000416900)) (node (lf 12953575609) (lf 126459138850916) (lf 12953575609) (lf 12953575609)) (node (lf 9076843046387410583718) (lf 1130514568285077542) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506497) (lf 1044936279357980704) (lf 3506497) (lf 3506497))) (node (node (lf 2080595991) (lf 109961632350236) (lf 2080595991) (lf 2080595991)) (node (lf 12101532535098123534344) (lf 109958277054536) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 202317522370664) (lf 7305577260705321746440) (lf 202317522370664) (lf 202317522370664)) (node (lf 3252619) (lf 8191327254005001420868) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204363) (lf 136347495333899) (lf 1204363) (lf 1204363)) (node (lf 32438747504683) (lf 9150611975841031946284) (lf 32438747504683) (lf 32438747504683)) (node (lf 6376022087) (lf 138003608412254) (lf 6376022087) (lf 6376022087)) (node (lf 2105565) (lf 7969714092754625363980) (lf 2105565) (lf 2105565))) (node (node (lf 112710479093893) (lf 1117015860944044043) (lf 112710479093893) (lf 112710479093893)) (node (lf 1573049) (lf 126456320278586) (lf 1573049) (lf 1573049)) (node (lf 17248821471) (lf 1130511268676403222) (lf 17248821471) (lf 17248821471)) (node (lf 3424537) (lf 8781695095570539806740) (lf 3424537) (lf 3424537))) (node (node (lf 18143619751945) (lf 1117002666804314136) (lf 18143619751945) (lf 18143619751945)) (node (lf 13624729795) (lf 900822187169611834) (lf 13624729795) (lf 13624729795)) (node (lf 991337) (lf 138001998348358) (lf 991337) (lf 991337)) (node (lf 3375437) (lf 1071957877390688292) (lf 3375437) (lf 3375437))) (node (node (lf 8191210140627843104918) (lf 918820091930968092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128106595131529) (lf 112157300260940) (lf 128106595131529) (lf 128106595131529)) (node (lf 811059) (lf 7231844327605877866504) (lf 811059) (lf 811059)) (lf 3539325))) (node (node (node (lf 4630814725) (lf 15033171979) (lf 4630814725) (lf 4630814725)) (node (lf 837765199679471754) (lf 1008908577555300404) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8120901705) (lf 1130512367248523272) (lf 8120901705) (lf 8120901705)) (node (lf 141304358887615) (lf 828744804740546580) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 95668115947654) (lf 1116978477548142616) (lf 95668115947654) (lf 95668115947654)) (node (lf 1126004372998078634) (lf 123158724870216) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15369789603) (lf 909811795379175450) (lf 15369789603) (lf 15369789603)) (node (lf 3309863) (lf 882806692101259286) (lf 3309863) (lf 3309863))) (node (node (lf 102815008776339) (lf 123151745499160) (lf 102815008776339) (lf 102815008776339)) (node (lf 125907840311491) (lf 1144016568390074426) (lf 125907840311491) (lf 125907840311491)) (node (lf 109412288176133265261412394) (lf 1103512763341062206) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3473755) (lf 8191246172719034187814) (lf 3473755) (lf 3473755))) (node (node (lf 1008911880453079196) (lf 8486511165991677591580) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 99740291233317385855918090) (lf 136347495645268) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859763) (lf 891813890416492552) (lf 1859763) (lf 1859763)) (lf 1138712))) (node (node (node (lf 1122439) (lf 1116994970222804999) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 1008918473160097844) (lf 3154468903) (lf 3154468903)) (node (lf 136354476007624) (lf 138001058463756) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227907) (lf 7969714097152671875092) (lf 3227907) (lf 3227907))) (node (node (lf 14161207443) (lf 5637570584) (lf 14161207443) (lf 14161207443)) (node (lf 140200686117039) (lf 15301640276) (lf 140200686117039) (lf 140200686117039)) (node (lf 9003074085041038983332) (lf 1130534359092019232) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473717) (lf 7453250302382673575962) (lf 3473717) (lf 3473717))) (node (node (lf 86322065875085) (lf 774704901304713244) (lf 86322065875085) (lf 86322065875085)) (node (lf 109964519030918) (lf 8486511185782886891584) (lf 109964519030918) (lf 109964519030918)) (node (lf 130307430383788) (lf 1130534362850115672) (lf 130307430383788) (lf 130307430383788)) (node (lf 3457383) (lf 999906881764573252) (lf 3457383) (lf 3457383))) (node (node (lf 15235080355) (lf 109962706092076) (lf 15235080355) (lf 15235080355)) (node (lf 13758931085) (lf 1117015860944044122) (lf 13758931085) (lf 13758931085)) (node (lf 17114800375) (lf 8781695088973470040072) (lf 17114800375) (lf 17114800375)) (lf 85771235524636)))) (node (node (node (node (lf 548883) (lf 112155286732811) (lf 548883) (lf 548883)) (node (lf 125355869642884) (lf 1026915279752036396) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107586627) (lf 9371981942711529554020) (lf 6107586627) (lf 6107586627)) (node (lf 1040507) (lf 6272586616372495335436) (lf 1040507) (lf 1040507))) (node (node (lf 1155211) (lf 139647037456468) (lf 1155211) (lf 1155211)) (node (lf 1573036) (lf 125351439925300) (lf 1573036) (lf 1573036)) (node (lf 139653010940062) (lf 1130514567077117972) (lf 139653010940062) (lf 139653010940062)) (node (lf 3260687) (lf 1044936278552674324) (lf 3260687) (lf 3260687))) (node (node (lf 10256524826167014998022) (lf 1008908577555300376) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 17248559289) (lf 15435907174) (lf 17248559289) (lf 17248559289)) (node (lf 7047274597) (lf 138001058709546) (lf 7047274597) (lf 7047274597)) (node (lf 3195205) (lf 8560172043696106668064) (lf 3195205) (lf 3195205))) (node (node (lf 6375596055) (lf 125354795368476) (lf 6375596055) (lf 6375596055)) (node (lf 128106595147973) (lf 1008916274808094792) (lf 128106595147973) (lf 128106595147973)) (node (lf 24696946792) (lf 5903633718300100444168) (lf 24696946792) (lf 24696946792)) (node (lf 3449251) (lf 8781560015069509140550) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 12482723851) (lf 1597587) (lf 1597587)) (node (lf 58827831861283) (lf 12885426228) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375923735) (lf 1130484879457419272) (lf 6375923735) (lf 6375923735)) (node (lf 1153058959936815324) (lf 999900281742016524) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 918820095354028164) (lf 1144040758250029158) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16644571321) (lf 109964048269376) (lf 16644571321) (lf 16644571321)) (node (lf 15101304993) (lf 1130525562327777302) (lf 15101304993) (lf 15101304993)) (node (lf 3244315) (lf 7231844335302459260950) (lf 3244315) (lf 3244315))) (node (node (lf 10330573015638421438472) (lf 1026932871938015256) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 15235375299) (lf 102260621869114) (lf 15235375299) (lf 15235375299)) (node (lf 136904835915977) (lf 138003206307928) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391829) (lf 8191327236412815376420) (lf 3391829) (lf 3391829))) (node (node (lf 53330676293661) (lf 1026906483659014172) (lf 53330676293661) (lf 53330676293661)) (node (lf 128107668906121) (lf 1117004865827717196) (lf 128107668906121) (lf 128107668906121)) (node (lf 2056437) (lf 828752500516749320) (lf 2056437) (lf 2056437)) (lf 3441023))) (node (node (node (lf 13221568645) (lf 15435874315) (lf 13221568645) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 1008911876090232884) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526963769429) (lf 1103509461182251016) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445881521099733975230) (lf 8559964871516177481748) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1204243) (lf 900814488306286616) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 136352864600136) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 1130534358689366042) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162411) (lf 1044936278686892054) (lf 3162411) (lf 3162411))) (node (node (lf 837755303000948874) (lf 136347495645208) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 125907840311429) (lf 8412634137495366893632) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742821) (lf 1103509465208782916) (lf 7315742821) (lf 7315742821)) (node (lf 3318163) (lf 8781695105466144456742) (lf 3318163) (lf 3318163))) (node (node (lf 2885984291) (lf 9371981903129110954012) (lf 2885984291) (lf 2885984291)) (node (lf 112163810721930) (lf 1144037459110920276) (lf 112163810721930) (lf 112163810721930)) (node (lf 958565) (lf 1071957875511640072) (lf 958565) (lf 958565)) (lf 9060384792))) (node (node (node (lf 1122313) (lf 1008911876090232843) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 6040485940) (lf 7449468967) (lf 7449468967)) (node (lf 12765696389844703002650) (lf 1130514566540247052) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3350935) (lf 7010501419716539875348) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 7113965592) (lf 1220629) (lf 1220629)) (node (lf 864796144299262110) (lf 17046683732) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731273252903) (lf 1130507971080994852) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391803) (lf 828752502127362080) (lf 3391803) (lf 3391803))) (node (node (lf 121506840682637) (lf 9371720694350722990108) (lf 121506840682637) (lf 121506840682637)) (node (lf 126457193447558) (lf 9371972915721065496640) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449960527) (lf 5682227753418909384712) (lf 7449960527) (lf 7449960527)) (node (lf 3457387) (lf 1044943977549987910) (lf 3457387) (lf 3457387))) (node (node (lf 3557072931) (lf 125355869110316) (lf 3557072931) (lf 3557072931)) (node (lf 8707854107422429315212) (lf 126450951569498) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2039929) (lf 6051198665889813790732) (lf 2039929) (lf 2039929)) (lf 85771235786780)))) (node (node (node (node (lf 1138821) (lf 9060433972) (lf 1138821) (lf 1138821)) (node (lf 126455045701766) (lf 94565114265644) (lf 126455045701766) (lf 126455045701766)) (node (lf 12544308436063486623812) (lf 9372063008604333998182) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2089211) (lf 7453178237092054122508) (lf 2089211) (lf 2089211))) (node (node (lf 1155085) (lf 7114276875) (lf 1155085) (lf 1155085)) (node (lf 3557187603) (lf 1144040757645852724) (lf 3557187603) (lf 3557187603)) (node (lf 53332690018337) (lf 1130491477466808342) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227925) (lf 8191237155624174780436) (lf 3227925) (lf 3227925))) (node (node (lf 10604437638) (lf 105559156588568) (lf 10604437638) (lf 10604437638)) (node (lf 1597507) (lf 17046683754) (lf 1597507) (lf 1597507)) (node (lf 860263) (lf 1130514568553513002) (lf 860263) (lf 860263)) (node (lf 3211591) (lf 8781695102167609573408) (lf 3211591) (lf 3211591))) (node (node (lf 12819112095) (lf 139648446742556) (lf 12819112095) (lf 12819112095)) (node (lf 128107668906183) (lf 9150611991234194735176) (lf 128107668906183) (lf 128107668906183)) (node (lf 1007735) (lf 7305586267904576503816) (lf 1007735) (lf 1007735)) (node (lf 3187075) (lf 8781650087062056714310) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 13422878792) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 737332) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1777753) (lf 1130491476527284232) (lf 1777753) (lf 1777753)) (node (lf 69826975096895) (lf 7453376395475658784780) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 385041) (lf 1144050653854679160) (lf 385041) (lf 385041)) (node (lf 32439015923739) (lf 125357211287616) (lf 32439015923739) (lf 32439015923739)) (node (lf 17248821409) (lf 1130493676758532122) (lf 17248821409) (lf 17248821409)) (node (lf 3490077) (lf 828752501456273430) (lf 3490077) (lf 3490077))) (node (node (lf 50031738724379) (lf 1144026463994478616) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 1035930175722438714) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117020816129425608) (lf 138004280049768) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539285) (lf 882806693175001126) (lf 3539285) (lf 3539285))) (node (node (lf 87046201075363972919820312) (lf 1144000075715477532) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 58829174317131) (lf 1026932872340865100) (lf 58829174317131) (lf 58829174317131)) (node (lf 2056439) (lf 8781388844198808289288) (lf 2056439) (lf 2056439)) (lf 9059893259))) (node (node (node (lf 11074183301) (lf 1138794) (lf 11074183301) (lf 11074183301)) (node (lf 11611234469) (lf 918844280247222324) (lf 11611234469) (lf 11611234469)) (node (lf 53332287234073) (lf 1130484879725854732) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249067233) (lf 7305604288900155785236) (lf 17249067233) (lf 17249067233))) (node (node (lf 3422773267) (lf 1008900880973791256) (lf 3422773267) (lf 3422773267)) (node (lf 69823216705583) (lf 123158993305676) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108474425541) (lf 134702523744288) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375405) (lf 8191327228716233981974) (lf 3375405) (lf 3375405))) (node (node (lf 18143888236557) (lf 1117015860944044056) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026930679425286276) (lf 1116998268757901376) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893005) (lf 1103509465343000646) (lf 893005) (lf 893005)) (node (lf 3490145) (lf 882809992917844030) (lf 3490145) (lf 3490145))) (node (node (lf 3422904355) (lf 837764092583641132) (lf 3422904355) (lf 3422904355)) (node (lf 1495254455082893380) (lf 126450951569492) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2007269) (lf 8191237149027105013768) (lf 2007269) (lf 2007269)) (lf 123154362794008))) (node (node (node (lf 4899151881) (lf 1008916276754251848) (lf 4899151881) (lf 4899151881)) (node (lf 1564847) (lf 7114227764) (lf 1564847) (lf 1564847)) (node (lf 15101304989) (lf 1130488178797658132) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 8560027921910960783380) (lf 3178761) (lf 3178761))) (node (node (lf 46731190542357) (lf 12885426200) (lf 46731190542357) (lf 46731190542357)) (node (lf 1144019871287591070) (lf 868442) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 131407277777095) (lf 1103509463061299236) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244351) (lf 828753601639006240) (lf 3244351) (lf 3244351))) (node (node (lf 990879889489084556) (lf 85767544537116) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 40136939708425) (lf 109957203263560) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324303) (lf 5534689829625983565832) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408241) (lf 1044953873154637912) (lf 3408241) (lf 3408241))) (node (node (lf 6778363941) (lf 8412553061706957799468) (lf 6778363941) (lf 6778363941)) (node (lf 6375989319) (lf 139646433312858) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988130267224) (lf 7010429357724455305228) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 11543085067)))) (node (node (node (node (lf 1138823) (lf 125351036878859) (lf 1138823) (lf 1138823)) (node (lf 7046750217) (lf 1008900881645305900) (lf 7046750217) (lf 7046750217)) (node (lf 12544308436063486509076) (lf 137999716098084) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056429) (lf 6051252709085342334988) (lf 2056429) (lf 2056429))) (node (node (lf 80999653353768227677749252) (lf 139646433181707) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387172460461703204) (lf 12482936890) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 193520556769312) (lf 134702523662358) (lf 193520556769312) (lf 193520556769312)) (node (lf 3227927) (lf 8560181044298291658772) (lf 3227927) (lf 3227927))) (node (node (lf 48929945346069) (lf 109956800512024) (lf 48929945346069) (lf 48929945346069)) (node (lf 5570650179) (lf 9150449853951027707962) (lf 5570650179) (lf 5570650179)) (node (lf 860261) (lf 1130534359763107882) (lf 860261) (lf 860261)) (node (lf 3457353) (lf 882806693040783396) (lf 3457353) (lf 3457353))) (node (node (lf 14966579355) (lf 8412580074508629049372) (lf 14966579355) (lf 14966579355)) (node (lf 15638012101) (lf 1144024264971468872) (lf 15638012101) (lf 15638012101)) (node (lf 1007715) (lf 5903651732698609958920) (lf 1007715) (lf 1007715)) (node (lf 3416479) (lf 8781695136252470034526) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 1106010) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 868404) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973385241) (lf 134702523547656) (lf 5973385241) (lf 5973385241)) (node (lf 14093884496544902398014) (lf 8781559983183671934988) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1433739) (lf 85767946993688) (lf 1433739) (lf 1433739)) (node (lf 11585104749883086422042) (lf 139650862661696) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7181475939) (lf 1130507970409906202) (lf 7181475939) (lf 7181475939)) (node (lf 3244321) (lf 828753600967917590) (lf 3244321) (lf 3244321))) (node (node (lf 85232590957989897410068490) (lf 126450682986520) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926090784102505085681668) (lf 1026922976736215098) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076801099) (lf 1130514569895690302) (lf 61030076801099) (lf 61030076801099)) (node (lf 3277145) (lf 999900283486847014) (lf 3277145) (lf 3277145))) (node (node (lf 123708011454623) (lf 85769021243420) (lf 123708011454623) (lf 123708011454623)) (node (lf 58829979639883) (lf 9372062994310682837068) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056419) (lf 7969759126551875895304) (lf 2056419) (lf 2056419)) (lf 85771235328024))) (node (node (node (lf 73735) (lf 17046757502) (lf 73735) (lf 73735)) (node (lf 15906218149) (lf 1026930672914726964) (lf 15906218149) (lf 15906218149)) (node (lf 136904298930377) (lf 1130493675819008012) (lf 136904298930377) (lf 136904298930377)) (node (lf 17248821441) (lf 6125039689778361270292) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013707411) (lf 1144008871808172056) (lf 12013707411) (lf 12013707411)) (node (lf 11732696719070832476190) (lf 136353133035596) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9003074085041039229124) (lf 1130512368859136032) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522861) (lf 828750302701420570) (lf 3522861) (lf 3522861))) (node (node (lf 1279038238836817932) (lf 1144039658134208536) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5302198343) (lf 105560230543424) (lf 5302198343) (lf 5302198343)) (node (lf 7315497005) (lf 1130525565817438282) (lf 7315497005) (lf 7315497005)) (node (lf 3424613) (lf 1044939579503476798) (lf 3424613) (lf 3424613))) (node (node (lf 12013838499) (lf 1008900880973856812) (lf 12013838499) (lf 12013838499)) (node (lf 15906480331) (lf 1144050653250650196) (lf 15906480331) (lf 15906480331)) (node (lf 991351) (lf 8560181037701221892104) (lf 991351) (lf 991351)) (lf 139646432641031))) (node (node (node (lf 109960357789828) (lf 112157300195339) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452267) (lf 125351037190196) (lf 16040452267) (lf 16040452267)) (node (lf 6510338139) (lf 1130496974890811412) (lf 6510338139) (lf 6510338139)) (node (lf 3178765) (lf 8191102047635353419796) (lf 3178765) (lf 3178765))) (node (node (lf 83418980732527781374738436) (lf 737304) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 175926223028256) (lf 126458870415456) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608413863) (lf 138001058676774) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375425) (lf 882806692772347936) (lf 3375425) (lf 3375425))) (node (node (lf 2214846491) (lf 1116978477548339228) (lf 2214846491) (lf 2214846491)) (node (lf 57730333745221) (lf 1117002666804412488) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040902830) (lf 6124985639985762959368) (lf 16040902830) (lf 16040902830)) (node (lf 3506545) (lf 1071984267011932264) (lf 3506545) (lf 3506545))) (node (node (lf 55528894341157) (lf 9150449846254446313516) (lf 55528894341157) (lf 55528894341157)) (node (lf 15034056904) (lf 1035951066711900256) (lf 15034056904) (lf 15034056904)) (node (lf 141303956185305) (lf 7969660049559096819724) (lf 141303956185305) (lf 141303956185305)) (lf 94565113888779))))) (node (node (node (node (node (lf 548869) (lf 1138740) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 9150503889449974857772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 696403) (lf 9372063005305799114848) (lf 696403) (lf 696403)) (node (lf 9187586568371679461560) (lf 7453160222693544607756) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 221195) (lf 7114227723) (lf 221195) (lf 221195)) (node (lf 12886327468) (lf 123152416636980) (lf 12886327468) (lf 12886327468)) (node (lf 140202833862815) (lf 1103489670777962516) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162383) (lf 909828289731313684) (lf 3162383) (lf 3162383))) (node (node (lf 85771907383428) (lf 16643981336) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691389089) (lf 15301689444) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076870068535266164902) (lf 1130525563401519142) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522881) (lf 1071957877122252832) (lf 3522881) (lf 3522881))) (node (node (lf 4228112411) (lf 10469670940) (lf 4228112411) (lf 4228112411)) (node (lf 12101532535098123517960) (lf 1117002666804461640) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 202317522370664) (lf 7969660047360073564168) (lf 202317522370664) (lf 202317522370664)) (node (lf 3375481) (lf 8560262135479863541828) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335435) (lf 139647037456436) (lf 1335435) (lf 1335435)) (node (lf 58827026571307) (lf 1116987273641803820) (lf 58827026571307) (lf 58827026571307)) (node (lf 6376022039) (lf 138004682154094) (lf 6376022039) (lf 6376022039)) (node (lf 2007277) (lf 7453223273088327909388) (lf 2007277) (lf 2007277))) (node (node (lf 112711552835717) (lf 1144037459715145824) (lf 112711552835717) (lf 112711552835717)) (node (lf 16644571321) (lf 12483117114) (lf 16644571321) (lf 16644571321)) (node (lf 15101321377) (lf 1130512368188047382) (lf 15101321377) (lf 15101321377)) (node (lf 3522841) (lf 6051252714582900473878) (lf 3522841) (lf 3522841))) (node (node (lf 48930482233365) (lf 1144024264971190296) (lf 48930482233365) (lf 48930482233365)) (node (lf 14161600707) (lf 918836584605384762) (lf 14161600707) (lf 14161600707)) (node (lf 860233) (lf 138002266783818) (lf 860233) (lf 860233)) (node (lf 3457357) (lf 7969876235535350530084) (lf 3457357) (lf 3457357))) (node (node (lf 1318945) (lf 918820093004709916) (lf 1318945) (lf 1318945)) (node (lf 15638143177) (lf 1117004865827668044) (lf 15638143177) (lf 15638143177)) (node (lf 679987) (lf 7305631303900850290696) (lf 679987) (lf 679987)) (lf 3359103))) (node (node (node (lf 9463472261) (lf 15033524320) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 1116994970222805044) (lf 1417261) (lf 1417261)) (node (lf 5973286937) (lf 1130514566271811592) (lf 5973286937) (lf 5973286937)) (node (lf 140203773386943) (lf 7305586274501646270484) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1140957193) (lf 1144000075715018776) (lf 1140957193) (lf 1140957193)) (node (lf 1126004372998078618) (lf 125357748158536) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1035953273856082082) (lf 1130514567479771162) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408169) (lf 891813891356016662) (lf 3408169) (lf 3408169))) (node (node (lf 6862900449933387776138) (lf 125351037190168) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907840344261) (lf 9372062984415078187066) (lf 125907840344261) (lf 125907840344261)) (node (lf 109412288167125515646877738) (lf 1130534361105285182) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3490139) (lf 8191327237512327004198) (lf 3490139) (lf 3490139))) (node (node (lf 123158188531870) (lf 1026906484061798428) (lf 123158188531870) (lf 123158188531870)) (node (lf 99740291233317385788735498) (lf 1026943867054456916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 972878683709308936) (lf 1728691) (lf 1728691)) (lf 102258473893899))) (node (node (node (lf 1237127) (lf 1144016568994218042) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 112157300195380) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 1130507969470382092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 8560009907512451268628) (lf 3260675) (lf 3260675))) (node (node (lf 12013756563) (lf 6040223768) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117023) (lf 15435874388) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892455) (lf 1130496975964553252) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 999900282681540634) (lf 3506485) (lf 3506485))) (node (node (lf 121506572230797) (lf 774704903452196892) (lf 121506572230797) (lf 121506572230797)) (node (lf 1035937878814244998) (lf 1008911876761583680) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 1130534363252768862) (lf 1957999) (lf 1957999)) (node (lf 3359083) (lf 1071964475802632260) (lf 3359083) (lf 3359083))) (node (node (lf 12013887651) (lf 11543412780) (lf 12013887651) (lf 12013887651)) (node (lf 14832738445) (lf 1144037459110920282) (lf 14832738445) (lf 14832738445)) (node (lf 16712130791) (lf 5534689831825006821388) (lf 16712130791) (lf 16712130791)) (lf 10470088732)))) (node (node (node (node (lf 548899) (lf 9060384820) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 94565114216492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107586579) (lf 1117018059967381604) (lf 6107586579) (lf 6107586579)) (node (lf 1007723) (lf 828747003226963980) (lf 1007723) (lf 1007723))) (node (node (lf 1269899) (lf 125351037190155) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 1117018059967332404) (lf 1466419) (lf 1466419)) (node (lf 139653010940062) (lf 1130525562193559572) (lf 139653010940062) (lf 139653010940062)) (node (lf 3293455) (lf 1071957876316946452) (lf 3293455) (lf 3293455))) (node (node (lf 86871553228934) (lf 102261695397912) (lf 86871553228934) (lf 86871553228934)) (node (lf 141300197695649) (lf 136354877866086) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047274597) (lf 1130507971483648042) (lf 7047274597) (lf 7047274597)) (node (lf 3227973) (lf 7969885240535582031904) (lf 3227973) (lf 3227973))) (node (node (lf 6375858207) (lf 126454307012636) (lf 6375858207) (lf 6375858207)) (node (lf 14564270279) (lf 9371954905720602493000) (lf 14564270279) (lf 14564270279)) (node (lf 974965) (lf 6051207670890045292552) (lf 974965) (lf 974965)) (node (lf 3473785) (lf 8191327255104513048646) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597603) (lf 12483387450) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 13422362676) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7986733079) (lf 1103464381204840456) (lf 7986733079) (lf 7986733079)) (node (lf 2089087) (lf 1044936278015803404) (lf 2089087) (lf 2089087))) (node (node (lf 918828891447050372) (lf 1144040757645852683) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1531963) (lf 12885590080) (lf 1531963) (lf 1531963)) (node (lf 17248821465) (lf 1130531059885998102) (lf 17248821465) (lf 17248821465)) (node (lf 3277083) (lf 7305631311597431685142) (lf 3277083) (lf 3277083))) (node (node (lf 1269787) (lf 1035940071326973976) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 102261695610938) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 138003608961118) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424597) (lf 8781695104366632828964) (lf 3424597) (lf 3424597))) (node (node (lf 53330676293657) (lf 1035913683047972892) (lf 53330676293657) (lf 53330676293657)) (node (lf 8560262138234951729288) (lf 1008918473831350348) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2007267) (lf 7231862342004387381256) (lf 2007267) (lf 2007267)) (lf 3473791))) (node (node (node (lf 10000375941) (lf 868359) (lf 10000375941) (lf 10000375941)) (node (lf 1351139264859291660) (lf 1035933474257109044) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 53332287332377) (lf 1130531058946473992) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445881521099197104318) (lf 6051225691885624573972) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1543675923) (lf 918828887084204056) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244527) (lf 139651399532616) (lf 35738356244527) (lf 35738356244527)) (node (lf 107598678076773038304280612) (lf 1130493677161185312) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195179) (lf 1071957876451164182) (lf 3195179) (lf 3195179))) (node (node (lf 837756402512576650) (lf 139646433181720) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1026932878649893058) (lf 918839884214009920) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315742797) (lf 1130534361507938372) (lf 7315742797) (lf 7315742797)) (node (lf 3375457) (lf 909828291207708714) (lf 3375457) (lf 3375457))) (node (node (lf 2886000675) (lf 1144000075715657756) (lf 2886000675) (lf 2886000675)) (node (lf 13624688778) (lf 125351439925332) (lf 13624688778) (lf 13624688778)) (node (lf 958549) (lf 7969849198544423469064) (lf 958549) (lf 958549)) (lf 9328820248))) (node (node (node (lf 4899020805) (lf 1116998269764829248) (lf 4899020805) (lf 4899020805)) (node (lf 7449600047) (lf 123151745450036) (lf 7449600047) (lf 7449600047)) (node (lf 12765696389844702937114) (lf 1130525561656688652) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3482023) (lf 7305649324896429572116) (lf 3482023) (lf 3482023))) (node (node (lf 29139004465171) (lf 136347495333912) (lf 29139004465171) (lf 29139004465171)) (node (lf 1144019871287689390) (lf 15033172058) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 56631493189671) (lf 1130512369127571492) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440955) (lf 7305649331493499338784) (lf 3440955) (lf 3440955))) (node (node (lf 121506572181645) (lf 10469408796) (lf 121506572181645) (lf 121506572181645)) (node (lf 1646665) (lf 9371981922920320254016) (lf 1646665) (lf 1646665)) (node (lf 8523735143) (lf 5903588682303826657288) (lf 8523735143) (lf 8523735143)) (node (lf 3539307) (lf 1071965575314260038) (lf 3539307) (lf 3539307))) (node (node (lf 6778298403) (lf 126455380754476) (lf 6778298403) (lf 6778298403)) (node (lf 5302214727) (lf 1117019159478976602) (lf 5302214727) (lf 5302214727)) (node (lf 13872496543863466164312) (lf 6124985642184786214924) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 85767946993675)))) (node (node (node (node (lf 1204357) (lf 6040223755) (lf 1204357) (lf 1204357)) (node (lf 126455515504774) (lf 1116987273641672748) (lf 126455515504774) (lf 126455515504774)) (node (lf 12544308436063486623764) (lf 1144050653250650218) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056379) (lf 7969687071156861091852) (lf 2056379) (lf 2056379))) (node (node (lf 42333143965709) (lf 9329000538) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550824099) (lf 136347495776308) (lf 12550824099) (lf 12550824099)) (node (lf 193520556818520) (lf 1130493676490096662) (lf 193520556818520) (lf 193520556818520)) (node (lf 3326229) (lf 8560172037099036901396) (lf 3326229) (lf 3326229))) (node (node (lf 86871553228934) (lf 1026926274868150296) (lf 86871553228934) (lf 86871553228934)) (node (lf 4765294659) (lf 139654620758136) (lf 4765294659) (lf 4765294659)) (node (lf 8121032807) (lf 1130522265135022122) (lf 8121032807) (lf 8121032807)) (node (lf 3227975) (lf 828753601907441700) (lf 3227975) (lf 3227975))) (node (node (lf 14966595743) (lf 8412553052910864777244) (lf 14966595743) (lf 14966595743)) (node (lf 119310502125705) (lf 1035937872572366920) (lf 119310502125705) (lf 119310502125705)) (node (lf 974947) (lf 7969669054559328321544) (lf 974947) (lf 974947)) (node (lf 3219847) (lf 8781695125257353756746) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 1106004) (lf 1409359877) (lf 1409359877)) (node (lf 102816082665643) (lf 15033172020) (lf 102816082665643) (lf 102816082665643)) (node (lf 6510288981) (lf 1130493675550572552) (lf 6510288981) (lf 6510288981)) (node (lf 69826438225983) (lf 7969903243938975268876) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 647215) (lf 774704900767711256) (lf 647215) (lf 647215)) (node (lf 11585104751532957909034) (lf 126456722931776) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9445746397716005191840) (lf 1130494776270176282) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522845) (lf 7231862349700968775702) (lf 3522845) (lf 3522845))) (node (node (lf 85231410240267290920763402) (lf 6040485912) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505183301) (lf 102261695660090) (lf 55530505183301) (lf 55530505183301)) (node (lf 136355080093896) (lf 138004682702958) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359063) (lf 891813892429758502) (lf 3359063) (lf 3359063))) (node (node (lf 87046201075363972919787536) (lf 1008892084881145884) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 50032947060803) (lf 9150611993433217990732) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023651) (lf 828753600028393480) (lf 2023651) (lf 2023651)) (lf 85771235328007))) (node (node (node (lf 13221666949) (lf 16644104312) (lf 13221666949) (lf 13221666949)) (node (lf 11611234445) (lf 109956800512052) (lf 11611234445) (lf 11611234445)) (node (lf 66526963769369) (lf 1130485979237498892) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249067201) (lf 7969687075554907602964) (lf 17249067201) (lf 17249067201))) (node (node (lf 5570256915) (lf 1026915279751708696) (lf 5570256915) (lf 5570256915)) (node (lf 11732417495893935505438) (lf 125358016593996) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 130307766132933) (lf 138001058627616) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391789) (lf 8781695096670051434518) (lf 3391789) (lf 3391789))) (node (node (lf 15944730714125) (lf 1144037459110920216) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878448541828) (lf 1008911876090445888) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 892973) (lf 1130531063107223622) (lf 892973) (lf 892973)) (node (lf 3514795) (lf 891817192172601406) (lf 3514795) (lf 3514795))) (node (node (lf 6644129827) (lf 918828887084269612) (lf 6644129827) (lf 6644129827)) (node (lf 1495254455082893324) (lf 1144040757645852756) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2023543) (lf 8560172030501967134728) (lf 2023543) (lf 2023543)) (lf 126452897726488))) (node (node (node (lf 79791760533807327459983364) (lf 1117002667811340360) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1958063) (lf 136347495596084) (lf 1958063) (lf 1958063)) (node (lf 14832738461) (lf 1130491477332590612) (lf 14832738461) (lf 14832738461)) (node (lf 3211529) (lf 828753600833699860) (lf 3211529) (lf 3211529))) (node (node (lf 46732801155093) (lf 13422362648) (lf 46732801155093) (lf 46732801155093)) (node (lf 1144019321196232862) (lf 16643981402) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 131407277777063) (lf 1130534359360454692) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277119) (lf 7305658338692754096160) (lf 3277119) (lf 3277119))) (node (node (lf 990878240020267148) (lf 85767947190300) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57730333745223) (lf 1008916274136907848) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826438291535) (lf 5682263782215928414216) (lf 69826438291535) (lf 69826438291535)) (node (lf 3441009) (lf 1071975470918910040) (lf 3441009) (lf 3441009))) (node (node (lf 3557072901) (lf 9150422824656682041388) (lf 3557072901) (lf 3557072901)) (node (lf 7449731143) (lf 1144050653250650202) (lf 7449731143) (lf 7449731143)) (node (lf 136905775456473) (lf 7231790286609372577804) (lf 136905775456473) (lf 136905775456473)) (lf 918828887084204043)))) (node (node (node (node (lf 1204359) (lf 126452897726516) (lf 1204359) (lf 1204359)) (node (lf 7046733833) (lf 9150593961442522431532) (lf 7046733833) (lf 7046733833)) (node (lf 6376071239) (lf 137999850315814) (lf 6376071239) (lf 6376071239)) (node (lf 2056413) (lf 6125039685380314759180) (lf 2056413) (lf 2056413))) (node (node (lf 81000833945388945089052676) (lf 139647305891930) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387172460461703188) (lf 12482986042) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101321437) (lf 138001058545686) (lf 15101321437) (lf 15101321437)) (node (lf 3277079) (lf 8191327227616722354196) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768329) (lf 1008916274136809496) (lf 18143619768329) (lf 18143619768329)) (node (lf 6644392003) (lf 7527172404258653405242) (lf 6644392003) (lf 6644392003)) (node (lf 8121032805) (lf 138001461477438) (lf 8121032805) (lf 8121032805)) (node (lf 3162443) (lf 972878685588357156) (lf 3162443) (lf 3162443))) (node (node (lf 12819095703) (lf 8486367050803601473564) (lf 12819095703) (lf 12819095703)) (node (lf 13490495625) (lf 112156226519116) (lf 13490495625) (lf 13490495625)) (node (lf 1007699) (lf 6051252706886319079432) (lf 1007699) (lf 1007699)) (lf 3441021))) (node (node (node (lf 2483134469) (lf 737291) (lf 2483134469) (lf 2483134469)) (node (lf 783720904639398026) (lf 16643981364) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6510288969) (lf 138001058430984) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544365527102) (lf 8781695091172493295628) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1302663) (lf 1026906483658555416) (lf 1302663) (lf 1302663)) (node (lf 105015911276715) (lf 112163608428616) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181492323) (lf 1130511268944838682) (lf 7181492323) (lf 7181492323)) (node (lf 3277089) (lf 7231871356900223533078) (lf 3277089) (lf 3277089))) (node (node (lf 87421711769747) (lf 7114227736) (lf 87421711769747) (lf 87421711769747)) (node (lf 97926681079912863791333380) (lf 9150611983537613340730) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076604459) (lf 1130522266477199422) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359067) (lf 1044936279760633894) (lf 3359067) (lf 3359067))) (node (node (lf 123708011454621) (lf 1116978477548650524) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829979607107) (lf 123151745499220) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 8781415865796572561416) (lf 2056403) (lf 2056403)) (lf 9060122648))) (node (node (node (lf 188423) (lf 102263910252602) (lf 188423) (lf 188423)) (node (lf 15906218125) (lf 1144024264971190324) (lf 15906218125) (lf 15906218125)) (node (lf 15034163400) (lf 1130494775330652172) (lf 15034163400) (lf 15034163400)) (node (lf 3187075) (lf 828750302298767380) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 426008) (lf 14161191059) (lf 14161191059)) (node (lf 106115691405487) (lf 139651667968076) (lf 106115691405487) (lf 106115691405487)) (node (lf 9003074085041039229092) (lf 1130514567882424352) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375413) (lf 7305631313796454940698) (lf 3375413) (lf 3375413))) (node (node (lf 88521223397525) (lf 126450951569432) (lf 88521223397525) (lf 88521223397525)) (node (lf 6912811079) (lf 1116998268757950528) (lf 6912811079) (lf 6912811079)) (node (lf 15906676941) (lf 1130534361910591562) (lf 15906676941) (lf 15906676941)) (node (lf 3457381) (lf 1071961177267748926) (lf 3457381) (lf 3457381))) (node (node (lf 15235063971) (lf 1026915279751774252) (lf 15235063971) (lf 15235063971)) (node (lf 13758980237) (lf 1026943867054456922) (lf 13758980237) (lf 13758980237)) (node (lf 8523800679) (lf 8191327221019652587528) (lf 8523800679) (lf 8523800679)) (lf 139647037456408))) (node (node (node (lf 13422895238) (lf 1117004865827602439) (lf 13422895238) (lf 13422895238)) (node (lf 12819226791) (lf 7114276916) (lf 12819226791) (lf 12819226791)) (node (lf 69825498701915) (lf 134702523645972) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 8560036929110215540756) (lf 3195149) (lf 3195149))) (node (node (lf 85771907383428) (lf 15033171992) (lf 85771907383428) (lf 85771907383428)) (node (lf 175926223028256) (lf 15033253984) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143297191) (lf 1130507971215212582) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408193) (lf 891813892027105312) (lf 3408193) (lf 3408193))) (node (node (lf 2214846487) (lf 1144000075715215388) (lf 2214846487) (lf 2214846487)) (node (lf 48933166948361) (lf 1144024264971288648) (lf 48933166948361) (lf 48933166948361)) (node (lf 17047609518) (lf 828743704423596040) (lf 17047609518) (lf 17047609518)) (node (lf 3539313) (lf 8191237178713918963774) (lf 3539313) (lf 3539313))) (node (node (lf 125905692565667) (lf 918828887621337132) (lf 125905692565667) (lf 125905692565667)) (node (lf 15034056904) (lf 9150621011627589025888) (lf 15034056904) (lf 15034056904)) (node (lf 136904835801273) (lf 8191020978444014092300) (lf 136904835801273) (lf 136904835801273)) (lf 1116987273641295879))))) (node (node (node (node (node (lf 155655) (lf 105557411659787) (lf 155655) (lf 155655)) (node (lf 125355399856260) (lf 94564040474668) (lf 125355399856260) (lf 125355399856260)) (node (lf 6107603027) (lf 1035953265735155812) (lf 6107603027) (lf 6107603027)) (node (lf 9445854496202495295672) (lf 6051225687487578062860) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 352267) (lf 136348502523988) (lf 352267) (lf 352267)) (node (lf 1425580) (lf 1117015860944044084) (lf 1425580) (lf 1425580)) (node (lf 17047486687) (lf 1103490770289606676) (lf 17047486687) (lf 17047486687)) (node (lf 3211535) (lf 972878684514615316) (lf 3211535) (lf 3211535))) (node (node (lf 10470203524) (lf 17046683672) (lf 10470203524) (lf 10470203524)) (node (lf 12953575585) (lf 136354743648356) (lf 12953575585) (lf 12953575585)) (node (lf 9076870067985174806694) (lf 1130531060959739942) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3547567) (lf 7305766425083811184672) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 10469720092) (lf 6375596059) (lf 6375596059)) (node (lf 13490512069) (lf 1144024264971337800) (lf 13490512069) (lf 13490512069)) (node (lf 24696963180) (lf 8191020976244990836744) (lf 24696963180) (lf 24696963180)) (node (lf 3408249) (lf 8781695121958818873412) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597579) (lf 139646432870411) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 9372062976718496792620) (lf 58827831877675) (lf 58827831877675)) (node (lf 5570617367) (lf 1130480481410842632) (lf 5570617367) (lf 5570617367)) (node (lf 2007261) (lf 828753600296828940) (lf 2007261) (lf 2007261))) (node (node (lf 112711552966797) (lf 1144037459110920203) (lf 112711552966797) (lf 112711552966797)) (node (lf 16644571321) (lf 136351925076026) (lf 16644571321) (lf 16644571321)) (node (lf 15101305049) (lf 1130514567211335702) (lf 15101305049) (lf 15101305049)) (node (lf 3162395) (lf 6125039690877872898070) (lf 3162395) (lf 3162395))) (node (node (lf 48929945329673) (lf 112155823800344) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235342531) (lf 918836585679126586) (lf 15235342531) (lf 15235342531)) (node (lf 136904835916005) (lf 134704671424600) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490125) (lf 8560172045895129923620) (lf 3490125) (lf 3490125))) (node (node (lf 35736342732825) (lf 9150503880653881835548) (lf 35736342732825) (lf 35736342732825)) (node (lf 14564270217) (lf 1035940071327088716) (lf 14564270217) (lf 14564270217)) (node (lf 111830139851395718072385586) (lf 7969714090555602108424) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3383707))) (node (node (node (lf 10000343173) (lf 15301927012) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 918839882200645684) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120901657) (lf 1130522262853320712) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099734106334) (lf 7969669061156398088212) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2214731789) (lf 94561490010136) (lf 2214731789) (lf 2214731789)) (node (lf 1126004372998013082) (lf 126457259802696) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876069) (lf 1130522264061280282) (lf 1876069) (lf 1876069)) (node (lf 3457321) (lf 972878684648833046) (lf 3457321) (lf 3457321))) (node (node (lf 711654513434574986) (lf 126450683035672) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 112713432342661) (lf 8412616123096857378880) (lf 112713432342661) (lf 112713432342661)) (node (lf 1941613) (lf 1103500669115629636) (lf 1941613) (lf 1941613)) (node (lf 3539291) (lf 8560289140584953397286) (lf 3539291) (lf 3539291))) (node (node (lf 123158188531868) (lf 9371972895929856196636) (lf 123158188531868) (lf 123158188531868)) (node (lf 112163810721930) (lf 123152416637012) (lf 112163810721930) (lf 112163810721930)) (node (lf 9224480056518695862450) (lf 999900281473581064) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 109960223064088))) (node (node (node (lf 1368199) (lf 1144016568389681163) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 1117004865827602484) (lf 7449468971) (lf 7449468971)) (node (lf 50033349713947) (lf 1130511268005314572) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 8781370836397368541204) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 125351036878872) (lf 14161240211) (lf 14161240211)) (node (lf 140200551866543) (lf 868436) (lf 140200551866543) (lf 140200551866543)) (node (lf 61029942616135) (lf 134702523777060) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522869) (lf 1044936278955327514) (lf 3522869) (lf 3522869))) (node (node (lf 88521223348365) (lf 8412490002516081475612) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035937878814244998) (lf 9150593972437638709312) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449960551) (lf 1130534363923857512) (lf 7449960551) (lf 7449960551)) (node (lf 3391851) (lf 972886383511928902) (lf 3391851) (lf 3391851))) (node (node (lf 15235113123) (lf 11543461932) (lf 15235113123) (lf 15235113123)) (node (lf 15906480269) (lf 125351439925338) (lf 15906480269) (lf 15906480269)) (node (lf 17114783975) (lf 5682263784414951669772) (lf 17114783975) (lf 17114783975)) (lf 10469212171)))) (node (node (node (node (lf 77978150488493595035746308) (lf 5637570571) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95668720124038) (lf 1116987273641623596) (lf 95668720124038) (lf 95668720124038)) (node (lf 14161559698) (lf 1144039658134257764) (lf 14161559698) (lf 14161559698)) (node (lf 1007707) (lf 7010456379322219577356) (lf 1007707) (lf 1007707))) (node (node (lf 1400971) (lf 126452897726554) (lf 1400971) (lf 1400971)) (node (lf 3959857203) (lf 1144039658134208564) (lf 3959857203) (lf 3959857203)) (node (lf 17047478430) (lf 1130534358286712852) (lf 17047478430) (lf 17047478430)) (node (lf 3326223) (lf 7305793440084505690132) (lf 3326223) (lf 3326223))) (node (node (lf 86871553228934) (lf 1144016568389681176) (lf 86871553228934) (lf 86871553228934)) (node (lf 17248559265) (lf 139653412798566) (lf 17248559265) (lf 17248559265)) (node (lf 8121032807) (lf 1130511270018580522) (lf 8121032807) (lf 8121032807)) (node (lf 3342661) (lf 8560181050895361425440) (lf 3342661) (lf 3342661))) (node (node (lf 10805829787) (lf 10469851164) (lf 10805829787) (lf 10805829787)) (node (lf 15638012103) (lf 8486529204579442917448) (lf 15638012103) (lf 15638012103)) (node (lf 958563) (lf 828744803935240200) (lf 958563) (lf 958563)) (node (lf 3506553) (lf 8560262136579375169606) (lf 3506553) (lf 3506553)))) (node (node (node (lf 7158066364012550996100) (lf 12886007872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 13690830900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104422856315781190) (lf 1130485978969063432) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 69826975227999) (lf 7453340366678639755276) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 918828892453707914) (lf 136348502524010) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 34638576115739) (lf 12885639232) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101272225) (lf 1130534358420930582) (lf 15101272225) (lf 15101272225)) (node (lf 3375389) (lf 7969714098252183502870) (lf 3375389) (lf 3375389))) (node (node (lf 32437539397651) (lf 112157300195352) (lf 32437539397651) (lf 32437539397651)) (node (lf 42336097181763) (lf 1116994970223018042) (lf 42336097181763) (lf 42336097181763)) (node (lf 136355080093924) (lf 134705745166440) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473749) (lf 828755801064947750) (lf 3473749) (lf 3473749))) (node (node (lf 87045020344130017658339344) (lf 85769021194268) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1663051) (lf 9150593979034708475980) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 7969732104954111623176) (lf 2007251) (lf 2007251)) (lf 3506559))) (node (node (node (lf 11074117765) (lf 1106026) (lf 11074117765) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 105560230330420) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933972287513) (lf 1130534357481406472) (lf 48933972287513) (lf 48933972287513)) (node (lf 9408965512754617893054) (lf 6125012668180596998164) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1812111379) (lf 94563637493784) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956091) (lf 13690896460) (lf 69823350956091) (lf 69823350956091)) (node (lf 107598678076771388835266596) (lf 1130494776672829472) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244331) (lf 7969876227838769135638) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 1026943867054456856) (lf 1286173) (lf 1286173)) (node (lf 918844288368394372) (lf 9150503900445091135552) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315742765) (lf 1130514570432561222) (lf 7315742765) (lf 7315742765)) (node (lf 3408225) (lf 999900283755282474) (lf 3408225) (lf 3408225))) (node (node (lf 3422871587) (lf 9372062967922403770396) (lf 3422871587) (lf 3422871587)) (node (lf 1679437) (lf 1117018059967332436) (lf 1679437) (lf 1679437)) (node (lf 958517) (lf 7305793433487435923464) (lf 958517) (lf 958517)) (lf 9060433944))) (node (node (node (lf 1677860873) (lf 109956800512007) (lf 1677860873) (lf 1677860873)) (node (lf 1433771) (lf 125351037141044) (lf 1433771) (lf 1433771)) (node (lf 12765696388194831515674) (lf 1130534357749841932) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3514795) (lf 7969732111551181389844) (lf 3514795) (lf 3514795))) (node (node (lf 46732801122323) (lf 139646432870424) (lf 46732801122323) (lf 46732801122323)) (node (lf 1144019871287689374) (lf 15301640282) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 61029808136231) (lf 1130514568150859812) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473723) (lf 7969732118148251156512) (lf 3473723) (lf 3473723))) (node (node (lf 720662262378037388) (lf 900805692213329948) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933166964805) (lf 8265060189303468556360) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324327) (lf 828739306377019400) (lf 69826438324327) (lf 69826438324327)) (node (lf 3285391) (lf 999910180299456586) (lf 3285391) (lf 3285391))) (node (node (lf 29140078338083) (lf 11543593004) (lf 29140078338083) (lf 29140078338083)) (node (lf 6375989323) (lf 1144040757645852762) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583272) (lf 6272559594774731063308) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 94561490010123)))) (node (node (node (node (lf 1335429) (lf 123154362794036) (lf 1335429) (lf 1335429)) (node (lf 2617548809) (lf 8412724198492798189612) (lf 2617548809) (lf 2617548809)) (node (lf 102762974708232082422267924) (lf 137998105485324) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 208915397509228) (lf 8191048000041778364428) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 42333143932933) (lf 136347495645195) (lf 42333143932933) (lf 42333143932933)) (node (lf 12550824083) (lf 1144050653250650164) (lf 12550824083) (lf 12550824083)) (node (lf 1585320401457315872) (lf 1130494776001740822) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162391) (lf 7969885233938512265236) (lf 3162391) (lf 3162391))) (node (node (lf 18143619768341) (lf 1035933474257109016) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033730115) (lf 864793389076840506) (lf 5033730115) (lf 5033730115)) (node (lf 8121032805) (lf 1130525563669954602) (lf 8121032805) (lf 8121032805)) (node (lf 3342663) (lf 8781397866791225835556) (lf 3342663) (lf 3342663))) (node (node (lf 10671579287) (lf 837755299711893532) (lf 10671579287) (lf 10671579287)) (node (lf 128106595147913) (lf 9150620998433449492552) (lf 128106595147913) (lf 128106595147913)) (node (lf 974931) (lf 8191029983444245594120) (lf 974931) (lf 974931)) (node (lf 3375485) (lf 8560289168072744091736) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2483101701) (lf 688139) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431523) (lf 15301640244) (lf 102815948431523) (lf 102815948431523)) (node (lf 5973385289) (lf 1130494775062216712) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544902529118) (lf 8191264172823892541452) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 81605370723245044590002182) (lf 10469212184) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11585104751532957909018) (lf 12885770304) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1859683) (lf 1130496975293464602) (lf 1859683) (lf 1859683)) (node (lf 3178785) (lf 7969732112650693017622) (lf 3178785) (lf 3178785))) (node (node (lf 85232590831888008332066826) (lf 123151745450008) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042054213) (lf 1144016568389943354) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355080077512) (lf 1130511271360757822) (lf 136355080077512) (lf 136355080077512)) (node (lf 3424599) (lf 909828290939273254) (lf 3424599) (lf 3424599))) (node (node (lf 106113677910173) (lf 1026906483659063324) (lf 106113677910173) (lf 106113677910173)) (node (lf 58829040083011) (lf 9371972922318135263308) (lf 58829040083011) (lf 58829040083011)) (node (lf 2023635) (lf 7969741112153366380552) (lf 2023635) (lf 2023635)) (lf 85770966892568))) (node (node (node (lf 13221798021) (lf 16643981323) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 109957203165236) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426767385) (lf 1130488178260787212) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249018081) (lf 8781343814799604269076) (lf 17249018081) (lf 17249018081))) (node (node (lf 10134659219) (lf 94565113888792) (lf 10134659219) (lf 10134659219)) (node (lf 96114251527134608856825886) (lf 126457528238156) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 128108474179749) (lf 1130507970812559392) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440941) (lf 6051252716781923729434) (lf 3440941) (lf 3440941))) (node (node (lf 18143888187405) (lf 1035953265466703896) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026932878649892996) (lf 1026926274868363328) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315693645) (lf 1130534361642156102) (lf 7315693645) (lf 7315693645)) (node (lf 3375461) (lf 972881985465417790) (lf 3375461) (lf 3375461))) (node (node (lf 11208532131) (lf 94563637559340) (lf 11208532131) (lf 11208532131)) (node (lf 13758980293) (lf 136347495776340) (lf 13758980293) (lf 13758980293)) (node (lf 8523817079) (lf 7969885227341442498568) (lf 8523817079) (lf 8523817079)) (lf 136348502523928))) (node (node (node (lf 9195012228) (lf 112156226453515) (lf 9195012228) (lf 9195012228)) (node (lf 11745452199) (lf 139646433132596) (lf 11745452199) (lf 11745452199)) (node (lf 123160135041180) (lf 1130493676355878932) (lf 123160135041180) (lf 123160135041180)) (node (lf 3227913) (lf 7010510426915794632724) (lf 3227913) (lf 3227913))) (node (node (lf 46732801187861) (lf 13690830872) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581121) (lf 17046683738) (lf 1581121) (lf 1581121)) (node (lf 135805324288199) (lf 1130496976098770982) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309887) (lf 8560036935707285307424) (lf 3309887) (lf 3309887))) (node (node (lf 990879889489035404) (lf 1026906483658752028) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933166964745) (lf 1026930672914825288) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203773452463) (lf 5903624711100845686792) (lf 140203773452463) (lf 140203773452463)) (node (lf 3457393) (lf 1044957171689521246) (lf 3457393) (lf 3457393))) (node (node (lf 6778429477) (lf 7527136367765052981292) (lf 6778429477) (lf 6778429477)) (node (lf 7449862223) (lf 1026943867457142880) (lf 7449862223) (lf 7449862223)) (node (lf 136905775456441) (lf 7305577262904345001996) (lf 136905775456441) (lf 136905775456441)) (lf 1008900880973791243)))) (node (node (node (node (lf 1335431) (lf 7113965579) (lf 1335431) (lf 1335431)) (node (lf 162734700527624) (lf 9371954890327439704108) (lf 162734700527624) (lf 162734700527624)) (node (lf 6376071191) (lf 138000118751274) (lf 6376071191) (lf 6376071191)) (node (lf 2105589) (lf 828750301761896460) (lf 2105589) (lf 2105589))) (node (node (lf 81000834017446539126980612) (lf 1117015860944044039) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11363716796102272647188) (lf 123157785346106) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101321433) (lf 1130507970141470742) (lf 15101321433) (lf 15101321433)) (node (lf 3293463) (lf 8560262109091584475156) (lf 3293463) (lf 3293463))) (node (node (lf 48930482233367) (lf 1026930672914726936) (lf 48930482233367) (lf 48930482233367)) (node (lf 13356277955) (lf 8412616119798322495546) (lf 13356277955) (lf 13356277955)) (node (lf 7047258185) (lf 134703329247300) (lf 7047258185) (lf 7047258185)) (node (lf 3195211) (lf 999900283352629284) (lf 3195211) (lf 3195211))) (node (node (lf 14966579351) (lf 9150449837458353291292) (lf 14966579351) (lf 14966579351)) (node (lf 128107668906181) (lf 1008918473160163404) (lf 128107668906181) (lf 128107668906181)) (node (lf 1007667) (lf 6125039683181291503624) (lf 1007667) (lf 1007667)) (lf 3473789))) (node (node (node (lf 4630618117) (lf 1138778) (lf 4630618117) (lf 4630618117)) (node (lf 837765199746654346) (lf 17046683700) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8120967257) (lf 1130507969201946632) (lf 8120967257) (lf 8120967257)) (node (lf 141304358953151) (lf 5903633724897170210836) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1433735) (lf 1035913683047514136) (lf 1433735) (lf 1433735)) (node (lf 105015911276699) (lf 13422461000) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504023779) (lf 1130512368456482842) (lf 15504023779) (lf 15504023779)) (node (lf 3227943) (lf 7305658333195195957270) (lf 3227943) (lf 3227943))) (node (node (lf 102815008792731) (lf 136347495596056) (lf 102815008792731) (lf 102815008792731)) (node (lf 97926681115941660810297348) (lf 1035930175990972474) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 109412288176133265261609034) (lf 1130525565012131902) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391835) (lf 1071957877524906022) (lf 3391835) (lf 3391835))) (node (node (lf 105563922088092) (lf 1144000075715526684) (lf 105563922088092) (lf 105563922088092)) (node (lf 99739700883462732043010058) (lf 125351037190228) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 855785093397463048) (lf 2056371) (lf 2056371)) (lf 9328558104))) (node (node (node (lf 319495) (lf 102261695397895) (lf 319495) (lf 319495)) (node (lf 1062944631225090188) (lf 112155823800372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16644833497) (lf 1130496974353940492) (lf 16644833497) (lf 16644833497)) (node (lf 3195139) (lf 7231844334202947633172) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 109955995041816) (lf 10403111059) (lf 10403111059)) (node (lf 106115691405471) (lf 737364) (lf 106115691405471) (lf 106115691405471)) (node (lf 9003056068993060733092) (lf 1130522264463933472) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391797) (lf 7969714100451206758426) (lf 3391797) (lf 3391797))) (node (node (lf 88521223397517) (lf 1144040757645852696) (lf 88521223397517) (lf 88521223397517)) (node (lf 6912794691) (lf 1144019866924826688) (lf 6912794691) (lf 6912794691)) (node (lf 15906676909) (lf 1130525566756962392) (lf 15906676909) (lf 15906676909)) (node (lf 3506533) (lf 891820490707484740) (lf 3506533) (lf 3506533))) (node (node (lf 11476983971) (lf 94565113954348) (lf 11476983971) (lf 11476983971)) (node (lf 14832738501) (lf 1035951066443415642) (lf 14832738501) (lf 14832738501)) (node (lf 1040503) (lf 8560262102494514708488) (lf 1040503) (lf 1040503)) (lf 85770967089180))) (node (node (node (lf 13422895236) (lf 1144026463994478603) (lf 13422895236) (lf 13422895236)) (node (lf 16040452263) (lf 136347495645236) (lf 16040452263) (lf 16040452263)) (node (lf 8523620447) (lf 101165002874900) (lf 8523620447) (lf 8523620447)) (node (lf 3244301) (lf 855785094202769428) (lf 3244301) (lf 3244301))) (node (node (lf 85771907383428) (lf 15301640216) (lf 85771907383428) (lf 85771907383428)) (node (lf 175926223028256) (lf 136354475212896) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870068535266394310) (lf 1130511269750145062) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440961) (lf 972878685319921696) (lf 3440961) (lf 3440961))) (node (node (lf 4228128799) (lf 102265050841116) (lf 4228128799) (lf 4228128799)) (node (lf 57729259970569) (lf 1008916274136957000) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654017630382) (lf 7010429355525432049672) (lf 139654017630382) (lf 139654017630382)) (node (lf 3359091) (lf 7969885260326791331908) (lf 3359091) (lf 3359091))) (node (node (lf 125905692565637) (lf 8265060173910305767468) (lf 125905692565637) (lf 125905692565637)) (node (lf 1671368) (lf 9371981940512506298464) (lf 1671368) (lf 1671368)) (node (lf 9445854497302812360920) (lf 8559955859918876213260) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1144008871808172043))))) (node (node (node (node (node (lf 286739) (lf 109960223064116) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 1008900880974118956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 745555) (lf 9150621013826612281444) (lf 745555) (lf 745555)) (node (lf 2056315) (lf 6125012663782550487052) (lf 2056315) (lf 2056315))) (node (node (lf 614411) (lf 136347495596043) (lf 614411) (lf 614411)) (node (lf 1573038) (lf 1144037459110920244) (lf 1573038) (lf 1573038)) (node (lf 15034212510) (lf 1130512368053829652) (lf 15034212510) (lf 15034212510)) (node (lf 3244303) (lf 999900282278887444) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 102260621656088) (lf 1237015) (lf 1237015)) (node (lf 12953526433) (lf 139653278580836) (lf 12953526433) (lf 12953526433)) (node (lf 1908841) (lf 1130534359494672422) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 7305793446681575456800) (lf 3178821) (lf 3178821))) (node (node (lf 4228112407) (lf 123155772080156) (lf 4228112407) (lf 4228112407)) (node (lf 119310502125765) (lf 8412724213885960978504) (lf 119310502125765) (lf 119310502125765)) (node (lf 24696963176) (lf 8559955857719852957704) (lf 24696963176) (lf 24696963176)) (node (lf 3424633) (lf 8191264204709729747014) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1335443) (lf 12483354682) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 12482723892) (lf 58827831894059) (lf 58827831894059)) (node (lf 7986733127) (lf 1103463281693196296) (lf 7986733127) (lf 7986733127)) (node (lf 1941725) (lf 7453250294686092181516) (lf 1941725) (lf 1941725))) (node (node (lf 774704907278172292) (lf 125351439925259) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 2031801) (lf 139650460008506) (lf 2031801) (lf 2031801)) (node (lf 123709890961569) (lf 1130522263792844822) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195163) (lf 828750302432985110) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233353) (lf 1008918473160097816) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161633475) (lf 9150503897146556252218) (lf 14161633475) (lf 14161633475)) (node (lf 128108608659657) (lf 118759604838488) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375445) (lf 7969885242734605287460) (lf 3375445) (lf 3375445))) (node (node (lf 53328528777241) (lf 85767947452444) (lf 53328528777241) (lf 53328528777241)) (node (lf 15638012041) (lf 112157300310092) (lf 15638012041) (lf 15638012041)) (node (lf 2023669) (lf 8560009900915381501960) (lf 2023669) (lf 2023669)) (lf 3408255))) (node (node (node (lf 11074084997) (lf 15436144742) (lf 11074084997) (lf 11074084997)) (node (lf 1351139264859291684) (lf 105559156588596) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 53332287332425) (lf 1130525561388253192) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445881521099734106302) (lf 8191029990041315360788) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2214731785) (lf 11543085080) (lf 2214731785) (lf 2214731785)) (node (lf 1126002723126591642) (lf 13422641224) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57731139018789) (lf 1130525562596212762) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522857) (lf 999900282413105174) (lf 3522857) (lf 3522857))) (node (node (lf 837756402579759242) (lf 7114276888) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 125907571875973) (lf 918839883140268096) (lf 125907571875973) (lf 125907571875973)) (node (lf 893035) (lf 1130525565414785092) (lf 893035) (lf 893035)) (node (lf 3277151) (lf 8781650069469870669862) (lf 3277151) (lf 3277151))) (node (node (lf 1335331) (lf 1035913683316555804) (lf 1335331) (lf 1335331)) (node (lf 13691871370) (lf 1117015860944044116) (lf 13691871370) (lf 13691871370)) (node (lf 991349) (lf 1044936277747367944) (lf 991349) (lf 991349)) (lf 112155286503435))) (node (node (node (lf 1630343) (lf 1144016569262653498) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 1144026463994478644) (lf 4228243495) (lf 4228243495)) (node (lf 12765696389844703002698) (lf 1130512367516958732) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3318163) (lf 828752501322055700) (lf 3318163) (lf 3318163))) (node (node (lf 7748434236364146507923) (lf 126450682724376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551866527) (lf 16643981396) (lf 140200551866527) (lf 140200551866527)) (node (lf 61029942616103) (lf 138001058660388) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359035) (lf 6125057710773940551712) (lf 3359035) (lf 3359035))) (node (node (lf 121506840682645) (lf 9150359765465805717532) (lf 121506840682645) (lf 121506840682645)) (node (lf 126457260597382) (lf 1026926275271098432) (lf 126457260597382) (lf 126457260597382)) (node (lf 8523735147) (lf 5460866824533992112136) (lf 8523735147) (lf 8523735147)) (node (lf 3441003) (lf 999907981276201030) (lf 3441003) (lf 3441003))) (node (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 1144039658134208602) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654621749478) (lf 5903624713299868942348) (lf 139654621749478) (lf 139654621749478)) (lf 85770967351324)))) (node (node (node (node (lf 1106053) (lf 9328820276) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 1144008871808499756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933972254741) (lf 1117019159479009382) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007675) (lf 7305604284502109274124) (lf 1007675) (lf 1007675))) (node (node (lf 1663115) (lf 7114276871) (lf 1663115) (lf 1663115)) (node (lf 3557187619) (lf 1117019159478976564) (lf 3557187619) (lf 3557187619)) (node (lf 1843297) (lf 1130488178931875862) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 7969876226739257507860) (lf 3195157) (lf 3195157))) (node (node (lf 10134634630) (lf 918839882200645656) (lf 10134634630) (lf 10134634630)) (node (lf 1153027620231119008) (lf 16643981418) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274569) (lf 1130512369530224682) (lf 7047274569) (lf 7047274569)) (node (lf 3162439) (lf 8191327234213792120864) (lf 3162439) (lf 3162439))) (node (node (lf 10805829783) (lf 136349911810076) (lf 10805829783) (lf 10805829783)) (node (lf 13490512009) (lf 1026930673317609544) (lf 13490512009) (lf 13490512009)) (node (lf 958547) (lf 7231799291609604079624) (lf 958547) (lf 958547)) (node (lf 3539321) (lf 8560289158177139441734) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1089541) (lf 12885426187) (lf 1089541) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 688180) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12618104422856315781142) (lf 1130488177992351752) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 69826975227967) (lf 7453367388276404027404) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 7527046286980775231620) (lf 139646433312779) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638576050203) (lf 123158187999296) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345441441) (lf 1130491477735243802) (lf 141302345441441) (lf 141302345441441)) (node (lf 3440925) (lf 8560009908611962896406) (lf 3440925) (lf 3440925))) (node (node (lf 50029725442067) (lf 1117004865827602456) (lf 50029725442067) (lf 50029725442067)) (node (lf 46734412128323) (lf 1008908577555562554) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108541542600) (lf 127555697860712) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490133) (lf 855785095410728998) (lf 3490133) (lf 3490133))) (node (node (lf 87046200935750735069642768) (lf 1116978477548601372) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 50033081294923) (lf 9371954907919625748556) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007219) (lf 8560027915313891016712) (lf 2007219) (lf 2007219)) (lf 3539327))) (node (node (node (lf 13221601413) (lf 868363) (lf 13221601413) (lf 13221601413)) (node (lf 1351139264859242508) (lf 1116998268757737524) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 66526426865689) (lf 1103463281961631756) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249067257) (lf 828747003763834900) (lf 17249067257) (lf 17249067257))) (node (node (lf 1812127763) (lf 94564040146968) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956079) (lf 13690945612) (lf 69823350956079) (lf 69823350956079)) (node (lf 107598678076773038304034852) (lf 1130496975696117792) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3309867) (lf 8191237156723686408214) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236565) (lf 1035951066443415576) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412634141899923931268) (lf 105559156752448) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893029) (lf 1130525565549002822) (lf 893029) (lf 893029)) (node (lf 3440993) (lf 1044936280029069354) (lf 3440993) (lf 3440993))) (node (node (lf 6644097059) (lf 11543150636) (lf 6644097059) (lf 6644097059)) (node (lf 42336231399437) (lf 1144039658134208596) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040053) (lf 7969876220142187741192) (lf 2040053) (lf 2040053)) (lf 6039994379))) (node (node (node (lf 4899086345) (lf 109960223162440) (lf 4899086345) (lf 4899086345)) (node (lf 1433767) (lf 126450682986548) (lf 1433767) (lf 1433767)) (node (lf 15101305037) (lf 1130485979774369812) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 8191093040436098662420) (lf 3383707) (lf 3383707))) (node (node (lf 29139004497941) (lf 12482723864) (lf 29139004497941) (lf 29139004497941)) (node (lf 9371810785588751483038) (lf 15435874394) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 108203214782563847118798918) (lf 1130525563267301412) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522875) (lf 8560027928508030550048) (lf 3522875) (lf 3522875))) (node (node (lf 990879889489084564) (lf 918820090991247388) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729259987013) (lf 8412634141893413404744) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076833871) (lf 7969624018563054534664) (lf 61030076833871) (lf 61030076833871)) (node (lf 3375473) (lf 999917876880851032) (lf 3375473) (lf 3375473))) (node (node (lf 3557138469) (lf 136350985551916) (lf 3557138469) (lf 3557138469)) (node (lf 7449731147) (lf 136347495776346) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264583256) (lf 828743704692031500) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 11543830572)))) (node (node (node (node (lf 1597573) (lf 123154631229492) (lf 1597573) (lf 1597573)) (node (lf 7046750245) (lf 8486511174787770613804) (lf 7046750245) (lf 7046750245)) (node (lf 12544308434414017740820) (lf 137998776573974) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105595) (lf 8781343810401557757964) (lf 2105595) (lf 2105595))) (node (node (lf 42334217805837) (lf 139647037456474) (lf 42334217805837) (lf 42334217805837)) (node (lf 102266595197074) (lf 109963645616186) (lf 102266595197074) (lf 102266595197074)) (node (lf 193520556818464) (lf 1130496975025029142) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211543) (lf 8191246162823429537812) (lf 3211543) (lf 3211543))) (node (node (lf 13745439023113) (lf 918844280247222296) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033746499) (lf 864793390150582330) (lf 5033746499) (lf 5033746499)) (node (lf 7047258185) (lf 1130531061228175402) (lf 7047258185) (lf 7047258185)) (node (lf 3408201) (lf 855785095276511268) (lf 3408201) (lf 3408201))) (node (node (lf 12819095707) (lf 9150422815860589019164) (lf 12819095707) (lf 12819095707)) (node (lf 14564270277) (lf 9371981927318366765128) (lf 14564270277) (lf 14564270277)) (node (lf 974899) (lf 8559964864919107715080) (lf 974899) (lf 974899)) (node (lf 3391869) (lf 8781695132953935151192) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630585349) (lf 1138772) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649251) (lf 15435874356) (lf 102816082649251) (lf 102816082649251)) (node (lf 8120901717) (lf 1130496974085505032) (lf 8120901717) (lf 8120901717)) (node (lf 14093884496544902529086) (lf 8560199054298754662412) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302667) (lf 900805692213133336) (lf 1302667) (lf 1302667)) (node (lf 11585104751532957843482) (lf 136352327729216) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6913040483) (lf 138001058578458) (lf 6913040483) (lf 6913040483)) (node (lf 3211553) (lf 8560027923010472411158) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897477251082) (lf 125351037141016) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042086981) (lf 9150593969139103825978) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030211084363) (lf 1130512370872401982) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490135) (lf 972878685722574886) (lf 3490135) (lf 3490135))) (node (node (lf 123705863954589) (lf 1035913683048022044) (lf 123705863954589) (lf 123705863954589)) (node (lf 58829979623499) (lf 1117004865827848268) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023603) (lf 8781397851398063046664) (lf 2023603) (lf 2023603)) (lf 85763786211339))) (node (node (node (lf 1105927) (lf 16644137080) (lf 1105927) (lf 1105927)) (node (lf 11611185293) (lf 1008916274136809524) (lf 11611185293) (lf 11611185293)) (node (lf 103972048137830297449857048) (lf 1130491476795719692) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17249018049) (lf 6051252713483388846100) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403094675) (lf 1116987273641295896) (lf 10403094675) (lf 10403094675)) (node (lf 11732696719620923834398) (lf 13691076684) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 130307497435301) (lf 1130511269347491872) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457325) (lf 6125039693076896153626) (lf 3457325) (lf 3457325))) (node (node (lf 1279039888305635348) (lf 125351439925272) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1630279) (lf 1035933474257322048) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 1130522267282505802) (lf 7315693613) (lf 7315693613)) (node (lf 3391845) (lf 999903583229689918) (lf 3391845) (lf 3391845))) (node (node (lf 11476967587) (lf 94564040212524) (lf 11476967587) (lf 11476967587)) (node (lf 14832738507) (lf 139646433312852) (lf 14832738507) (lf 14832738507)) (node (lf 8121147495) (lf 8191246156226359771144) (lf 8121147495) (lf 8121147495)) (lf 136347495104523))) (node (node (node (lf 109960357789828) (lf 1026932871938015243) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819226795) (lf 123151745499188) (lf 12819226795) (lf 12819226795)) (node (lf 1826911) (lf 1130494775867523092) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 7969741118750436147220) (lf 3260681) (lf 3260681))) (node (node (lf 46732801122309) (lf 688152) (lf 46732801122309) (lf 46732801122309)) (node (lf 21475369022) (lf 125359358771296) (lf 21475369022) (lf 21475369022)) (node (lf 135805324288167) (lf 134702523793446) (lf 135805324288167) (lf 135805324288167)) (node (lf 3350935) (lf 7305676353091263610912) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 1035913683047710748) (lf 1302559) (lf 1302559)) (node (lf 57729259986953) (lf 109958277005384) (lf 57729259986953) (lf 57729259986953)) (node (lf 17047609574) (lf 6051198663690790535176) (lf 17047609574) (lf 17047609574)) (node (lf 3482023) (lf 1071978769453793374) (lf 3482023) (lf 3482023))) (node (node (lf 29140078338053) (lf 864785692495446060) (lf 29140078338053) (lf 29140078338053)) (node (lf 15101173961) (lf 9371972933313251541088) (lf 15101173961) (lf 15101173961)) (node (lf 136905775325369) (lf 7453151215494289850380) (lf 136905775325369) (lf 136905775325369)) (lf 1026915279751708683)))) (node (node (node (node (lf 1597575) (lf 136348502523956) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 1026915280154820652) (lf 1400875) (lf 1400875)) (node (lf 5973270551) (lf 138001460928574) (lf 5973270551) (lf 5973270551)) (node (lf 2105581) (lf 7305631306099873546252) (lf 2105581) (lf 2105581))) (node (node (lf 81000834017453136398098442) (lf 1117015861950873696) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1387172460461588500) (lf 125356808634426) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123710025179297) (lf 1103489670912180246) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408153) (lf 8560289130689348747284) (lf 3408153) (lf 3408153))) (node (node (lf 48929945346057) (lf 109958276907032) (lf 48929945346057) (lf 48929945346057)) (node (lf 13624713411) (lf 8486403096093294919738) (lf 13624713411) (lf 13624713411)) (node (lf 8121032777) (lf 134703463465030) (lf 8121032777) (lf 8121032777)) (node (lf 3244363) (lf 1044936279626416164) (lf 3244363) (lf 3244363))) (node (node (lf 14966841503) (lf 900805693018800156) (lf 14966841503) (lf 14966841503)) (node (lf 119310502109321) (lf 1035940071327039564) (lf 119310502109321) (lf 119310502109321)) (node (lf 811091) (lf 828750301493461000) (lf 811091) (lf 811091)) (lf 3506557))) (node (node (node (lf 4630683653) (lf 15033491552) (lf 4630683653) (lf 4630683653)) (node (lf 837764100167843978) (lf 900822184887795764) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6510288921) (lf 1130511267736879112) (lf 6510288921) (lf 6510288921)) (node (lf 141304358887647) (lf 6051207677487115059220) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1433759) (lf 85769020735512) (lf 1433759) (lf 1433759)) (node (lf 105015911211163) (lf 13422510152) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 909811794976522266) (lf 15369789635) (lf 15369789635)) (node (lf 3260711) (lf 855785094336987158) (lf 3260711) (lf 3260711))) (node (node (lf 102814874558611) (lf 139646433132568) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907571876035) (lf 9371981919621785370682) (lf 125907571876035) (lf 125907571876035)) (node (lf 109412288176133265261609002) (lf 1130531062570352702) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3440987) (lf 7969885243834116915238) (lf 3440987) (lf 3440987))) (node (node (lf 123156108132508) (lf 8412724189696705167388) (lf 123156108132508) (lf 123156108132508)) (node (lf 99740291179273090748661770) (lf 7114276948) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 882806691161735176) (lf 1859795) (lf 1859795)) (lf 1105944))) (node (node (node (lf 581639) (lf 102263910383674) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 112156226453556) (lf 1433647) (lf 1433647)) (node (lf 16644776136) (lf 134702523580428) (lf 16644776136) (lf 16644776136)) (node (lf 3219847) (lf 7305631310497920057364) (lf 3219847) (lf 3219847))) (node (node (lf 12013723795) (lf 112155286732824) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117051) (lf 15033172052) (lf 140200686117051) (lf 140200686117051)) (node (lf 9003074083391570215076) (lf 1130525562998865952) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424565) (lf 828753601236353050) (lf 3424565) (lf 3424565))) (node (node (lf 121506840682651) (lf 139646433312792) (lf 121506840682651) (lf 121506840682651)) (node (lf 98531217785703672605851654) (lf 8412724209487914467392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906480301) (lf 1103509466550960216) (lf 15906480301) (lf 15906480301)) (node (lf 3539301) (lf 972885284000301124) (lf 3539301) (lf 3539301))) (node (node (lf 12013854883) (lf 1116987273641361452) (lf 12013854883) (lf 12013854883)) (node (lf 15906480325) (lf 123152416637018) (lf 15906480325) (lf 15906480325)) (node (lf 974951) (lf 8560289124092278980616) (lf 974951) (lf 974951)) (lf 85765396856843))) (node (node (node (lf 1138699) (lf 123154362794068) (lf 1138699) (lf 1138699)) (node (lf 16040583343) (lf 139646433181748) (lf 16040583343) (lf 16040583343)) (node (lf 8523604059) (lf 138001058529300) (lf 8523604059) (lf 8523604059)) (node (lf 3260685) (lf 882806691967041556) (lf 3260685) (lf 3260685))) (node (node (lf 10470203538) (lf 15435874328) (lf 10470203538) (lf 10470203538)) (node (lf 21475368992) (lf 139653010145376) (lf 21475368992) (lf 21475368992)) (node (lf 9076870068535266394278) (lf 1130512369261789222) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473729) (lf 999900283084193824) (lf 3473729) (lf 3473729))) (node (node (lf 6375612447) (lf 105563585773596) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745161) (lf 1026930672914874440) (lf 57730333745161) (lf 57730333745161)) (node (lf 139654017630382) (lf 7231790284410349322248) (lf 139654017630382) (lf 139654017630382)) (node (lf 3424627) (lf 8560181070686570725444) (lf 3424627) (lf 3424627))) (node (node (lf 94569074278532) (lf 8412634126500250615852) (lf 94569074278532) (lf 94569074278532)) (node (lf 1835212) (lf 1117015860944126048) (lf 1835212) (lf 1835212)) (node (lf 9445854497302812360888) (lf 8781316788803793485836) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1105972))))))
set_option maxRecDepth 524288 in
private def p29791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x330a7e7cfcf185d439e0cb82f2a1cb035c834504b816e412a871d0e321ca31440a78c54a1cb05540a88c70a1c731cc657815318ad4386308857a8ae7017434486bf016a15cc10546c98f221b2286fc19f0919437668890051a1d436e1e390c3079a00c404d50d9839613b410550d78f021af286ac1170211434e0cd90cca1a31ae4867c7810ce943360318110a197310c8028c40a1931e9437350c789ce13b46a950c5895a070a861c08f200a0f1c1ed8c66a13b184465b8d2b213a41ca860cd0109da353285fc7930cf542f63608c5aa17732cc66184ed200a32f27dcc5a50c2a3ee43be50b98cde18e285bcfa50ea942d62b28bf0a167013405350b18f261b2a857c17902a202d404d90ad8d061e4433c50ab8c26184459f856716791c5630d8043008a05ca346c3ef07e63532334c715016a19a434650a98d0e02d2853c0b506be1a1c852c7810e25428e02e805f19fd1b0604486c0a1431844246509f804e090284ec1bb0911426e29d831708c60f0a828c08b20a142668028d4ea12f1a6408450958c2618440c882f2a127011c7f25091808a01d2846d08d0169422e84580b4a11f1e0434c508d8d321e04343508b8d123ffc08450898a763292843c083010a32d2842c04d03fd41b602d906ca09f02d48278670a107019410646ab8eda1aaa6a5c1c9010a0f841ed8d4b1ab6010418a800ca1030bd40d650578c26184418082ea8cb7415c679865b1a0e0854626907d80c2416a837c2f505d5415e32d825720dd41060c081088cbf0574839465b8cb602dc820465b98da41bc83c8ce1018a09c404086190cb6346412e907d208202ec0cf819b032e358c6568cc902a2197c08d81152101197e02d904920ae197c05a8261041a341a820c2710c2618448205081991a31340288fe8a0fb09c4309861120fa410682082eea0fb31b4837907919c2009c8348cc902a2196c68c861904ba0754683826100ba00ac06290570102067c0cd83cb1ac632b46ad9049019e118c83e507f8f261a9a32dcc6d20de41e467080c520ae09c404082430c261844128824119e6009c015803b20d233240a880990cf2196c352904105de067c0cd83cb1ac632b46ad80cf08c604d2387c7910e1d41f609a80b50d4e41ee3c98684a0f30644309861104e20c14177506fa0de34ca83bc6b5035d197e067865ea0eb413c35a50738c2641c60458146a09b41340a8808918d941be1388301050541b606780b50cbf1a0c342865b0cbe1ad435381af08f204d2835c6130c220bca834c1972065419e06a810aa0cb1a6c3b686bea0c71adc830c7930d1d417e309861104e20bca82ec6130413023410446c187b60f1a333c6670d81416e0218074a0b31e9c3b2c7990ec941463099050841309dc11e420184020054104505782ee184c0bc817b199232b482ac08b20a1414e2468d62a0a303740a5504f8f221a0a826c14d029e05446468c6d2097012c053504987e20fb4823cd55200a356a822c6130c2202ec05e82f2a087184c30882eb20830c04699503fa07633ca81ec06504f640ee0ea820c8eeb160c335c66b0ee940e630c85b90b52011c02484de9f4f3e9c2f5436380ce0d8a81bc017005607fa81ac0491f8d1e8e31b866f8f4619bc3cac7950c2940ce30982ed8116052a175c2ed017e0baa812d0250dcd1e360ef81e10b8917be209872f0bde19b6336878ca063069c24a41578262055a36ec7990db940a62e584030825177e2ef835b0859125e30a849720521e5a3a7c4950b96100c3a7872b082540be0d582f8a05b124c815c72920531e643a650278c1218e2812c7a50db53fee14d86df8c2a3fec36f50238b8e17ba3bfc77f0b491cae3c4872aa04318442f08646a03f1c9c39dc7a50e751cce3d28732a03b184c16182c5052608ea357c6af20371e2436f501983ca09e411d50178b7216ac7df476f8c1218d42c087a30f4a1dba80ac49320271e1c3c4874ea023193c2ff500f8b9610d42018410a01b004c014834c83b307640eb82c6a0170b0c163808d03ae09dc11d500985be0b0a803c3210789401604783210795181632a8604858f184c16350039fee180a800c6110ca618a27ffc76d0d35044e0ce81129ffb18543ac8ffb8f121e6a0edc1d903b617127fcc06706c13fde2f084849feb019c2fe85e306d101de03083a500ed391e74d8e47083e3a5a7f9c193090d3fc632b86049fdf178c3014fed8052040a7f5c18f037d3fa603080749fcf035407e4fe580c20e9c03c4fe388b218127f0c55f0c513f7e2e786049fbb173c2f086009fb7128c20046178a6a14bc2f186010c2e17127ecc06100f13f5e03083a100f13f5618382869fa709cc2be43c5811e0f12258c4b1095218a27e8c4a1093618a27e7cc4308c6311a7e2c08f063e3f127e6c067070a0d8e18e83629f97064c25184889f9301841c783629f8f01841cd80769f8b0f541e24fc3871e0d827e0c61505ee1e5c3cc86fa9f7f11cc3144fbd8c1a0edc2a584671f77185439d8fb98f4a1e527dbc27904793ed6306854b076e15027d9c5c70bda132c3c287578f321d5a7d8c60d0ab2091c7d7c6150dae1ddc3ce45ad8b7616b47d6c55f1f5711bc3144fa98c1a0edc2364fa78f063e963d287a29f47171c2ec84450bdd039607281449f43154c2c44f9f8c1a11e420384669f3b15441e84f9b8aa6091a2f5c5c70bd5) (ReplayFast.packedGroup 6 0x346462e83f50c66020405a82d70d121db43795105999e08fc66550eb817e031c0618ccb225a315a2b7c267025604440c6819902ee02fc02c86110ade1db434d86bb0de60b5c8758d3382ee02dc02c8613023634ca87cc12b022206340cc819702ee02fc05b80590c26335467480c7023608fc685856f0eda1a6c35d8d33821206b40648d32a0eb02d483a81b2a1cf090c14143b5a0a2063464880b70052032406b83cb001a31bc65283b502aa026a37cd051033232a48398197193a099c0c68c91018e05dc02c80bf210202d434187910d6a43b46378121042a324c37c81e8a10302140408c972296314a839c3ed07e232948028ca29a6705340a446f9829a063482881771926324484086f89a5305dc05f861904ba332c84082828adf09840e580850c221a2435f80b50416138c2b7857f1a5134c606380c3195e31541838257051134a68248d62962f1844309827121cd042e290861300e2451410a914319ce34c411f8d0922ae02e405e80bf04e209cc68d8d331a52326c882810b055e009c00980290796348c0ff853b050243e458b4d29822e047c08d8c7f1a52334c8ad9073196d455e11f8d0922ae334c83c8d1b22b2326c08b811f18fe34a48ad8cb7031a41ce0ad9072a2b7184c15783a3152d41ee00680b520f619728acc063031e042c01080c08d9f1d2436751578242046c63f91171935444e30881cb0d160b4c16b82af0c66444c664468b8c221bc437a87810e921af4345820b016a138c1fa8fd3209145568aa8cc8847f075c11f411380c6044a8aac2af1a31454e03180d5229d1c2e3c0870aa2a309b467a410f80c6043a8a7c18f021945361808286a297022430982530479452606a8100a28f05947f3514599f2450e2f482a6a15b42b405a514183ae07fa89fc685016943c606380c3199a43c462d513d819a032c65990511929337604681b0847f184c0468251047d26b608b89ac994f3374653513b855e04ca89cc059018602640399137a19e19f289ac0cf021144ce157822aa263101c23c8468a24f11e45fb512580ca440a88dc0bf050d4446042822aa21f022c30d8613002601440268149029606340ba5109859a0bda87dc26d048106c630981b0a1d7337c31990b38af6338284ec7a70dd31e643744c7180b2031c0bd81ad0212423c35c49ad8242324245fc067109f0c741b0484b80a20402373c257050507ce137828683d3022412b90b28363077413a8240828f051c07780f31359051e49d80f5117d044608881a30c36446c0a3816f18e2449c4c641478dce04440d1911b213a186c309808b03d207cc0cc814702ea02440d88901224a43ac61441b183e6066481980c90116184c0a3814d0dce427488d811103d2212c87c817d0c22045408486950f221ad40d882d1891e12120f9c6e7213a446c08881e92212322c08a890083d3184458882d120a2068c0f481f3033232a43199115195907ce0d1911083d32bc442786111622212c828808b21f243ec30d8613192628e40f481f303de27b4140910f028e40cc0ba80a5005203241298ad70792325c652822d076644be367800d0e921992887d0510c22443a896c257050944ae137820ca25317b488fc6150f0a1e643cb46c58eee1b12088d11f10a22bc43088b1122361b9c87c90fb0c260444638818d028e06ec57d847b0912322a088c6e7120244a442690f921f6045c8958c8f031e0442895c85115e21844588861320a206340a381bb15f611ec2448ca8a25344a437386111622214457890f921f6184c617818d028e06ec57d847b090a311a894d11b2249449e51c80f515c94496426890100ea011c81c8b0314722b940fa80f318e9447e428911b109a186c3098caf18e64144648911f186201d4891c013008605d40a4511f822e240288dc6e70c22184c88d808b20a2035c0a4903302b606644809119223e448c08d8cdf162218cc88a8ce0a247311c3088b110c66448688a8c4ca23f44246544cdd99ba32440938c2c99bb047c08e8c30994f329c66e811b1889446e37390f921f6445c6478901223630bc88ec0612121446e08d8cb7060e32ba88cc0bb2121445e03180d5021d4456308911384e615ea887c199195218cc883c57b195917be2e38405089e17ba336c66d0e5d440e137903aa027404c24a509d8c262a8a373c6130dce2a8a37cc61b017e063488782828dcf1b9c37c909d06022ad284ec6e70df22ad44809105196e440c0cb9109213a334a373cd1b1472307c8838611162216a42dc86070c320a3415a86e70f4a1b6c3c182990536079c0fa8b0309b6141c8898b0f0bf6240408c8d3aa22717542f651118116184c0a581470c36009c00980d703fe443e12b8174a21b1e9c39ec7990e79442e1c683fc92bf257c23f8946a2132bc4308847f16211be63038a39051a0ad437387a50df20bda3c3c7890f0d441e65c90511939441664d9051196d1cde39b87530f591ca63cc8728a207045465b90e518fd44062e6828d053543fe1e58d38a1fb090468550f985ea184c87c8aa2a1f7184c58b90f98c222c441668ab48c73177423e8638a1ef0a3414c50f59a720fbc6a150f38116184c11f823d004e02fc81950f1831a197a828c19520a143b6045861321d943be0458613006200cc6318c8121db035c0b08148a1d7046c08b8c730cbe3142347c68f0f2619ca874ccb50a76)) (q (ReplayFast.packedGroup 6 0x32548598223191e067c64e8215192608fc64b82af0d16020c13381931922031c0bb80590c22184c5578695105e2cfa557ccad0b7216c43098231167a1b2c2828793200a1a1465283ef016920be0ce85692166159c65646958b7216c465685050a764014652468b817e02dc30981c70396090464b45698ad21a5463b868b221d1bc61f783f321f11a2e133822302ee016410a868b195e43bc65b8cb1060e08fc698882f222632d2345c21504ce05dc05f80590c22184c0418aaf21d644140e582af154e0b4c37886f30f021db435e857304161a2c6704aaf842a064c557911b060e34aa557c61116ba0abc6738307155a2ae4098847b12fe06dc5574ce79a1208fc6734b5d8c262d7454d510f8ad2443c66a8d1b22b30c1c88d5157817e15ea89ec53b1a15443e05f8569212a02fc8a68cd2a1fb064c0cf8cd4a1e3090c11550ef998e064c6575097895a31c61c5840096bb1844309847f154d1a562b48223017e32cc6669095032633ec6818695225a118c8ac8d008d2b02fc30891610ad233340c98d03017e425467d82231966184430986330d2a33d41578aa68d2b15a466681931a0602fc84a8cfb0c66088c65980b70c22184c120802b079634042318b5d060e33e22b4cc770ad21a5482b8cf898c30c741a6469584461a5465b830122351a5608d80cf18e205340a8911b042a0c0463081e919cd15a663b811b018e088c0bb80590ad232e4067913518e21a540a681510f22213c631867100e607a401a8ce88ad3425c10a85b118ee088c05f85b90c2215a40888cb1047e32d42bd8cc921d214ec80290bb0a0a43b62b38b0c8ad305dc08d80c704ce085405f80590c22020c067913518e21a6c34c876d0f021a2437880b505a615ec1578131076a15a457850978346041c11181a118ee046c0bb80bf00b232cc67d9135212e1a6462d87810de2452c67a8263055e0b4a859c0bf21c1425e1118cb3010631dc08d80c702ee02fc05b861302a206b484686bb055e1db467a867f047a090c0188098a11b033c0418d29026540fe05f80b70c26071c0e590fc909f068c0838223034218441b5884f1a6a0dec69d849d0909213e11181a3020e213c0d04d3387c202a2427c0bb0c22121424e8d3b083e213c69b4d298c221a9c3c986b705a30b440d74c7785ea446a2b7c0310add1a2e271857e8adf054404c43b59a3208fc679422382ee02fc05b8613032e06640c683b50ade088c8788cfb1a0633348af915b19ea43cc1208243004e00ac0a483cb029a34040438c77225a1a2c8a5876d18b619fc04c4c778236457c87881ad18e21aec89e876d18ee19fc876809918b5088e05f861119ba45a46399157044531ce0428081010e26b662e867b8d823442111ccdd0ade06340cb817700b2088c6858ccf018e046c4d680b50d0e19ec3c08001212d26b666e80bf0c2209ac2bd8d188cf715bc0c68cdd199e046c063916902ee02fc05b80590c261a0c34387910f0219e435a8699021234cc06482f50292053414190b304860262111c56f031a065c8288177016e0164309867b044626b408d8cd51a5231cc131803101ae02d40a48683029a1e4433c8099048609148878cca844719ec2b7819702ee0164111800121de0424131908c844719ec8b4856f032e05dc05f80bb016e016430982230292009c06481090d361db434480b504c609941078d4309f640fa33dc0c30cf5088e0a69169032e05dc05f80590c22088c33d90b3016a098c132857b1a8542ce2b7818d02ee016430886830d0e1a243c887810eda1ad434c8109019634a434581af08fa2bd2694cc5721da31ca33dc12b0222063405f8611018e315c36090b319b5088e0a68cdd025604440c6817700b20244061867b0486088c12280b50d061e4435a8d29221f075488781fe8cf7030c8b4856f032e05dc05d8059013244e433d836b0f261a1405a842904c6099469b8d4309f60d9a8b4ccdd0ade06340cc819702ee02fc05b80590c2634f466f8d15018e046c042826322d202d434186870f221e0433c86b50d3234cc08482f501920004065814919160a0c0a690ed048602646355169833202fc30891671ab240146a783f30af6358a8b3c0bf0c220fac1f78d4f1ac6459627d857ea2c714ec6ac515b876a04ac08880bf0c22456c680853b22c315ec683515f806200cc62d90ed18ed457602c803706fa01ca8adc3b50ade4566802842919fd455e1fa857b209145161358d18a16714ec859510399da40142148ceaa07f10a469b4d53817e02ec81f46f989f61be4675821b1aa542061b8835e9957138c10746f9817e1844279857e8adf41441da8c9519ba325c0958111017e02ec05b91032256084c649802b04360f2c6558ca509e614ec65643b5825604440c68199032e41440bb80bf016e016430886130ade324464e8ca9018e099c83990810df202d462986830d0a1a1c01887910f261e0433c865d0d7a0854649823f192e072c1da820b0292138c0a6857f013232b41128633154d450e1fa9048a25b18443098af5059a2a6a87cccdb200a3362345c6bb0d3605dc05b80590c26046c08480c908f205240a681ae8adf02fc143818d042a43ac0cc8177017e02dc02c86110c260bd487c82670ade44b46718cef2296090462c81c70af602043458cf30c660b5a896c199047e345411f8177017e1844142857b04ae) (ReplayFast.packedGroup 6 0x118c65283cb19560c7c650509b83d643ac859822300023374843817700b2041c0cd8c951a16350c13280b50d0a1e4c38e916d213634e28b6c2230002337484390eb02ee01640f590b31a86342c13280b5017e02ec05b83cb19560c7c69a412d83d604b46a381a3031e44160c890db21e310a464e4d479a8e067c878510384ca43fa878cd470336415c64d84291a55351e0a681eb21d642cc111800119ba421c0bb80591a16350c66a8265029e054405a8c8118c61a140f4904b0f2633a4121865d0d96351a699c22300023374843822b045e07246798cef0a76440a67ed0eb2166000411180bf017602dc8af83cb19560c7c65d4c93879a0f1a1e1cc9718a6324c825820d839243c20f5c2230002337484390eb02ee016485990f9016a1a1c3c086990d0a1e4c38e86a70c0e18443098cfd22be083468c8c1d1a220c5c8828ccf222607ac8878d150c66118c1e18b35026a14e429b82ad01a6109c7dc41eb862e1a143c9871d0cba1a0c3c8870721d6088c0008cdd210e02dc02c814d029e07a463c8ce3009600d469980a91a1a0f341b883bd067604bc0f5800c841b42cc67e915f0446000466e908721d605dc02c90f9016a1a143c986cb055e0834115824322d5083600080bf0176071c106516b817e0a128b4c2f5050545963088613166a118c8b0c4291949457e0008cdd0446456e08890e91991451629d83c29a6702dc699510f8446000466e8cb502ee01648875113800233746678223196a05dc02c861b18ba05c40a889bd1a2a443e0ce8c97220f046c89a49bd8c2218cc23189bca20b063c0c990ff992e10a468a50f984c6451267ec0b7079600ac67e4cab8d0e1e043898311005601641b88cab06bd43ae859835700023374111817707e60fc43468cc91a32410c6b186c11a86064c0ce8c6d055e33846568151211b046c84650dba1fa34f40c88cdea133415c6955095a0ae326a840c1d303a241ce2ac8fb8999b18448b243bb84c60abc004800b02720eec11846f1879600ac106442b87de1bc41fa8ccc8847033c23185390a6e04e4156842b08463ee2666c3f303263332824d0051ab1351e0008cdd1a16088c84380b700b200d40e4800d045a0c44698c53b21fd33f60008ce7817e02ec106468d8d1a35541f58d5a992b34f40ce8c9c905f1a0c05a46958d8234e2000c0bf0c2215ec0004569a00a34da000c56903360004035c06b04d209ac67d406b9a0e099c6a14001905e15a40c7819b0d2a02fc05b861300d6341c6708d431ac6000468c824103ae0854679400184463324041817700b2412405a86850f261b2c35380b7055e072c1158243209a04cc09b800108c6356c1e383cd215e306e3608c6c80d720bc2b4819b0d2a088c0358d031a7a331c60d8d15055e32541f783f3199b42646ac4c95983634540e58223198e020c0bb80b700b202d434286870f261e043658713046214ec6ac90050796353c188831f09da42046a34c1b817e02dc3098241182f075c10a8cee80d70fd4417822302ee02dc02c806b022232cc60b9087196a43a405a853b200a0f2c34390bb197a0c4418f878119761c4c8404c17844615be11f8215196101ae2b4818f00d615bc6668215220915be1fa882f02ee016404180b50d0e1e04389806b182e1a243b687470d061e4433c8569031e066c11180bf016e184c60d8c9519fa18cc67384631a2208f48a582430ade31a267ec083017e02dc3098d0b047a452c121856f18c5339e2b4818f02ee1204247849119ce343c6388d1299cf088c05f861b0c22452c11f8171137a054462cc21518b1325630d861119f6340467a863308c6452c0b88c5b02a226f260dc3f5105e05dc02c8083016a1a1c3c0871300d6305c34287930e3a15a40cd85b90b62181c308861306ae141464a8c1b19f634043198463062e0f0c59a8bed097614dc156842708423ee264ac3f502ee016404180b50d061e4433c80bf016e184c2768c65047a452c11f8243042a15bc62c4c658c22342c688863308c62fb260bc0bf016e016430983ad079600ac188831f0482343467a8c7721b901ae1fa882f02ee016404180b50d121db437986870f021c4c34287930e3a1b2c34187910cf215a40c7819b016e305c80283c707960f34188831f0d823254632806b18ce054486d4c65810633f462d803702a2026a035c08300b213b41af806b06e242bc6324c9580b2333466c8cd718ef13b48404c1781060fd40bb86070c22184c60b8cfb207e307c69c8463155f14ec599822d17e20f041e182b10c5a2aba60bc633055e0b62345c6130d1633525aec53b166520be2b4818f03361a5411180bf0c26031c0618caf19aa337c6708c5722961b04667868b99b60abc29d8463166515a62b480bf016e184c64a868b192e09040eb821519251a2e2b480bf0c22441c2b48c9504c21a5465490730d16088c6478083182e05dc05f80590c0e1844309882f194a118c29d8bf1166618b431982b1193a425464880c7016a1a143c986cb0e3a08b41e083c3155f156418c831b1f7120be3458223191e020c0bb80b700b240141e58ca30052005c188831f09da328401b837106be1c4438987930f021974343800d016a033406380c318de3244629816501f91a562b482230c22184c0cf819d193a323c64a8215192608fc64b82af216632b434a8aa70ada2a8a34ac569033a))) (q (q (ReplayFast.packedGroup 6 0x53416890b3017e00040968009033e1a640ce80b304463374843817700b202d434186850f221e4c33886a70d961c74610820d200a24340678139055e335469c884f023645140018072921b327465283bb2289083669b82af04190b4685980bf000204b4004819f0d32337437c890c8013000466e8009216602fc09686992086099482b8d08801342cc000812d19fa02cc1118cdd210e05dc02c80b50012415c0cd904319020b4466990050446000466e908702ee016405a86850f261c7434187910ce202cc64d811b191645146914c8b81760164188800306c20dac0394c81825a3482168c00119ba3422004c6890eda1d1c34287930e3a1b2c353908702ee0b4409b8135001232041578d371a8640148a28d3899031a243b687470d0a1e4c38e8d0b1a1e43746678d151a320ef431983cd0902123c2488d1307160fea168c177016e05341688c21191634dc66a9005029e054469c8c8118c614ec02583c1079a02a2645c6110c260abc1068b3516664014637c63322c530866708d43209a0abc1218139000e08aa168c6111a16333c68a8d190c6612040d3894a816704b4111800119ba421c0bb80bf017602dc02c80b30322064c650869903d633f405a86850d121e4c3b686a70d961c7437990b305a2401416a82af0de2356431982d88de30abc30386110c2614ec231846507762d041178231077e30843179080885732a42318ca485ab358c231904685a3353c23186f11a9902ce096800102ee02fc16a819f033a02cc34c82d118de0f0c8028ccd21ea0abc643908d0855321e65683ef19490f0e0ce819f025a088c0008cdd210e05dc66c8ca30786046c6944c6f99ba343c66686f88d331a6413182651a6e33346a1469999ba342c6878ccd21f10b4605982d5033a067c0968223000233748438177017e016405a86850f261a9c36583c3200a333433a82d10266001c0678231211232b2168c2d5016619d434187910d6a067c23b81770c220abc1688cd48ceb1a1c3c08699000233748878cce8787328c6878d37019e44ea059c2d5033a0f0c85980b3085710ac67040b38002337409686f9016604bc098814d0446421c05d8059029e054463783ef218632946448c691a9a046c0f4904b19da090c01a81c904561b343c086610cea0034039831106d60d82637c151016604bc0988613208e413463683b9075e090c12b8b25045e33cc6a586cd0f02198237cd0dd07de34621e1c2d5033e000466e86f90786319e87c917287870b540cf86f9026205340968223000233748438177016e016405a86850d0e1e4c3c086a70d961c7434c890d041a40141e18ce121fa336c1dd853b077e08bc1e68097048602b462b43c3826205340ce822300023374843817700b2053c0a8910718de314c0f483c2841b053466c814f02a2321c63381e920960834675490d8446000466e908702ee016405a86870f021a6409680bf0176342c68790dd1a32444c0f48ce30436084c27c8d168df305340968001017e18442bf8ccd19b2054463381e90df10b56096822300023374843817700b2184430981eb19fa0b540d0890d2086099405a86830f221ad46458d33195241bc66f4d339916000466e812d03d6088c16a81a1121a410c1328cfd210e05dc231906d200a336c6998ca4a0db04b4111800119ba421c0bb8cd9194634ce08d906c9917088c0008cdd210e04b467e817700b207ac16a81a1121a410c13280b50d0a1e4c365814d026234cc6458d4e9a6704c40a6822300023374843812d19fa05dc02c81eb05aa0684486904304ca02d434287930d96118c84a900519b632940a78151191231a40f4904b048634ca84ac46319b235346a3c1512185243600082230342415c09680bf199a348216ac001025a33f466e81eb0446421c0bb8059033632841578263016a243434287930d4e1b2c8598133000e08ac118824305aa353c6b1900522c50b56111800119ba421c0bb8059016a1a243b686f3025a02fc23190470c6645a416a4cfd817e43848a18d4f22ce4122486c14d0002337409681eb0336328413182af0446421c0bb8059016a1a1434487930eda1b2c37990b3121a353c6b18c8b99be40140a781511ab2322c635853b2096090c117490d9942098c1578463208e18cc16a890d19b24014345490d8c22184c0d2890c994334dc69e900508c634e20f5d0dd08c63452096c22300023374843817700b242cc875812d199232d467e8265016904b60f590b3000233743099095025a32845998d47033e342c6a1916d213714ec69c4d47a12a04b43098ca11666184459a909b2166088c0d085672085328684a812d213607ac0bb8d471942067c87e908d1939328684a909b21d642cc111800119ba421c0bb8059194245c405a4ca19a8e42546504d47a12a04bc6a35095a13607ac0d19104825b04b484d81eb21d642cc111800119ba421c0bb805922de425405a91752205425684d81eb0446000466e908702ee1a143c986a7026a033c84a8c9ca2df04b484d81eb21d642cc111800119ba421c0bb805922de02d48b89175833e45ce68582651a8545c60008cdd0446440e0d09103208545be0f581770c221a0c3c886b5194211dc0cf90fd05a3325408d82d099431a0c3c886b52136088c0bb86110c26068482b8cd3194241be08d906f0359328684d90eb000202fc05d80b71952) (ReplayFast.packedGroup 6 0x27a0d8cd19011a06c46838215076904be30880010919027e88a809f025e0d840e382b18632020c0c182b08633030c18c42b1a00a358c6a783f304ca016405a86870f021af41588d6304ca353c02c90d91a050d8604f812f1a2a023c1368360825f445404f8d631ab204bc06380c319be31ac83c8d3d05b2345429d82af076609bc7ea8d2a876718443098b411ac60ec42b585b90b62184c59e806f09fe0e3459043b19a06358c2dc85b10c26353c28284ed16790b66136914a825f027c6ac812f038f426469e412fa22a027c6b183ef010601640c1826b016a1a143c986a70d961c740978cdd0de23452097d115013e358c1f780830306016413580b50d0a1e4c3658d03025e345429d82af039608c2097c09f222a358c1f780830306016413580b5011a1a143c9865d0d061e4433c809f01060164309826d229608f41208c6b0486071c018867501320ecc097800c813f0f0c04f82b184de0ec204fc09f0786445431682d90cf6030c13882b08cf744541e1809f0c5a0b6404783cb063e0c4412f9143030a020c02c80b50d0e1e043898271222a04b402c8ca119f631dc69a42d984be16c480285b90a0a450c0c2808300b2184430982af05b202d406190c3183618cc59f84ed21790b6612f81850d121db4379847f05b102ce04780b28c5b0f0c1d8c08f000202ce1d883ca813f027c136809f0786023c30980b28847159c2b590ab0262271a096d0431a85027e04f8d0b0846027c1388d0a813f027c137809f04da445468c862d018604b204fc3c3011e44548a181850106016433d809f00ca33740f590f9016a3f146868cab07951a2e03282128cf7023c0008613018604b4215c24107930074060409fa22a0b2403585b1078640142dc8505011e450c0c2808300b2184430980b50d061e4433c842b0c6618b411e82410056075c1e4809f02622d042b28b3e8ceb00c404e409f879a090c02c80b50d061e4433c85b10b721414308809f0cea02944e58565139119d662c8c5a8c5b18cc88a914301060614164806b00b202d434187910cf216c41e190050b72141404786110c2607ac67a84ed167e04c409680311926026a215c08f0106184c68c823d0482090c01581d7079233cc1e683db006a027463643c388c60f0c215911508c6356c319862d1a220abc3088613154d18b613683c3a22a118c6ad80010c22184c31683c31a22184430982af0c66219c43180c08c5b118c004442b84e234e2004c6130011108e000906a86c3184c0d8836087870bcc69c4009811a06c400443b1803e03021b0c241182e340a18dc27f0af5088e309820d811a09e4059c24100560f2a005c2790af500261208d0103ae085467640018c2202fc11180090186000462a86c10af6457a000c009018602fc30980b30322064c00590c3041a4384000831b1a7a35646b182af16b90c6e000820d0012030c00590c301660644308861306362ccc59a83610c66426a1b0c611041a184c18d8b35017e4384059818f195a107423e8d61095a2cba18dc001016606440c782af193a0c6c20e8d3a863702cc0c8800b00020abc84b8d36800302fc000800b21c2083405981930322063c66e80bb0c22342c6878c971a2a3464319841d1a260e2c5c2836106ce0c7427c8d0d06fa345a106c0090186002c86180b30326063c106831b1ab20ec420e8d568763002c05980090186430c18d90971a990c6e00580b3032602fc00080090186438416a8cdd03d6064465082af031e083430984630a76353c84b8d5d023e242a168c4ad0801002e05981930322063c00480c30002337430886132166002c87f83b1055e2ccc59a83c10a7618cc168831b19510f066b1842919590ec68788d3c801742cc0598193031e064400480c300023374096820d05620abc18d800b05a10c6e21483198d8231aa168cd5b1ab218cc8b2400b8002337400480c30166064c096819105620abc0c7820d019e42cc0588223210e02fc18b84631ac631ac29d800b19de07a40da86e6856334f463184630d29083621586c118a504b668a8c5d08c619ea059c009018e02cc82b8cd28167002406380c318ae1b0466d800119ba333c8598ce10a76184c66a80b3055e0c545998cd707660f8459240b38012031c0618c570d82336c0008cdd199e42cc670853b0162088c8438cd50d160abc66f819d1922033c0058ccb03aa095c842400b80b200d40e4912f046100260008223017e04b40048cbd200a33348af4009825a088c0008cdd210e05dc05f8059016600240c7819103261a6467e80b50d0a1e4c35386cb0e3a0b4466682d1200a181c30883b1041a24340678139055e0ac460f8d3d1a7214ec8a283c117e2002c18c831b0c5a41cc116420d995a08346a143b18c0e184460e8d0b21ba325c68a8d190c66108c5f842d19946343c69b820d819e0abc09c4009816604b4111800119ba421c0bb80bf00b218443098009033e067434c90b3041a0f0c80282d107621a9c3c98685016a321c87a82af166a2ccc846857119c10ec609a8137019e0abc64e42d1817e0004096819f0d32088c66e908702ee016437c8675016908368598009033a067c059812d0446000466e908702ee01643088613029a0b44106884f200a321c87a80cf055e2cd459981390ae21aa467090470f0205441d8866118da2c8c6a58d52909f33646a3868c841b)) (q (ReplayFast.packedGroup 6 0x7aa232c04300f107ae3088d1503d60f2e3198af4845f346460e85b90b62181c30886131a1e14141178aa115de2c3458482ad855a1194317853687832cf409889c707631c5403a43118a760ec20e9c3a70a5e40e403c40d1821a004c03a407d9a3216e42d88d0f0a0a08bc632406f809201f2036c4631a5500261398286800300240004003891a3562000c00302220004309911500da32e4096808b029600a4698806d00de09b4685406da22a00040368cdd04de03442b4406d8006000430981d300da023c80283cb197a00a40a5406d83a6445403580010c2214e4068848d04da184c04580010296035c06490510006044402c806d06220f0486e8d01194a32240e5811702121a6c3b686bf0aca082a1e0c613011600040a580d701924144001811100b2021c1f7853b18f2325c08b81090d361db434480b5018e030c667865f18b90c46001806d0c26022c000814b01ae032482880591a32358c275808522861a6c3b68689090202d20e9c0010c2212342d891150b720d5c282806b0006000402c861100da074c1d6808f079600a4188831f206632ec6648cc721760dc41f9863306be22ac38987810d0e02d406186c118a9074e88a8003022200042b7905101a209b40e983c10a7645846ac43c1a0a20f02240c0c7018612022b7c5b10b720d5c2828003000218446648cb3198e15bc31984ed011a09b445480c081a3184c068456f8006456a2b4c0030222000466480b321d1074e2d885b906ae141468a822f03a514e60018111199232cc2b790e889d7016465690d519191206670865f18d908be68c84ed19e9074e3088d190c662c32068c08b0296006c060409f8e1e19c2037c0030002184c65c8d0b0116427c0a5406d830e062c6549051198d000e0368003018e0342036c09f0006074c88a822f025a0004037826f016634e429d806d128d01be0e9809f0006030c88a822f18c604b467d86c11a7214ec21381d3222a04b404f80030186318c3608d390a7601bc10c8b81071a34fa213ccfb025a16e42d885051a6e13b45f444218ef60f0e382870305fd08be1e181d28457184c54d41d3813e000c0619115018e18440e9822f0c5a08ac66e8d150c6601b44a5422b8006030c34c80c7045e44540e98001013e184421086f100ce08ac319889b018209b4001809f0c2201bc10c8b85071a345a210c5b90b6218441ab84ed0a0a22345f6863304550f0e1578003013e184c0368906876b44b455641b1879a0ff2056c63309da2fb2001c09f00021844001806519ba09bc05681b121c20ed409680c1113615c444943b5a28612020d8c26f06ae02cc88a868c815b000c1378001015a060c1e19079076a04ba056c00304de0004308861305e606c4001826f19ba019404f800121c202b42758427084102b609680b3015a0302213c613084d10863088d191a1618cc44d80c08563184430982af0c662cd20d8c00304de0004308861305e6000c1378cdd013e020c000805921c2319c05a86850f261c7421082b1000609bc8708065013e000430981b1084f0abc42d80c08843342c09680b3077634e20d8c00304de337404f80010c0e184430981b1183a18cc0598b3517e2109c2108d11055a14de29c85371f7102b60568d3889d73374240c09f0002184424686131a9e34546b19005055e2d746ac42b18d0a1e4c38e800319ba0004308848d013e020c6b18d15056235641ddc317228904be0c181851a790346000861104e2184c177830120f2334a001c0030013000482f4003813e000c068911521ea00242b440d18006000430880d1091a34f2068c003183e33ec04f80830002016430386110c26061488a806b025a02d434287930d961c740048d3700ce401469c80ad018209b468581cb155d02b6046913d112500260968cfb0b7216c430883570d29000e04f80010c22000c24691152286358c1f983ef20921bc2001c12f013e00043088613222a000c6818d070c662cd444b889b01820abc8a840038306020c02c911500d602d4344876d0e8e1a143c9871d0d061e44338809f0c22184c0688357200a02b400182af166631bc59a4003a00a0d5c03380010456000c86e826d001108ae3798d148007060c88a809f0c6612042478003026f0dac2004003891e027c0418003077a042e1e683fe81a705444de40038c222e1403380590b7216c4188800306d201cc27f852902162fca056c1830106016405a86850f261c7436586a7013e184c0d89047055e072c1dd83bd10b604dc11583cd012e053412180ad18d90346035809f0b7216c430885050de219ec34287930d961a9c0c1809f0106181c30886131ac6308c0d882af03962ccc59a813904562cc431880d301a215342758fb88df31e4c38e46f3811a09b406043c7811e0f1a378c5b90b6218446a78d550a0a18cc85a8bec8dcf15945f646bd8ace2f7a34cccf505b2316a34ac5050cf713b45f6856717d118b663182d91a150f0e308861302f20bcc66a43b58c223f2a1d9c08f07950d863088613215615ac5a043198a762a8a118c06504de0302117c6111f96333c16c8c5683a7346416c8c6c83a31a9c365871d03a1071e30881c683a30abc13181830106181c308861308ca0eec29d83bf0462217c1178b41079a156400381c903a60744121862f0266053404b8fb9182a306402680ae838f09f42bd409f825e) (ReplayFast.packedGroup 6 0x1b411f82d920ba07440b88243002a15ec821814b045e074c0f5811083a7000c82282710c22184c179806d20ba15ec05b81d1002a021c83c81770336067c11f82d90486052c11790430426074a0a5c001029630b2109c00304e2184430982f3033e415c109406d845601b4578422f8b7216c427f84810a0901b61158111000609c4308861300d908ae001905704e21844684853b0af6196a036c2f3033e415c036421380da32da0f5c61103d60d8430881310846272a0f5cbf10ad62fa20e9c5670dcd052e0008c2f18623f3c6198c25019e00ec0a880c5013204d433c812f8f221a9203ac0cb022a0422001c00300ea0194895812b02220ec403a8cdd025d0276014835280eb000c0458613013a06340a5802700ea074630990fa80eb000c04e8613011606340a58013003604ac03a8110838f000461d407580ea04be0008c43186e14ec890409d80060274000812f18790276001809d025f3fa4022808b0c36184c891409d8256044404580010c22184c61a8c4318620174133808702fa445462683ef0a7630dc879823f05b209b412082431866309401380c50076027481983b7033207aa03cc0652075000e03c800319ba44548ad412d83aa034e13e908280f301e40018cdd00ca1864069912503a609bc14240d384de02d61438001060e30ea03cc079000600041158c3c80f301e40008c430456000a03cc0d300f2000c66e90870456060c66e8c6704de01940008613189a30dc61883ef0a760abc42f8b3310ba07443c986850e2202d406280c1184a0674616812d1882000466e8c37055e14ec137836109f2312c30985a90b721864142851904ae136c59c412d87de0c5c309885d0c222d04000856b06be0dac20f8401093a3112069c1c7000501e60018cdd210e0194000812f00f230f469c8d0b19aa34f41f68463222a04b4633853b111e13ac69b83bb0e3a1e4c34280b5018a416c631407981a6356488a8d5b0c66000c66e8d1119b60004621861b0c22186403c912518d205c412e8ced02a209144b440d380064454069826f19ba1864892807904ba0a1203cc26f00ca16e42d8804300f20e9c1c784fd042508ae892826f19ba019430c828503a7416c12e41a1811a3eda056c2790afd01f634480b480d7011c7f440038002184c00180b7017e05dc0358cb9198630bc659808700ba099c859915b199208fc16c823d04820fbc6588c550486005401d807d013a03148778caf031e01dc647841d198901f60008c2f079e3f1c65d406b800602fc05b80010c2601f40e98c3d19f601ac685823f048233a429b82171a7d01ae0e980ad21ea04b4035800319f640fc69c8001187a01f40bb80bb0a7608ac0d090fd071e119402e8001187a020c63180c5016a1a143c986cb00f208b4023824519d106860d08d1b060e0a82115c18f033a13aa0e9c07d000602fc05b80010b7216c430980ad03a6310c1158d11048200ac117422b9ab6184430982af154e159c55141d3815a01ac03e8003017e02dc30d85b90b62184c0e98193045608fc16c824102e200ac1178083000230d46268c311866309402e83ef00760544062898d215e0edc4c2422b8006074c0c980ad00fa02ec188838f08ca0c4430d861302e208ac15782ad0a76265488c90e2855b184c6708c6d02a225f2115c6070c22184c68c8c1d18ba333c0a8898512fa2634156899083a716c4056807d06ae000c05f80b70b72184c0e98241005608ac117c53709fe3f22115c0010c2231347e781eb8796311a0e9c1eb055e074a0f5c1eb1a31074e3098aa3153614ec16a40d38002186c6268fcf188e30c41588c3705b205c40698c24815b42cc001407d8106000c0bb90a3222a1a34035807d1a7233ec0968d37207e0c5c0568c9d019e074c29d8d0b0c5a08fc674803b001a19743c98685016a10a406290da83a716c467d9115025a34dc2768001187a16e4282861b0c26109c59e8463026234f44e38193223205ba056ccfb222a04b469b84ed0b6216e4282861b020e063c64a8cd508c6109c29d8d0b0c5a0b640a88171136d01f62d891150b7214143088319000644542d885b90a0a02ec30d807d032602b411782d902e2000429c822b19fe30d427281d31a0908ae29c822b03a6431a29cc61315422bbc098898a845700046208c25186213b40a8898a815b16c42dc85050002186c3098c4d1a0e35540e98d6509d22a84577915502620b640b8898a80fb000c88a80bf017602dc309822b015a01f41d882408633356c86090ed161108be309822f055e0c62188c001186e0abc188407d80fa345229bc01d002a12061ca80788007184c001842b811a09b421543c1932225f4166897e815b16c42dc85050002184461a8c4d18823f3c0568c468763005403a409da15a0272001c0010c2244548ad84810782019c0018c3d1a7204b429d8d1b07621234275c001187a0d5c0338ca1071e01e402280430e2a438c4dc43b1860e0ec40de40038c22184c15784eb1ab62a9c319800289d70abc308861315362a8c231853b20a50f06240911522b616c400085b90c2614142758c3d1a7233ec69b812d00c213b429d83c1084d13ae2d891150b721414240915b0c260abc2758d5b21822a82275c481222a456c850822a862300043098319189908ae157822b08c60c446b14481a22a456c3088d0b1a2234641178357091a)))) (q (q (q (ReplayFast.packedGroup 6 0x18da64ac5cb0d7d324e190836499230a742d084cc86ab173435f434b8696005c1aa4c8f8d7e19ac2c44c8d8bfa16cc26d4c8b8e461b5a644c47b0929321e39487570992167c2084c8188061ca42084c6d8a8e31b263cc2cd056d30f62a88c3c98ef15343ca86f70a8131be35f87190a851bae375901b220131b62b3854098d706ec1874c678dee1c82632c72908fa318e3a6849298b713040164c5988f611aa62bc083010e30c4202873f18ab1cac2094c538baa408a177c27705dd31362a883d29897130425f802c988f03d40ac4c45886e30da621c7190d7d164630a859120450ae63ca828d21920ae2620c7110e8130fe14682b8987b021c04083d29877021c0428c32986f447c8114c3583460c3a619c4b90a8530c6202846c985f021c1f7871a985b004c0ff4c29863a0e1c7fc490d835a243404c4c25809e02a2611c051040930860c980c0983f055404c4c1d8ba2081260dc47102e9027e01b837106be027c0394c19808602a260bc2730af10b5606e82d4982b157c1f44bf384e20a125f4c099121a06ba5aec0491fad2d060c38108967f035c0c6815b02852cf602581008f230e9403d44c387461e42192c4c30b8906f688d81bc86470c9419185c4967312b41fc4b3584e24532598c16916620c361868628966312c414480a507fd217e12d885e965f010c0f48257015611cc0b74b25880a119a591c38906c920be25181c28ea701444178752964301cc58bd13701352abe0288fe6845703541154aa784e60a0a4e5c273050927261c78fd8938f0c144dc49bd84ca42a24dcc271050d0b7616e80c0932b09c40cf80c092ff067c211497d821a00a47fc4969835e026c486d0bf0d6d242e348867c920f009c08048ab851a0aca454c39f1fb1226e015820487c74194105416b82d60f8c05448978e3641da449c27f0af9223e24e8400911b103c07c41d983b207fa431c86305d1219e00e81fe90c709fc322485f87ca02aa42ec54f0d95216e1a1855b202e1362427c4d506a120be01381028f4b0f8405547a18c2a1c0c17c479f8c9e3f723cec66f0c691e6e36b87998e5e124a3cbc3d10e3a1b5a3c9c39106cd1e462fd85328f13100418883fc8f03005c7f6477f8c1242e22b9c2690ae51df606290ae8eef0214899476d810244e23b4c5cf1fe91d8e2e790028ec3184c805407582f601d23adc067018119d604086748eb300047e7475380a207fa3a8c61320111d262e78fe280e7016403945418c1615022a1c60b0a8514fe305853e8a7b182c29e446b8c1a11aa233c60d08cd13362e484cc8267020c099422d810a08b209ac083026904e6041813886bf017c1af4099810202621dfc087077d082e02e820a8213016c08443bd810e0ef204dc08101350a762e6829c8537173414d429f8b9a0a7a20ac5cb082910662e58418882f172c20b44138b96104a14cc5cd053117b62e385ec8c6b182431a42b38c1e0aca236c60d08d911a630684688573183c15c42b78c1e0ada15ac60f056917c62e385f08823172c20846378c1218da31dc6090c75133e2e484ce8993172426444cb8b92132a3a3c06321211d0e3c4877e8e6b1e2439a46a18f121a8239cc7890eb11b2e3cc86ca8da71e6436946618f021982348c7810d211c6e3c8882e8e0b1e4438d47038e0a1c0a377c7050ddd1b9638286e48db31c1436c46c78e0a1b1a359c7050d651a8e38286a28e5f1d4c3a847258ea61d0a391c7530e5d1c763a987248d631d4c35847198eee1da2389c7770ec11c463bb87228e1b1ddc38c47098eee1d6a2d2c7a50b491bde3d287628deb1bdc38646f18eda1ce235dc76d0d7519763c9865c8dcf1e4c38446158f42185236bc79f0c291b2e3cb86148d7f1e7430a46658f3618522d2c77d0b490036332800c8cc7198c00646618cc2003232ec65d00191a9e067805b20810da60bc83688d4b0194895469b8b9a43da34cc60d226118e630486388d2b023480c468d8b9e4042302c5cf0c091a262e78fee8d0f173c7f8468580ce3f0a057c089015d02ae04480aa89b7174426d421180ca0842107c065041d090604682408473023411c423b811a08ea326c6110c99192e308864a8c8f184432342c38c260b0a322c6110c89192630886488bfb173c2fe407b80c201ea054c0890151029e04480a6821b018c08644d98ba21362270c5d109c113762e884dc89bf174426f45ff8b9e17fa301c5cf0c0518062e78600858b184c16242c18c260b02072c08b01c9051604581448287022c0a14149811605221b2c06706c90d9e033836680db0eb403641d1811a0742341c001219519ee1908ff88cbf011c7ec465b80023132318c001188d18be0008c448c5b00046214607800231022d4c001187d15fe0008c368ae3000461a456f800230c22b4c001185914e60008c288a6f000461244eb800230ba240c001187911960008c4a884f1944314442384fe03021e5c55b0c510eee09381ae8763018c8334369810603340a7813286c30f841fe434f8dc20c663bb86d686230f9425842d9831e433216ac063229d0346031818f01a10ac632c8fac855b060c02e9134847f128c7f9423d89aa0d3a117c4ad038908ae02580fa84270594025810483d7064c24f81be83a7019c1b4414b8326122a088c7490de901b60018b17000641e413880870c36184430982f3208a02dc0bb819b033e) (ReplayFast.packedGroup 6 0xff2835cd17099d419e1b583fca0cb414c6a24fe19fc20a1282ec01f001e11bc1a64dd39bb20db46e9505b8bc217f2829c01f001e17441a85051817a0a12826c06500c2007c1d98fef80da18b20e7cf45039d346e68d91009ef7007c00783510ab60d3274bcb351ef53a461fe855b0a69073e0308067039e360474b80631c8604dc24e8e95023e213e21a87c8839f0dac0e7837706ea213c74e888f1d3d213e1b5840106d6073c1b883751d2212747478065109e3fba748c0651cf23a4442782151cdd073e0308d8506d6073c28187c508c2360a0e7c06100c635c420f849d1b0507360e781cd0b49412e25c85490995412625e84da9df3006c007847302053b6e05e85350aba0a123bec0830ef9320e00f800f0ba20d446414ec19d82046c77c484f803e003c427490b82aa242a707ce0f1db6054c70f4e0f82aa053c7074d9980ce018c75581171cbd35ce18b83bc9ad71b7414c4d699ad235d46b381511ae535a66b48d6b02a636626b4c155029e35a2485c09b121603e2346c5e10d19411e01b807306761b9c3394d2b8aae34aa822c4030bbd410e1ad8e80a017018c030900aa0831574800503b8a46376280cc55d0c513fbe73b82151cd93e56079841890e3100c208409f8626027a281c5031fe11f4665087999a2e0a623bcc7990ef11f163e2843f088621c23e2c7d108761f12281d0190a0602ec7f7848a8a07140c032800f003a365481d8f43043208547ca8f29040a40fe2958400a0771efc21f883e9b2b019c03180611bb6365420f8dd6a033140c80c903980c6019c7b78f67083e3b1a80cc0bb2032193c2455019817618042f0848aa02f370c08e8d8ca0173e3c8058d7b00c60184808c1151b19402e0318f8f00c2367a7c7cf8f023604847204f8f9cb6045c7534f458036003c08045038a06100277fc11b1dfd1f766e28ec7022e3a1a281c0bb0fba122c1d18f450a06211a7a3c2191d3d3d1605e806700ca138c2be8f419f1e3d147a084e51e8d3e3e8058f8f09ce3e42805c4e909da3e622bdcf6709da3dda281c0bd00ce01942f1857b0a0540262b58634a0071e643d647af85ee1c0c3d74ff5801e00742ad855f040d20b60d5882c9fdb3f741a847dd8fba3fb27f8c0bd050d1f767f782a08f771f743dd4fef8c9e178405d8301090e19227f6c5e10d1a3f9e1d1845a8fa71f4c1ad87c49fc715742704fdd80ce01947ebc4bd0a013f3e6a68c628e97124c399874a9f9703cc64e4fc7a0421784180868c9f873fa400a90829f6f010c7ec48a9809222a27d6c78d210504e6231813886530ca42e2420b84c2082a735c05306a5393e35f87190a79388638c87408fcf1f9c71088bb01e626a2710c0ef01ea24da3f3c8e512ea03c453647bb8f6a1f2407a87ba8fbb38843ee80f30fcd388607880ef101535967358e6d083e38fa107c065041e008c0604d638c2618a26b0c5e50c89175e2eb85ea9ab719643144c9183a60eaa266c0451fb1105619a8c91082a167c2d184cd1a2e0a6a648c72d0e621c243728c909ab3168414e4d57866a355625c84c89a1f16542cb8d0e9aa7151c23d8d530b3e165429e90590c69224e30888932085354e23d8547195e351a6a7c54f03ea0a7437086e30e121c8c265859f082535362a784470a2e0cd46434c8f8b92323a6a5c62702e205bc02580aa9a6312f46984d4788f6119a6a1c565097614f269fc33f068e00b204ec0130139344e2e68d129a7b36cc79883711e6534ee39c87729a73178c69bc6570bfd34d6332901b053134ce0788d109a63149c26c4d2b83e2133a694ccc70929348e39184109a43396c72781511bdd346e372878f204534662658d178e121b823e0c08901161f0268ace5702a237a2689c6df0d35210e3c286dd0d3520f625c84ca906f171c88f882b8a4217b23e0c471037605c23dcc7b91a1206ec3e0480f876e14f2401c51909951fa61db84668fc3112c3e5c40508251f0641587c11006210c14687cb05361b8c39188370896104c202883c8f9703cc41b47b98f7220ac3e08803106e0a343dec29b0dc61c8c68847b98f721f843de80f50f951f8607880ef101d1ee63dc87e101e61fa2688c4030872104a687c4131a1b0a6c685c6e50e61342604480210022022c080816c983b307412e47758eea1afa683c0b9050d341600880230409310e621853e9a071afc680c66b0b0933fe30786ca83cb183c0f24cfd8aa21b5a67dc28d1ff533d623d846899e700c403991370ce933be05c828498ab31543324ced99161042675c1531c410ace02780aa83cb1534112879521920aca0f1c1e303ca1712591c31d164533a604383ed0e35338e12980aa99c3065c15f814299bf176c31b4cdb84da0a1266cc26d04a2075c11c4ca18a9e328266bc4b909993356335878a99a737e408f8de2999f44342344ccd85421802665c4630779060627d820e819f06040678132998f1cbc36b488d807e2232662c08d04ee0302347c37b081e01cc34780f899770f941ff41c98392091488840af89be156c2ae80ae99730fcc272835e996f065406e810c99630b2410f82c0995f1c943d687410e32159c29e85930c6932b680d86fc99570c3c0b38628995311cc0528174994b148428c8a8a994714442c14c35859230d2650c4b70995327620184330825326e39787ac820b195c31440ff820a004c07f4c978ace)) (q (ReplayFast.packedGroup 6 0x15140438081010a3214410824b0daa1b443c386f71056164c2a146d38f0a1b4c1254c9f85be191a642c545010202141508c850ed61b641254c858c3e151404380850a82350c6368c3b0ac6212441288190a4a3f1a615c5450aba206440e8c3b0a321d945ccc7710b052e5e137868a972b009c009820497270754108420b8396082a5c6c6510c912d0619b8cd692d3151c2a8854f176125962a98a0a86b30d646758edc921b145c287851f180d22064408b970aca2e62440c56b0ace2e4a43fc5230a422e42433c5090a2e14545ca481b972214345c6442380c2108a3e2c0431fc911861d28fb687bb17547d3863485e70b1c179438189e20d921bbc4f30d150d861b0896103ea25921b0c1ef03e225d2169c439087e11145e341cf9fb2005c7fc41378aaa132202bc437087a21fa000c06300ae00040e7813706ea0dac030856906e20b4c766413780c601842b4836b1b260db41698d8e820711cc0ba4057826e00040e7810306d6015c1b883610066129424e84ab095a123c03180610ad218a468f8f7b1d523b3c70080c7024205fc0d8838086c3018c8298c9e80af018c03080010ad20f740e78c2b0e020dac7bd8c84800300041b582d1039e00041b584610206206c08b81cf06ee0dc43e2800107ba0dac05e848f093a0d84063805686c30d84784481b8f8a000408183dd039e206c08a8e9506d601842fd82d1121a0dbc6d0481b8002073c1b5881b08c3219c230481b8f8a00041ee81cf00c2206c3ea85fb093a10a46e8836f1bbd206e000836b0bd2117a3e2c00107ba3be43e247d3880a10423e2c36b00020f740e781030fa61f1408b801f001e0d4440d8fdd0bee117a40dc06500c2243440d84e905a2367240dc88101e6206a486c06105a2369a433c4290a051f4e08181150f8b00041ee81cf06d6007c00787c50bee3fb43e947c586d6117c00047bb80720e0224cccc709311ed624e84868f631004380c4a50f891b360ff84de8ceb0554250c0c512190d8682680bd0bf60a1c76d84010a6a12942e88d5a80af05ec0658057211e1ae40d9828385ea0a1a02bc42916823a5a000c13700ae073c2148283093612841b8837500020dac7f0435982aa053c709428386d6073c1ba837120ca00047c08f7b20ba356c7f8405780ae107c0e74057839e0d641418061020619d46d283dd039e1ec40bd806100ca36d4065836b017a015c03a86970d9a422c0628d6f06c2373c189803f0cba36e412982848d9b01940308db504ce3a3c6e54675839e0dac33a84008d031cbc380467580c219d2141c061039e040c1b580bb022a369414181c30ceb128c2148dda85070a0c20043dd86d61004030806307ba36340e7841f1b8610a424e8dc487bb073c1b8837500c2071c1b580bd00ca0f747af8d1d1e62085478c8285050e096420084a51ab50f7603081c706d60b4e7bd9053017a0a1c1fe840107ba356a11ec3d507f9073e169806300ce08f476181cf06d63d9420084a3083a3d9a11ec23d039d0cb61ea834c85a70dac16881ce850706ec3dd423d860e3fc20e7c1cf0206019c03287b51df63bcc11e905104ae0b4a11ec06700ca3bcc0198e1f018608f4141867d0132090c43382d3842a3baa141c06700c63aac06580e91b32423c5a08b351e0908f60338e1f00c63aac06580651de603a46cc8033017a02ec00d814d1c1e050c155832d1e0a061c1338b410d3a08540888eeb05a60bd4141824304a208f477b432d803602ec0a182ab017a019c1808ce11dee439c11ec06500ce3bcc0e58261018602041b58057003e003c88886cd0d9e198434082150cea086477583cd065a3c3411e8f068f6b073c0818969024203a41b587b507fa02f465482849a3f129468f4867801e219a4b4c14d0f75242e0aa890a8cbb02140e5865c9217031404d484f8d221aa21c0c15512d1073e0e7806700c240ea0e7c10300c2019c0318d91026e073c6d181150702213c6ea470d8072031448543818a0e01840338dc108620e04386878b0be217ec42941cf80c2019c0318d91094612b46eb841d1ba9040e081806700c2073c7a28d809a3f12ac3148c8387ca0ff20e7c1cf0206018c0308f451905335666a8580990b0dac03180610ad230ac6c7836f1b2e129425585fb1d2218a2081cd7f0002040c0338f7f026e12942558c851a3e18a2642c4a5017a019c7a28287190a000479f4f7f86d602f41fe8ebb8abe0a12759c4bd09b135fe0e7836b020635fc1b89067085200040328063193e3aec200846f095618a410a8ff51d6535fe1b5801f001e0d3400d800f0202040c09b846f00c214e41b58d7e9e7f0c243144ef98bf63a561b5845e9d1f0c047f844ef8ad613ba6bfd0531ef61f12613c6e5053d1f1625586288207309c1b5801f0036003c3e2846f08e20d346bf81031d1d3a362ec90229aff006c007810300ce01846bf8d8106f63a326bfc37506da35fa3e2cc2706d60fec1ee8ef90f8a3a3e03380611b063a541b88e8e9df3309c1b58ef907f53af679f841d1d7937361b983791b99390e20e8d90990710a46b84c2786d602f40338061209a3d146418d81184e360c1b68f7f1afd320e7a2904d06d602f4721837106ea320c7478f7f88020a1c7bd8d5a9c87073c03380631c86107474a4f7d9f1a3df41bf8f7e9f1b0dec1be8f8c9f070dc41bb83751f053f8683280bd1fc2) (ReplayFast.packedGroup 6 0x2802714cf6d1ec20f3c71450c782560b0a861c7af0c6d1b4623f86d0a183159c1db8fb5217614f410f82c90b3e0b140958fa89fdb13647f684e0a17b07bc14c50599ff2140274bc0bf033e40726a3c55b1d2d31662e8855b20d9150e30587950e761afc38c847b18b2351c095859f0b2a150c3bf821f20b13216203847f190a119a85dc5670a7a164c31b42fb8592068c17d50b98dc21c243f650b58c1218345f850b381d242be0d1816ea0a7183482950ad8d961bec17f50a38ac6160a7fac4331fe91d3e219874ea143154c511509f88fa377a818c47d206128062a885531401426e23d8dde8653193c19450998aa6153c50f50978c1a425636b87251f3d3dee2ec8f7a9ad73ecc3c285a11ad542462cb8798a11b101c233508ba0363562844c0710251421e16382c304ee08ea842c12b20b30b241624fc3a026408a2b6c56d1f86416466f4a0f8b9a2f3c81d8a0e9aa7354c11d50819f86416482d4d239aaa348c3ae50779ffa3552839c0f30825354e2608d52a0df0cdc676506d8c263efa832c5cb1f7541762a686d6a0b715b42ed8634a0a71014676505182560b1281dc1f91e1940963198fc091db03c447644fd8b4e16ac27e4c33843e30ca810c0150d49407e23e863493b715242a689da98b7138426d834918b5345e68b829e893306ac24c50098e5e3fd623e84929fdb17043b04fe583ce136a37ec5cb15f6100c2a68c548d431bf435081289fc3116c2fe4ced8b9633b27e3c5cb1f8e1b5a7eec0f3116d3f1e3918802865317843224327864e0ca2613cc270c2927fe2a489fe9f8712ec2b6853c93a715342a589d297632ec42ab855514012ec650f8559176127fe2a6854b13fd3e9e07a8e909f1b00044184f83809a02a27c0c1a90f413dfe68b829c9d23343c7484e6583ce0a6272ace551cca05446ff4f7d8b6e1d422cdc6e30dca1c8c30a859b082d3dee2e68c368e9f11f43a74f1988fa34a2336c66d0c913c3630584b90a923c267fe84ca9c9f182c25c85491c9d3c1e07a8c569e0b0c1c7f481c6929b06a40d2894c9df711e46944ef98bba11fc3bf49139226266277bc5c70b922a2a775c64f198521ce00088729dbb09b41204eab80520eca631c0bf1d551a0634082fe8e7b1cf46314e7d8a9e39f276dc029002e0402767c5230b013b362e786550c5117be07985ee986715246194ce5855233926b0c6511ac13ace3298644915740944554cfb8c1e173467d4c6f8e461d72404c8090b1a163c2a18e2108d920263ca8c6f0e762022755c24100560eca6ebca691bae29c22ebc50d0bad3a5e1a18d309d2b065406e81449d23408c65ec7850dba1ca465e4e8f8b46104a6ebcdd714e939f628a85f09c3f149425e8dca9c2714947594e019916105a3a1c12b05921d0c14582c29bbf176c8044dd7994629aa6e8c4b90fd9372e2f184fc97a315ac5e84db9a0360a7a461c0f501e6230a6dac4051862407c2084d99995a0bfa6c8c017040936062d386289aff14547d941058b9e04126b7cc3f204a1a6a6abc56517a5354e0eb84de9a870d0c26f4d1d869207f426f4ceb9cfa3a2c3198e8699c3171c2e58a7299bb15ac66f43dd89d20f72637c60b18dd20de2ea88369227069c4894cd788323326685829e90df00044374cb58b9232d2650c5171941331e0ee82750481330e2f086489387151c4e141c1831a070265ac60b0a9232d265ec4130b460a6a15cc60f0571270e2a789c2996b12e46374c0b8a9e302a2f8d11f0be1201e19a88068fa314243e84be9818a2fa23ddc0c50f7530763118c1c89df176c27743bb818e0eea3f6c54f0fd92d062a48b4088470224211465d80ba1972659c26f1f8532be7c18f7c9947159c6a94139830a04e2650c5491aad32162a38cae983f00e460f477784c61dda3b6c0310ed91d8e302876298ef06640a2490b8072242a61dc2731fa930ae2a48cd690ef151c6a147498a1232820c0c27d030101d602d8074849b19543a442238106021c6619005197a021465a8cdd1966088c66485b90b620932415c613029200a483883b3032e000a40ec64f20b503960cc80e482d7012c0b548198c9e4082406c017078920262cf846c8ff3020c0428c3e8fef09e4060424d89da14144244249849209342e685450106021c448860d0dae1c9461888828fe7021c7cf88908dab173430786be8cdb16dc16043d3900619b47d1424d8a8a0f4c126427b8a4a17f427f84fd04f630a403c84dc87a7182c2e6808701021afc38883d2849b17342a28081010a09342ae855b10f21b543f9424d849a17342a28081010a21dc2af87f7114e1b56125860b1f5d09362a2824d0ff2157c4048878849b1514042808103f2093436a901b0db2173414c859d0c291fe62a287f9101330ec25c87670e721fb2401c0f31a211fb60fa88028da7182c63b46d18bba18d2124c81d10561dac36c882b0eca1dc436988210c3e151440488490bc6092441285671856160c3f685070da217fa404c82b0eca1dc42a285651945092641587670e72151412487ed0aba157c40c88090972146440684c884931b4c41085450102021436882490d1a07c4292881890571b4c4108545010e02146a18c6d1876212441288190a4a157434686d10fd9203619b880c8da7207436987670f0e176441546d38a8a021c04080851876150c40c85930aba20ac36987ec8da3))) (q (q (ReplayFast.packedGroup 6 0x24c42a1812b159a28042e68c370f2a3e9456d8567054a427c5d242a5854a17343ca8fa508f622842e98634926330dc2e6865718b22804332872b0f2a1cec25e85e30bfa2b3c2188acd080a104c50c80f3025622844984a19880a104c5d580f31261150e61b8a01159e173436b87250d961e9c2a18ada942f0b2417b49fd85421a324e9c43108f2124a4b2c33119d9228e69f84d88a87150c23d8bab076e416c5cf48a18b9a199439586150dca101423d88a10c3e189c2fe8431082642cc69448a199ea136c1458e6483b3076458847cda07e02f237ec015004e1f320eccaf121362c2200cc0bd0032076440e843115f6182c37e4347868e137237ecadf13ce1bf407988fa8f7b03cc3de41d98c9e316429583f880332bfc00c89fd0b9a182457d86cb0dae1e543d387250dee27f456890c115d5006645085cd017a274c30585470d961dc400c88a30a0e14942c1856517f9006645088a3069202f445085cd13a6182c2ad85470d961dc43d382a50a4a07642b384df068200641648cdf12ca285a4e9ca191802228c30485530a0e14943658bf90ee215ac2c148a38ab618f47f648a1817a04ac85a88a10cae31644fe89d314ba04ac2e686d70e4a2d8c57585cd0dae1c944514a5d8b9a1b5c3928a5c93a742d42e689d2943b03cc7fd48a1a16a04ac2e688a113fa1b5c3928a1d14c229725b1cbaf22262f8a530caeb0b9a10148744a5d97762e742038fa8943b173485a89fd13a71b5c3928bc517be3004451c4051bad228685a85cd017a22844e985470d96185436b87710db21c9445185670b9a42d42a386cb0ee225944f348a38692156c095808b114628745f18e97186225942b2853b17fa3e6c2928fe493a742d409585cd17be28646008b63080a154c36586d70ee21c94234902512cb154c2c248a1a16a17345e28bc912ca22762b38d028f0f159c3ce432f85be43ba0f6c6090c16304a076c331201d02f605e80ed19c2274c1978a7d03da29a2197c0ed065e29cc05e8a65150a338420290fd15250cbe05e80ed19c20cbc89b8a390f0e28b4224913a8f9311dc249478793a629743b0c3b721290cbe53589d303db44dc88f4133950629844e991370dae1e543928fa50dee430207bc0f30fc103b605e878715e6440c86585cd0dae1c747cf80ed01ee2bf456c83b707a2103c89040f788662ffa076cf9f080a173488190cb0dae1c8c829841301d203b407b8b0f0266173420290fe82670cac20285cd2196440c332901b0dae1c940a682ab175a228444e8a1b0f920cbc7de812b030a1d84099828b053207b43544f9fa206173486586d70e4a2f1c5ea8ba313bb0edc7cf4787817a1e1c50089dd15ba112486c8af0a25b187c27049dda16a2eec2e6911e8f0f02f44ee912d0c1a173450086650f0e1124746512d93fa1734306911f8bb2311284bc4770c91375e23f846893bb277456f8acd15ca0edc2e69096974306ac17f49fb88ee119a208c405076e111c198841107a21986388872c83db07b433049dd93ba15642a58a0a93bb2e842a689fa8ec30a943b0908709be0054313911e93a7274c89689dc97c329745348a71076e375a3e4cbad0f922f847d48bfea23f02ac0b95113880a3ea2870c01500560d3285ac60d0c162f7a67ac2a50ec2136a61bc60b216916462c886e5053216742cb8c369757101467a49fd9756152c2a689fc97572eac2ac8a189d2f130425f911e92cb151c4b24d538c1a351e3058bbe869311cc2ad801701420d2487b481785260b02152c5c10982421a00cc2c3058a006414982a48f9b040489847c997c210145e3473d816e3a5a366c40319d900660458019225502f605e863d868610022f3d11305810a96899911e83ff022c0119086817b3164239855b03fe194c36690f7017a028400d80bb107e040488281c3054a04ac80587d50f9a10f439e40bd98b211cc2ad90f71aa6022405085b70c7a02f416041ff88e6156c2008d470d9a43dc40b80a10bce354c870801b107e040415381ff09be1704843812b02ba402c3e687c908661cf26a9c4730ab643dc40b80890142438488f42378d3224ca05ecd53017a08dc88f48178b7e170c20684df027e1d82366c02b002e12fc3664815902e205488f50f58bc243ac24380b721e9436e86d83b714711cf634c84790e7944ee51c90fb146144e625d85650a7d44de306860b14f544d605f82e7203929fe23e847914fd32161db8c84a26702f411d5131a20a0b0c0c8816ea25f171c2f8512d8ab2298a895c2c3058a02348895121a20617348908ffaa247022c04682c4a243168c87f4d09816e070c684511fa22600b488cc13f210d444e14982950059443e045808902e543be16282c3011a16dc8774ffb8b9a3fea7becf7d21d5443616f830ea20f1e5439d8698a20b070c0b751038c1a182c5f750ff95e62b6458790fd88f23ef287dc3b721b543e6306860b15e116463c78590a1ef0ecc1f450f583323a5a878c64f199943be32982df203a0b14876c2790c8d1a5616086950b89418e07c9063035d43ae32982df0c9143a63058aeb15a2439e3ca873b1f51438e1db8542a1c3174430982930982171286ec3b71945436e23c873d1f3d43663058f7aa1ab11f42ee85670c6911462288498a143151c85050cba196152c2a68a02a197288c2ac8bb69edb1654164853f08d2087c8284a018a8e) (ReplayFast.packedGroup 6 0x8dc5838a350bba30dc2e7865713fe173423e878693ff151483689fe96cf1bf400c8ba50cae173c5b38b9f175f15148368bb0973f2d9c2e48af115b7182436587a70c720b243ca873b0d322b6c095808d04da40725b3c5c90c12152436587a7173e2d9a5d2cba5046e006461b8b450b92199457a872b15d203dc4824ba5846e00645d28a7f0bba18242e48b450d961e9c31a8bab8ace28e25d2c23714792dc6095816e951314646a74447888e3f3a3b0c5670a3218d485b883c8dfb006437e876111d208dc5768b7115a62e942e690dd15112e968718b0296e32ed46068a8d080e11e42e68fbc8ec3006437e88e9046e30dc5b88761174a2e7c4f64ba58ec217245cf86cb0f2a1e9c39d8ad7147207e47d8821f15b71a6484286388ec32b6c58885c90ec12dc600c82370dfa23a461b8af50b922dc237ec019168a1bf25cfc5c90d961e543d3873b0dee11ec25c85670c763db431a4b81889603cc3328ffb0e563a3a5bfc5190b0524c62e486150db23e6c29d8d028dfb24c400c8237186e1bf40958b7f1702006423e8237186e177434c87250f5a1b5c31a85cd0ace2a225c0c01908fa08dc61b8be514f2159c2ee85cd0f392dfe5f386990e4a1b5c2e68a8c92631bf409589310b9208dc61b9107046e172461b8b718d961e9c5b3c47d0bba18d42b38af092631bf409582370b9230dc3ca873b0d322bd237ec6fd08e634245b382950b6e24c420084730202005c050834521ee187c66649318dfa0a544984b6782de2d9c88249319a1211cc4988a6716cf02fc0c8901c8dfb11cc37e453f897214fa5a4c5670a7d2d162a390989683182c83b4237a1ea08da508c60d0c162842568c1f90f331e6441e44218842162237fcfa10dfe0bda4a3cfc10d960b243b890a310310bf637f82fc902335345cc441185260aec56842379022104432785cf20da24b487c85cd0a8a251c09582370dae1c8c3928699149b200c47c42379556173436b86150e4a1c0c5d08236928f3424239894693bb1a6439280bc9023277409e88110c9e2932408c9dd1682140c23c8810968304f459ec08b018129361728a45890e330a4fac1ff210e0b1c161801d04ee0b9c06049dd882211cc684892d128f1bf414a9135126311cc8628a668dfb1bf484348a198621f86710853c882f105c6378d54882343d4208449983f234d2208c4990822006457047978532141c68c449988222b942e4841109320064474860b0f2e1f84566833314d2199439c8c2b03f228123f0c019093210445b887978c16172447487e1159a0ccc1db87968fc3182c2e488e90f2a1cec4ee8aba87a30edc1e8441189321042228c33520a5104600c88e90fc210445568b7f17ca250c3058450882323a430688a115a62b0c208893112ad22865a48b4508222d9a3f0c8e90fc22ab44508a7b0866243e5c08947142203cc0fc84149143172c3058acf157e114447188cf03f22cf2228c5cb08a11f86474860d080a1f8419b843319d91f86202860d0b961b5c39188f508961f8467680f3066a29423e9c3b7066e1f4c6da872d02561c6461982c6893343d424c890f1a8e2282496c5e121e122864878499003223a4450490f8932193c00c85e1121e20742188af10b9623a4305892d0dae2b3c39189f51f8e250a4fac337168210640fc80f3119d24b653c8a5f0d9b0cdc366490f85420e8c3004499803212645728acd0c1a23a41db890f0b9a4252487ca6d0b92101c87e48df8b9240ea24cc60d11d2172c24c881d0862237c496890f20a61b5c19b87231f96255a487c90f151124b6474881d11be10142e590fc921f0cdc82948e993fe2ec246fc4310b96183446f8b9f11e9237e306890f1f8e291224cc64f0bc2141c4b482a10c0210c446f89f509322934496895703ea23a2526cb6703ea29324fac5e10c9e0a84300843121f524b6306893091bf172c306892d13ea2e9449488df2076232a5d2c5cb0c1a2e7e0d58efa93eb2d244fa903b14892d8e3099087058e009c015840d03c52a0e2e48f0c89331834541860d0b96112c5b1849916cd2d8e19b87d3169731bc2674b418c16172c59ecffd16812b4640c8279047522865de8b4f126617244504a83991e255a538c0f31a19299e0b78b3d02e1298e0798cd68d2b184c34a4a61887610fc48c491b886a10e448d4a5d8a56207205ec60b20b9006600c83ff18b2193c05e46ff8cd61bfa50cc5070ac6207419484310f9109ee25e827a93a7158c23b832881c3038408749318b96112c24c492d96962284496489d8bca191a40acd031f820d262b182c9103104ce08a8494803300640998a83080200644988133003229ec00c8a6314e223a422590da826704cc00c8a308267100400c889d02660d2405e855b068614ac26c84c1097e2052099c89d003229ac54385cb026522762008019113a24c61a183490ab602f42958fed09b2022c74b890794fe140a44ec89d003229d400c85cb080a299c53f8fbc914306ac856489d80322f842e5840508f63ef4516476f8bb61dba3e6c5cb1139150e80486d6854b116c7ef41d9802a241a00cc0bd051243d405e82890cae31643e68019054a28045728c370b9a1b2c3a687951f4a195c2a189d30bfa178c0ec45439fea2fc2152cc37054a00642e6854b0f2a3e9439d89dd21aa2bd2152c0bd05121f3400c90f50cae316456b865718b2)) (q (ReplayFast.packedGroup 6 0x740608af3025602f4203847708d100761619087003a0b1a208c019003e12d4208845195ca105e21c8435123d104600f84310032207428384b508e2184c7668b450e7a3e3436f828b052a10445688a31080a11441f2817501d2105c19a8a2a88a3194423881b708a20304172823f0cd91cf600f84310032207428384b5168a21bc36f828b15a228ba36fc5e10f0d1b462b388d88be310e421a88c88b4b24f42218b788b2310d44904583941a10e446b4499a0d60a6200ec01d198911a6522846885f7006432c82fa85e319640dd8471093205d211dc27105e1007e5a2801f0b92284411d85c90b2228e211dc60b149108de305912e803f007c11d8236893311c41f28628846f0a2c11b42bd8b922bcc2038fb90bba2c4a11bca3b15ce440c11b8299053607e407988d6846f08dc2e486de84770af411d44518022040488742bd803211c43098ecd0a8a0af41fb8ae5147227d448742bd803211c43098ecd0a8a0a54145845113b60fdc09582bd0a7e12642c181f509721bf22c1ca31080a22b44ee8a5a893328bc24c89e28a7f272c40c4451803211c43098ecd0a8a16dc145853f0b0617c422885a503f2182c14589308be3195422c8ccc8b0728c41fb858313c91696829833513c111462288a2a8b072afc47c833501e6287a29fc01908e2184c76685450b6e0a2c29f89e315ba28bc32a85830a0e17f422c85171579160e0fc84b90c161724574883d0eaa177420385a48a7f278c25c85830a7e28ba2c1c459145e2aac55e81f90a2e0d2441e453f83f21b421e4c7571731007e00f853f11d208ec0f685f10792101c0f685c90e7a1f4c2c1473d8e722ee22f8c1ed0b922f6439c8bc08a7f007c29f85f08c6b04f439e45f183da08dc2e489ff03da2c4c2f881ed046e172439c45f18be2284a217c5dd085e18d24ffcc130e722fba366c5e3101514fe00c8b450d9a0fdc29f8ae513eb1144563453f80321b341fb853e93b700640dd847114cd14fe5a289db13ea174c29f49f58b9e2d8c09589dd8ace1fba4edc60d168a276c20288ad12463f1c52d49db96f6145c5078a74915b0cd428b8d229017195422c88078a5217f229fc56708fe1fbc31a812b0f4e14fc16347ef8bba11fc2038ccf0c691b365788c3713ca17c457a464b85ce04f4161451d866a147469544b588b224b200fc4b5003e08ec203860d11d2160c57387d315b1160e5ea906f176d12d600f88e90476440c5e083c98d9a2ea211dc01908e2184c2b08ecc803f007c57d840704750bee0dd82df054e0c3a11dc5c90bc2440c11b87950e762bec00c865103fe27d4095813d08d211dc25a80bd85ca0b0413c864a803f07fc11d80bd05f6183400f8237079228347e388d68793183411b85c90f2a1cec20380190ca207fc0fc89f5025611a423b86490c8a0b942b183c8896b0fdc43980c0879304f406085831159007e00c89ff03fe184c2e78b63003e2d142e284b507921fbc3c3c0190b9e07fc4ff8b63003e04f43288b6705ca03021e4c60d0b9207e435f87090f0e132a17dc0bd15e6006457889e50b9240ec283881d08b2145c55f40bd83fe276c30682fb017a08ee19782df027a0b0413683c904750bee2f085e51526277c4ee8a8e817b276c30680190ca207fc2e48471100e08dc5398a9313be207c2038a4f017a1c8c39286cb08261bec07482fb025604f4234847701820b9432442fb85860bec0b74807803219442e781ff13fe2d8c00f8b6705ca2d1453d880b07ee201c8294a7b83fe04f406049db803219444ff81ff14fa29ec4ed91370b9e17845b1801f16da172440a8a4696db0b7c5b3c6950c8d2bee2f085e522062fbc5098beb13bb14242b289dc803f04f432885b5081a007c0608adb85ca43b4160473988fe1ce2535ce211f51287e0fc8f7f1855126630585c90931282e30590e68ecb42442654739880e1b5c77c87250592431c234473783f2199480d873916d910be39b842e8a7f087c3b2853e8be3159c28c89dc846f155c2a48a22803317c400c8a0b142a08dc5e18bf50a9a182c2e3911e941708dc2f8801915c2282c50f860b0b8e29aa505c237003217c45708449141529ae5a2911e94172c0c305854d1ef628d211bc5f1003208dc582459183f21642503c7050cf127762ab85c90ee917c62f8823713ba281c57d860b0a92172488f4a078b9208dc5ff8a1b150a146481d49dd978a2f1c5038a6b14162d9a2f8c019168a2b6c2e489dd089217c42c881f91423284473e45f195b6277422485c9046e006489b8ca50be1277656d843313b92db6615840f053d277611b85c922061b5c3918af3080a104c074910313ba43fc23c812b08e642bc6944a0b8aae15245054adb846e2b6c5734b6783f212e428a85d91f652b6e6a9843d1493172473e4a458b923eea4eecb0f13de27745794797866e0cd45b646d18f2e207211bc6d1046e006457b49318b9234d2368c2370da22bea2c1c5490c1617244988e4e86931d7c3ab87030ee20bdc1a485828da308dc36889e68dfb42e414c46d1846e1b4487a8aff15d607c42a485dd08fe1d82368c2370dfa1b424ffc02722311b465758aff0ace1b442a48d010f55251e3278a448dfb08dc4f382370dfa1e1e28389fc8dfb152430585c92076251c52442378dfa195c11b85cf00322d9c5838a350b9a1e1c5f28baf15b51e1e00c86fd16ce) (q (ReplayFast.packedGroup 6 0x203405443dd8dd21bea185c54f102107363948716830f046c75a4109a20202ee6858c9c80cb0b2484b405780ae11dc281883f0ffe1efc4298fa30f0a1ca47e5883280af015c41c87bf00ca43ac3ff882705ce20ca032c7bf107e20b408480bb03861efc03380610036003c0e681090176070c03280570f7e061c03180611d4e362410c82a90bf63aba0e6c4291b46045c0808e5e80cb019c03280631d4a10a47794187839a061c3ff41cd907207348758826839b20fc21f80bb00c6018400d800f0386040441e4187907e10fc4c688390176019c0318061030e07340e187d3061621ac0d58ead08523c2a185c5d91a35073603180610ca6192442983030bb21f4c68d4187851a000440e883114ba14a4422884703ea1f42084c7bf00ae20e441f80bb00c610fc08490391b2a3b4408d8f0f03860c2c18186488213140c22e405780ae04242f4845c821320fc0848907103d0426426878a80af3d1405d848b107e019c03280630fb618243ea85c70baa015c62987831f4a11f431c8d951f163d0c7688e4704ce10941ee80cb030e045c08481cd07c5015e02b87d5907e1f6c3ea847d0866140c44247d58fb63d1405d848b107e019c031847d0a0636547688e47022e1f523edc823107e1f6c21f884d111222c2426c83f109a140a4c6c06700c63d942148ec487870f0c81148599d8e3bfc6e246e98dd20ad241cc83910b220fc02b85d3202a408a41cc83f08f220e215ac28d0569222674687850e523f2c444489f880610b21eec4ed07b9216642c885290a3031c0d690d100e51e2e41f88510176122c3c588850036003c3ea810108ba03cc74d4859907e140c2f0884c90a311f4458484d88fa2162405c4491f851e3e08b81151b4d1e2e02b88850866227a3bdc65322190b6e05282da8ee7157c68e46ff8a923552211c19f0845177e0628c1e84ff193c13f41fb8aba07ea2ebc5cd1ded09ee2f1827a8a3f3664880450d85020302173c803051a29c2076c9010ca203b456b83f7158e110c173850d156a147c3b9877b0e6a1c0c2eb827f08ee2bc420385df161215d450b881884ff1784322827f1985175e32880ed15ae0fdc56382e7109a214406084830a46143455a8cc30592147c3bd87031202184417c86ff034a27b44c6855f01b5147e17385e101da2b5c1fb8ac70ca2147c24e86450ac6148c2c3451f8a3e0b9c2f08651166a180228fc2e70bc219443238eeb0ac612742fe85070b0d143617385e1120203b456b83f7158e110c3288851109a2a3c3238eeb09061274060857516120d9c03d835b00e23752173c90101da2b5c1fb8ac7161e147c5b3878b0cd616240768ad708de1944308878e83ff403420b40ed81da2d8c56d880b0a422c3a076c5511202158c076880b161e11140ff8b090a1a33542eb41ff8bca15d40ff40ed8ac615445638ae501da1cb43358ece83ff1544428884d1016030458784830bb22e341738aa30c1e07fc5724b678bb211142f5480b8ca2178440584590bfa141c60b8ada96c72b1c56d8b630a3e2c3a56dcadb16c70ca4428884d132a206256dcb0f0aa2176448084450bd61e142e38ada95f717942ba864695b743e4365478f8a8a153c31485d116051abe07a910082af055c357910081c7191c13c8adb058a038c0a243c387861e3a549c27318412a3e17182e1018129ee32882e103f129862a38551176d296e7428dc3022e3b1252ac25d05020902524c089011e0fa239cccaf1b9e1ce46ee40e78b6a16dc0734a45a0fe19ca50fc1bb1835287616688ee94270f1400141fb898207ec26d4a11831a0bb2507c17502e227fe06b884a93eb3cbc10a8dbc93bb0f1c00149db805a04fc895445388a62e72123c225048d252e7c78d9f202235ea470c28d11c124c63198f169243022c04682c6921f3d447b086331ec521ce047887291d3067c16148e1859a0ad246cc19705d923260138c2c915b41340b8817501161d5406b90e500a6000c439c31f005921be1e284bf063e137a41ec7d31cc2360c08d8e448fa71e946c981211d591e9608a81171b491e1e13b82408be317c44ef422d8a7608b23aac02b004e41a43a7c3b300051cf62e68ce0827704ec0b7818f01cd1ce61b78dd48e6f3d547b786331ee510462088ab68dbf07bc6b7466d851a0792325c1ef0d3518d65a882cd165917c652182251525169602787a48b233cdc78d82151b850ade1669027213a0ada15cc5cd0571160e23e847f128114fe2198a6088d311e44a5441780a60402208c2cd1549036e2388ecc81b3036406d85c485f70a842ff42dd81e61d3a16dc47318290af61468a9c83ff171c622401f85b60b7200ec01f003a006423884310cb206ec2598635091a0b7c29f82fa83f309cc32340bd8b4a10e42c8401d803a007c5a280bd086e111446640bd886e02f425c8445127502f62ec844511c207e46bf401d968a007405e8b0f097207b42e48af3057a0a2c39c8b12817b104400f81ff0179104600e8b45003e104423481ff082d11a620880190caa10c40ff8469051616dc2fe850715a210d45154469882207fc30585c90e6e11a421a873914b511a621a8a54882307fc55e844311ed07fe1fb8018803b007c00e8583003a006400f84b5017b17c44f1401d968a007c2088b0f0032182c1fb8ae7003a0a2c51d8a1d0b21007600c860b07ee21cc32881ff0c96) (ReplayFast.packedGroup 6 0x37b459a8df10cee1aec33886c902220a1c1428fd505ea090c6f391110eee049c0be82ab1bca050c0d6422d84da32b20efc0c7024e01ca0bbc265045904460ef8deb0222359c0bb8c2a85630e9c05f8285050e0ab620082b107f905de0888c371acd04460888df1166a37ba088c39d1bfa077c6f58177017e099c0888de3032a06740c78de51bf6379c04180c7055a0a0c18486b505ad0c260ef8deb00ba05dc674871b1bee0fd41f88dff1bea0e34190838085af06cc247849108020e8c6fc42ad873a37f46288c4f06120d346ff83a307fa10044e5855f0e0104461ce8dfd02220d3408d83a305a2379a088c1df1bd602fc6288c4f02220ab46f281991bf6085420e84291bd20a146fc8df504b20e2c3d8411183be37ac1338177017e1a747ff81110cce08546f48def050a0a1c7ea825105ea379c6f682d7018e02140e5820b0c5615cc2718fd31bfd0e760ef82191bd5078e0f1824086ef0e2c1b341df817e420c00a81d503be3fa46b3830906ee37fa0efc0bf210600547f480bf050e37bc183830103be379a1bbcde904360ddc6fe430986120d366fc8cd3024e063c6f34309869a0c246f3434d817e046c6f1834d18ee37aa1a6c5ad069a37f408d8de31bde17ec6228df5018e05dc02c819b1be209ac0ca8de5010642a4852879308be0dac1ce8c3306bd31161c8845e8f27138c27687931be90c261a683088b5b0fd42d68dfb033a334a1a6c0bf043237ac1a68c771bc516b61f983ef1bea37dc27bc38b0cf50d3608d8de722b237ba184cdfd03c30e8c16841df991e37f46b380c71be205dc05f805918a2313c03c908303ba1a2c6f78de9002a00ac0f081df1bda138c27c84f709e617146fa8dff07e6311404f90cf1be600d41b58287069a0c2414285ad08010dde05f8376991f323c6b34cad84a20a12647cce7043607546f44c77a106009c0874c6fa24a37a2629ccb318a5316e1c78a451f91314e6f58c37185730ac6fe4143829a050a622c08504c642a2321c643093a122a342c3210d0930de1d3807a98670c4c6f94c2da0423f62615c21700d637a2375c6eb0569309612b85a487130e241c04c2385ee32b485e4b338c162cca337c66f1a412a7e55882cd153d2ace55982cd154123b6476890496a33bf46cf811f1d4d10462088b1293ab047c09281271c79258e5a8899d01ea293a4b0c8c3127d22ce45989d512c603cc4b049d581de03c44ea48b3919a22cc07a88c4966718343078b32983f3b046df44fb862632e20c0c18109f600ac0e94c0788ba3492600c05506a52fc60618cf297d7173c6724be58b9e0aa461c4be3943a3c7c79d82151b8d287650e8219042e36a250ecf13043636ca45ec8bd135603cc4bb48ed943a23c2461c8c311da25ea5f0c217043236c25efcbdf1dce08646cd4bdf8436085c6ce4bc9898e2dd2340c1ab0d0212525e3c05322912d8e1668b629417152c5054bc5870a136250bc0f51ff50d661ac8a16978711c414840b78a4202da3f0c3b70a961f842334bbb8d9a074a5dbc5c91c9d215e2af8fbe8f73154c7e040b7816e215a179cd151c9502e670c8ed502a6395a05bcd070f7202dc05c8507011a022c89182df05e616dc1808d36976b054c70d4bb18c16151c68949c19c1e27025d7d1230f7105460a881ae967b156c62d4297805600a414b451b8ab61362215c42b04b9109e28d8b3c8523184421341378a2e04da075c29101d60a6a5cfc5d1173d2e965d28a729753236c47b80f511692e9619b8a648b2715542c94a8b846213fa540ca8b03e2277a4ecca8103e2276244dc05511360d4250ac1f503de28525cfc25704012e762d08298973317442e78534971b06ec2594b7ba17e242a5bcc3e118492d062a48b408b0726bc079897888d3160c234895296db06340df4b67832606347be4b638c1e3f0259ec1f50b252c8630686649613157426d427b8c9e09ec40c48e9833223a2147c28f05352b6e3138170956b032c0bd9062954711c40a249f1808602aa4e8c04d015526364f881f513a1241e20387e88cdf19bc483898c8f57156c270476f8a1215ac3b7466f82aa263231bc155029e381a13cc2790481163630585470c6e1c6429e90bb0b1a19ba31bc7ab0d7e162c31b4a718ca62a3c32449c1938237d24cdc99b1bd5291600b8fd8942f37e472981511cc1270672f81511ca1266e72681511cb1263670e814f1c15241e0a98ed8910b148444248b183de07c45454889911228d40f789e8911307d40f889ce910b14642888c06806b00d4039486ba02e049c08d8ec4830f21ac093818690d736b408e8d8a90a3076c611484d824e05e4428484782f6046c42848459d3e10a474c483f905613aa41cc2670e350c5e18b83eb06bd20b60188072904f06640a14823833a433240fc08501063822408c9c1117a06ac4cd4275897a149426d41dd83ba09d484147dba20a063c0b747af808a04023b2c7af19b917b613e868a8b2717b42c987648bdb35ac2f646a38d461cc209bc3330b0234ec09b41f783ee1a6a330c4331f3a198443847d588c63b7a3c6c4ed09ce3da23c5c23300311e160c68b3c8f07157c1444663862a010433147178f1a084209ac033019a053c0638135148a01ca374c1d300560842347c385117d18e60668179026917561bd83cf16410eee248817f0775140e06e8c76884b00cc34743e387b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc403180610ae60c1c41e485388062f72407cf651e6e13b47b947ff8a96203a3f1c4770ac63aca07dcf291bb608547a1405780ae03ec3f18ff103760a9c3df8f45201503ee15388530f7e053403180610036003c07d87ff0ae610c47d3883297bf10e44384b9d97be3bbc6d382151de91d5e3ab86dd173a1fb266ec55d01b52276328889c99ab10a47434cd38bc61802549c45900ad09de16f91231525078e13b81e2950f208c8698eea94ff0d0c28d459b8b360a6c2ce85a31c012766295912d0a5617f4260c5b309b9075626081d509b50bce50a89d881730bcc05c8155029e381253bca7f150e29da667c6d9048d21fe28c887e999b02040438e108b1b159c2c646978d2e1b9c19d453b85a614ea665c05f07e6429a661c407169d0cf6207803f06792fde20d8ec2808f011c1024a198aa2162450c8584978b12ec2b287e0939718243078b428c7f18fc24547f78b9a03d461342ad811a1fda004c9cb055a0022543c47f150d2e9e23f8bf69087210c2f54b7385be0b023c6cf790f1a3cea53aca75087210dc4814a7591ee1114573493596e624d227fc5b70b8213fa4d8c0a50abe43da4b0c54f11d512660fa8519093124ce2a8879485f304ac17c48eb8a322e9a185c51706150f76293904880cb1d3437d81ab205e019424a42f987ba0be2471c11d1ae1230e4618961136203bc53a48a383f6228a460c38d17891d6e3ad893301ea238a2c1c8c10b0603c40778a72918324f446080f511d532e6731878f1d5d32ce14681f50f31114e227845284cf153c494426384ce098c7964a9f953e2c1a0f1c5b70b5e16f42e181e282a305e40a8413582f204d24a8c03712a1190e0cf86429693177480f454d8a8e2d22123c54d048d1dbe2a7876e905f064c417401d898a0072656c3eb1ae52e3632c8b8c8d3b11bc34e4c93811208c2416c0c3105918e60a78638970b0e94266481f8102207a568c19520a9038e17280e29013183440447998a921e623b0c5490ec1166e2e5859a8f4b1534568444182321e9205ec44101792df65c2847d16f905460628150991f065c66244fb86de13ea63bc0190abe41b2637d0131d1904b62f18e1f1fae04b48244c6b8a5234e262ac5510b01314e0d5844b092931462a88420989f3b6c1d94c45932a13e2148c46f05212dc60748b708eef172c3bb4b8d88e22e3261dc55f1ac5304e2a986649823174480c4c0f81ea10625b9c5670ad6303a49acc110aca304a48dcf031d96046c6e4424f812e3ebc12746ff8b92172c5ba43c98a9e159c1e486fe877f15ac1df44418882111421b89188a7f14fc48d8b73088624d214bc29706451d2668b8748986707d468b87ec98573bc475c811b1b652f8679682af1e5d29ae1db8a6b0a792f762e58c548b8f171c8944a9385be2a4c8754ba783ea132e2e686bf0c2a1c243728b9d09952e062e68b8096a303cc504466980be19a259ec6091f8d2cd60bd81ae8bdb048c4464135824204d224cc28d093113ce27985ec96470d0c3d54a938ca60c3c549864694df014c76d8350807700c401d803d1b55296e1918ff891cf009c01590e1167a0d4245ec8bd14b603c407a88e694b724e40778a6e871309441c449658bca1922431c8630c9125461bd83bb21a2077a212c0cd084924be1f68cca924f05c4025816e921b01440268172861308941844867809602a2088c90d02211a762d385b10d3919a627d83f30cd1080e01380130405206e2aa8549174d20362e68fc08f6b1ed47a48f2b042a37823dacbe11b6e086c78a4347897a149c1a3451f834a03bc28f47939eb23d3c1578ee4884f153c21347838aa225923bbc0f118a91d6e3ad89a701de29a23adc0f101e625ca38fc47d17b914ee29d8951086624f2364c199090d15ce52d85731c8204946c64573823e04646bd453b887a10dc49a4449924a249c224892e89f3196463543e98abe0ff21dfc54f0a1212dc2c08d3b09910e764358b508613151c89c42d78aba137a09fc13f058e09540b6415f836a057c86680e68547157c00c426f81fe252a107c62102e9082e1ed880d01550446433881a8193094c66d4067822215cc6fe82d7019237ac033838d08020e74885878318a237bc76682a2819309bc27c820e80cf15cc6fe82d7071a03246ff811100ce1bcc6f6839d22160f3418483e907b20f7c6fb8df307de14ec18a83bf04161c7a34ec55f1ab5199e1cc823c8417435c10545ad83ba449412e43e998a2313c79f8dee861316b46f584e30ae637f41f480091bfe13b46fa83091926442c7e68289073a305232ec4c50a5d0fa62d68deb09c615cc6fe865d139637fc2768df516460c242978c9322160e742ad83e8861315cc184465d8b5a37ac2b9828109c637f408880c91bfe13b46fa875b071a00941b245ad89c62e5a2b9cc531ace086410d8c6f1bd50e26023914083970c741c440c99bfa31446278273182e03241fe839d1bde0a1c75d8f3e819313cc6f58c371ace0dac1d183991bf237cc01b8def1876379c06381df0192072a1cec3fd08de10021c0c17f19d10d7e24f8ff2869b09cc06042d79bea0b5c6f181110852107c6fd87b51bf10c261c68dfc85af044486641cb842a37a20a1c38d1ff10326338870f0ce60dac59a838d07320e8c6f88df51be637e41338313045a37b40e5865d0192050c1398dff07e613b41af4143845a) (ReplayFast.packedGroup 6 0x2472199c333122d1bfe07986fe9a0f184424283f7078e437c0014b89887e2e223cdc5510f35111600b84448cd30dbc334494f85ea253a004d115001112662a784988eb705343ad4cf58ca215e43224b2b8c1e182c59543a189be0e8426d4cf380060c040e3486f90de000a65ec1bb08e229c66628a708bd703d46878cbd0bd5171e2ec85c69347151c2a889a299db15442c44ce9890603025c6c3a31719339e21f903097f739d46be82151cd127d64fa8f16864b3fa45f141db83b60c925e6cb3708662cb25dac51117f52bee28c8bcc809b01345da42e18ca60b8457d4ce5975a10cc5d14b3b8a322cea670c403080e269a14ac4bb02620a5266fceef1d6e046c6d749b188e626c21c1c5170705334e2a987749817151c6054ccd8a8e15944cc48638e764232104c3b71011025e5068ba3012e26ba0c8c49f032106860d082090c8d064643181910c91330e86988230c9132e68388197033219225fec43905591e3e1ef85608ef31de43c78d86922f246448b891c97af154c2a788d297a32f5c2b38bd097af355c5eb479d8c121e7238fc71f17f932be2b38bd8990f2ba454ccaab059a2a62133c55104cd310e2e48f08922b253c48a4be7a24e2f9a449c93511252ace2b28ab297db371c780811b1d912e465c8871f0a1211f4643471f8e3e11e45f64b9197fa14245c84bfd8e3e2ff25c5c8810aee1ed205cc0b91ad11de665c81210236392239cc739195e37343bc435180520d4248dc88112352df676881171d351e3e3c78d96817302e410a863696ef195c6694b5f9e6e047c75c4a6b94d6139c2748f6a94d73ccc2728f3c84d3031483a426184c209a46dd42459e2638941228f2c92b3159c4ac4a1196ee2df423c8b8a8fc700cc01880668ef332bc6e941cd80e20732264c5251a71111e3bc8588883311f43b743838b961afc38483350992167c676430b86161f8c22341cd866203c41c181cd083125b611980c0929b3edc6d949138806330a480c5470d9508de11b85e914e908de11b890114720f4c57248bb80e2087211bc5210a8e08da34acedd04b90186030869512d904ee08790cd01be04ea2eac8bb129a244c5af414181861752010c021028122b62398a108aab008c2aa482b8c3622b21a0c4bf06810aee0418ccc83c70aec0f1471590561c520b3c16701fd074630c81d104b920ae009882b0c36184c0218045001d26663058c4282bf059c0af48e78caa0bea071c0bf01c5175601e85d4825b149409642958a9629aa09fc295027d155600a88e6884b049421241378aaa04da331c0870cc524963078d128bcf448c2f348bb933222ec0d589be8147005c051805321ed0cce19a83331249333e3298cc985be2dba662c1bb08e2287c06b8170976b095c0554965a19a434c0c7830e8fd3194c16f8964887b10f43f44ab38ace302227fc5c30b6e3eb427f497f88fa2e420a0c0290026179c4bf8233028203024cdcab3161918de4cd8637176a3b5a647c0f312091fa647d844f15bd1c7e23f871e865f10143f440e58cb2179416f832f21d6191c0cc80e4990f11e45f34c818ba2156c1484c6f81fe019a62ac0d715b50d061a0851a863b12f47eb831d20b1312e2388d5a988b15746ad48a38aba228a5c3ccb7170d253e40881a50352253a610c65f00de13825efc47917f92e9e07a8bdc97232e9c5ed4239805608e25c7cc810f4d15661958870888b0f141a280a321ed093e2ac824e886f111421b89368aeb15d40604b8988fa40b468847a38c121e8a5c3c0d506b129462398a50956b045455a4b7788fe2df25bac0a508e605c252bc7c114ae2e3258ec43d16392dbe2bc8646830f061c5b78eed023e3a8a5b7c1871b352d065f9830e8f4b0a343d24a8f896e30ca007c00f02e529c617681708eef065c0c883fd07ca2b6a34ac0611fb90ab6201877681cb03940a282950d29000600082ac8f0b00043c24277800209da451c001114529660008c8e94af000462248e78002239a1a6c001069928660008c4a93b7000453845e78002179a286c0010a19274e0008a8e932b00044ed4873800221ca00fc001003d25fe000912a8de70004379491f8002331246ec001184122de000897e906300044ca40c180020302016c0010059015e02b891e8f2f06a417f46ff9992200a02bc0570dfe2b0c00d854f0dae1c8c3cb8d3311d623723cbc01b116e3f1c4b6406181ea03c446e405780c2173c418864f14b231dc50c854f0dfe006c02b801b0a321e5c475843314ad1e5e4e987969433173c418864f18ee1bfc00d8b8716de154436b86cb0e5e1dc450c4a5980c220c42e784710c9e296450886ff0c22036c2a28abb00361b5c391833717be23ca48bc337122d296630880db0a8a296258ec47918dd284661d801c908b211472448319062284455e47978f2e2d045c44a59803624747e38a589527157c8004a5180020294654878502e528fe2af810493a70cdc2a78c870e9a1dc424989d318a9284651582e711e5247e5ba8a531067153c00d88ea80c7018c825483180362c742a788eb147d01860308ac88f7f157c052825c80c31bfc030801b086e39f2030cb8f10fe006c2a38b9100c244ba031cccf0ebd018621b8b9080af23ac528401b8c1628e43058b770b3a1ef448f400f942205d2000c7bf00c6003c00d810100c2000402b8a931061018e21c883280c3)) (q (ReplayFast.packedGroup 6 0x3ae47f5816908e60ffa0b4c0e90c7a3bc479b81191d723fac03b8cb702e501de31e8ef119f2084c0b2815d02d239cc3d5883f01420f943d08db300ee3cdc08c8eb90fb60414169483f87fe1eae31e8ef10426059473984ad1e6e049441f42138c7a3bc483e8db3042606fc2568f3716be04943d58e72842741f41098db2907f41f46d942138c7a3bc40c78eb9022e084a3d5c04b228d084e1098e728f4318f477882131ce6045c16c8eb88e2f3cdc5af812522a639ca2dcc1830b7118f631e8db30e2e3ae408a8773a23a39ca38bc63d1b661c5c73981230e5f1e4479b47178c7a196e3a38db28987035420b8f31006201a41b58d3d0cf63fe465b8f350f023b7c0a684c28c7b01a40d181211ce6445c61545c5826a3b7a1bfd1531d71072e1bd837f06ea3cc479d81cb1e6516fe3478f328b7705fc0be8f390c863cba2dccedf03ab32dc75c40d383aa034a1e5c5cf0c9e31da0f8c5d10795018e0f8851900c516a632b852b10b515c62bb8f788a0b178c2fe406180c224644cf80ef14a50f9e1538d128467157461081fb015e023c2e88b0920921eac2d985710c5208441f3825d0d2a08cc2828cc90aee346c3da4571811e03fc58485b30f5615748248c2103f602bc2e885050c5208441f3828114aa33245c585230a6f39c46c382151cf514162e8855d015e2c2482485b30b7e308438b82a117c512c63978914885f396410a8d7487e710d482242db859a10ba118c565038502d625d8ccc815f16e43b9855d015e2c2426c83431fb20f54001903d1fdd02be05782510c2602bc66385bd0b7216c42dd85c516ba0f547f740af8b721dcc047855d016a09741f080ae816b186c2dc85b1011e157426a8a49016a0b6c60a9115200a424c32d8607018208c441f857f04e215c4282848109da0abc85542db811e07a206bc237126902d604781e9017e135430d808f079a305488a83ad2126196c29b86830b5220fc2bf805f07e600f4132877d016a15ba047c08f01ad0746119813d0181070e11b8b0e811f0294239855d0ba2023c0e18029002e12c430981d08387023c2ae85d1096241e43a7408f85b60ecc0478029002e070c05f810114a10746080800e811f023c0e881b50a1907460e88ca913fe2dd22a4c61318c640ca0e8c473014a074406bcca916ea035c05284730aba15220e8c55d0ba20c342dd85b10b7216f40e887550b8a009c20b8172811f023c3e082db8c7a0b6a15ac5cd0c1e154449987a10c2a43240d182b491630b2432385630b090be617c80e922021b7437d82f685f311cc0528ca902e6068c17c43c98aa60f222cdc5cb0b350ad637282b491030084060814504660b1213ec1a704f921ce2e6860b133216847fd47e1818e225a2e2c5d109be18642e246a58fce109c2c144eb88fa400c5a444c3862a0f3c4978a07013512e61b5836686df101c3f0431b810a26f213cc4b913bd01b61008cf100da22c4510406d83ea2a02015c0171fb2071c308802b0636455c0018273016500ae2758279002e3f642dc85b1005200ac7f7806d200a21cc34185050b520dbc1b68465098618ba275c02b0d4909e600b8fd900561a943088613005200ac440831b04f2455c240857f206613ac1578a96910316e42d886110cb6220428283211fdd33fe2e886110ca60f2a5d3c553174d22ae4559100991318042f1852e96c3178c68c42dd83560b7213ec44b191101e625e85250bc6416403c827d1ff2387a032c0f308960194536c6dd0e520a6c2d190728c97173467f434f8b421fb2123c1ef048e0d3c325494f8c12230c63e48e98fc601ca099ca33145e04cc46d48e19c86375240bc05f010e0fac85448118a3217523d6c17502e2035c3d7472f9022253c0d38b608d2f187c144911b0de6097231dc5251611163650481ef14d91256474848c885f173430785470ace163467f87950f4e432431d846311c110b620184350f050f260f7892486bb0cdc28c83c880eb100c2ed847d08662d2440b842f0f4e1ea43d687290e6a1cbc64e842d092a00fc03a835d0d2d04ce219847d08062d2421787a70f5a1ca439781331a2134ae2ad8d429a53196461345818a8e160268ec1e71249309e2e88d1c97cf173461349d589e20d9a4bfc97f17cd238e087883d80263fa2220c83d13aa238c22081231b11238e4ea88e31ae9348e1f482889a1b34340ba4d21a236070a1a8c01306a10c9e19383c49a3b156c7d5420f8c42083c686cd0d02e5346e461856b117919b62e6866c9a3314942ff4d17996e454c56d4d158862295c29d4d13837e0c3a685c547174d32266858c889a1b06340e14d0ba0561f2a3f0c4790fc1342621a8ba699cf12ec4cc4c9b8aa614442b58774988711f45464bcf8b9617345294a8d8926326c6ef43cb88e60f2a4e2c9c5179e2a3261ac56b18192f3e07a8bce8973283407a8966826f12e42b38136950707d45414b8f993a40ac6734b7188fa17743048f19186a1dfa588c1f503e2275a462c1f103ea2312494c5dd08fe1e721c1c54f0705150e3048542902f2e3c5a446658b92199211ac235102d24765418a388ccb19948458c428bd33aac17645c787be0f844158c4a8a933b6c20b90f68a2b16c46c0445380563642224c5e908a6112215ad10116e20ad2213c515084e152430585c6884f109c51c40ed81da2c4242ec5c910b9245e49489370662) (ReplayFast.packedGroup 6 0xe40248ef1018a05540618f3900a23b7c7e28f31081e059475c8ab5091e1b220b2c5030442306c1ff405180923bc40618f39006a39cc0aa8f3702ca06740ea86910309012602483ad00a2058611f8f3880931a14024807a80973f6c79c40499e663cdc01a8e7300ee01241d38f311e76103c0c1882f0d0e012a061c3ad00a23cdc20d816080a336cc06180511e69054601a8e73031e06542e28ef080a33cdc6d9805107fe00d4739803300ee33dc67c83cd07b60f5c1ea83d91c4a3cc41bd8141029a05540a98ef11dbe0c340e040519e6e00d47398db300ee01441fb83d51e62050e1bd840f123101466d981430cce08f45f18385009a3ccc712815100a23b7a0a1c48f1e6e00d4739803300ee3cc41bd840f00e619dc378841b08ae3ccc19081430a423cea067c2430122033a0d7c4ad035e3bc2122c3d503d62ce47784239806a39cc76f81531b66030c79884251e6e08ae25683fe8443040c74a41eb83d636cc1d283fc83d700d473980c703d619dc35d8221029a05541f18e2484430ffc0d7c077091e12740d7817f1e7107ae06380351ce600cc03b906700e5061601a8e73029e033403b8f37030a22346d980491e61075605980351ce61aa41b486f304e22f82024c31f00920e6c1964185806a06147394165806a39cc0b28db3030b031c2128fc51e61059675c841f02c31a147994151891e054477884ad08363cda0a8c08107e2017c01a8e7300ee05fc0628155112e097c059819508523ae2028c0351ce600e404083f100be123c03b818502a6106c79b84ad1de203140a88be9112e1adc121825f20fe0da41558221078a08e4796404b8a4224f201ec03703bd00d607f80351e6200f471281651de2058476f817900a20534247807719ee33e40258db3006e031c0d786b9219e01cc1b5837b1a3e3cda025c03d1c4a012c4e48f33170a3cdc01e8e250096014467b8cf910be3f440c1c41b1e7100d601e8e2502ca3bc40b08edf02f2012c0a680510d1e00d40b5d0351b6500d6799848f00ee33dc67c80c7035e1ae48678c251e2600d41ba8f370137217c380403d81363b7c0c18ef102d636cc01e8f3100a233dc67c81d51e6e0e5c38083df0696134c26b8be283ab022c061814d091e01dc3478f3306ea20b433b86bb035e0eec0be8f3910623cba04dc1831de205ac6d98031018600f47988051029a123c03b81510d721adc86790bf105a026c1b583cd03fd060e028837f094612b479c841d1e6d05ae01e80fda06a3cc201ec03d0186060a01ec05101fa3cdc0b58eb9170a00f4195814d091e01dc6d984ad1de22cd435c86b7219e42fc416915d013634f479d83cd221505ae07e8f3700a20534247807701aa044c79c87471b6612b4778817f035e1ae486784c3105903f607e8eb902d6196c76f8051091e01dc1bd882d0cee1aec0a891531de105ae0ea80fd807a0534028848f00ee107c20e8f331e7205ac0ad8ef1166a1adc85f809b079a03f20b5c03d029a0144247807702d60f3404d867f0d762cd42518ef082d73b7c01e814d00ee03f404d867d211e1a9a07ec3cf200e3cd2028c07702d20dac2dc8f3100a203f40a683ff079a0f6c712803d028236cc5c2838f0e8e07aa0a0c82d01862c5a07ec05101fa0f6c43340fd830605a471280fd02d20dac03b83ff079a2fc4121875281fb0dac712807707fe0f345f88243019f336c122405182d2033c06a874702823cdc1d1816b00a203f20b5c5b91e62033c3a38db3006e3cd40b4836b00ee05340b58e25105a030c1e78b1682d7033c0a08f371e6a05a41c58f3307d60e8c79d87471b6616e4798807702ca3bc40638511013d05062dc8f31019e1d1c6d9803702d20dac31e81411c4a05ac0ef81e902ca3bc20b5c1411c4a033c3a38db30b723cc479a83150ce219dc38286bb02d606740c781951e723bc476f83bb125e05341e6886682d719c40a08e25019e08ac31e8f3b016e033c3a385b90182097c0a08e25197605ac6d980591e6a3cc467b8cf9029a05940b08ef10c523b7c063895102f230bc79c863f1e79050631e8f3b019e1d1c2dc81691b663cc479a831506d601dc0a080c3079e053482384c7155e3c4a31ec0cf02d20e34799841b1e720674243431784be0302067c1691d72033c1d1838d1e6e107c79940cf9d723cd4067863d1e6d01460288be2819f05a41c58f3307d62e146d98f3b010e16e4798836b08523ce418b814d00b63bc40a5868d08b9016e01b8f33016e016c03b80c702f6211c8ae809f0ce229ac097871b0c86097c79780c1059606640678ede862f05a41c58f33170a3cec1b581e90ce21c3c18b84e3182e29aa31eceb9083a3ce421887630a7507a66d98077105a2f8c0f48e248b7305a41cb8385178e07ae7998f37083e3ae20c1d11d1b6505a622d853f1e6d01de31e8ef102d236cc38b863d1de212b403b81bf03d6063c79c8eb903060e2c189c4291e65060e31e82d11de101de31e8ef1095a10041cb8f3107163ccc18983a31e7602dc1b5863d1de212b403b8e2502d236cc0618081143a34844e38183045a06d47978edf04c60d340ad8f3d1ce619a408b85b8830702dc79980771c4a05a46d980c3010218f47788d21138e06d4797834d03063cf4535826b199505a63c8863d1de205a42518f391e6e01ec169c38f0427106c79941698ee63cdc31e8ef10232))) (q (q (ReplayFast.packedGroup 6 0x32c55a8177029a38942148f331ff200a400b8149015230ec05340079e6e001479880491e6a00d4739800100c23b7c00380491e6a021c0028f3100020fb40bf8039007a0b4c6d94007810e0fb40bf8039007a36cc65b800680c303340a784630bda014642786388073000401c8db300a2016c0e78f3280b7000420d872e80a30e3c1d280c2807302c412f80051e62012479a800107da01dc01c836b00b63ccc04f841b08523cdc75c83a300a23cec05b834d14d5016e1b5838b071a3cdc79d841d016e3ae402880c0807301a40028f3119ee33e401c837d1a7a3cec1b384f109ea3cf452d826b04ca3cbc0f18f2c807300140348039016200d47398f31007e01dc03986770d76116c0d7814d00c101460248f35032a1f540a840399b663cc401a8e7300ee050c79b40058002014400280491e6a00041f6817f010e01dc81a8db300b2016c76f8195007201f423c87e080731a3c799903500b63b7c04580491e6a00e481a8db3018e01641b5800500020fb40bf808700ee1f8489f848f0df232b41e683f88117065403ec08b062d016e6d980c7006a39cc02c800500923cd400083ed02fe021c03b84630c721aac097807d0d6a097c14181ac807300e476f808b00b606540b580491e6a000401a8e7300ee016401980c700e619c418b838080b70004028ceb9085216fa01cc00100923cd401a8e7308c604d40b54005806a39cc0a6815516f23892000c0491e6a00041f58f33000a1a3c79840059e72016c0248f3500020fac79983ef1e7a001479b80351ce600e46d9803303be19cc373840f062a0ce41e783af1c4a04d404480ce80733ce402d80491e6a00041f58f33071e22fc7988007033a25f2003c0351ce63cdc20780491e6a01dc75c80cb1f6e05dc71240059e6e0dac45f8f3106f2001a000c0051e7a016c79b8001039636cc07e80051e7a016c79b800106d60db41bc8f33000f275479d4001800a3cf40288f2f02fa016c79b8f3900923cd404380351ce600e46d98033018e077c08986730cee098c85f86bb0002001c0cc8e251dbe094c0a784250b4a3cc201cc0051e7a0144797805b1e6e3ce40248f35006a39cc67b8cf902a6059401c826300020e240cc8f131dbe03340a782b1206a3cec79884c7062a17b419e86f50d25059602d805f1e663cdc01a8e730d1e0e3c798840f10d9054e79c805b1e6e068c01a8e7300ee0314712808900860d343e2885f03323cec59790351e26138479884c7081e24da01ccf39000a3cf40288f2f02fa016c79b80491e6a021c01a8e73227e1c6c85f86b5000e38940448039029e033e76f8199069900e60be80491e6a021c89f90bf0e361ad40038e2521521c2c03b8897091e10043e2839b1e76054c798400782fa00d4739807702aa177c0d6824305ea2a9a002c0511e5e05f402d8f3700923cd404380351ce609ac0028f31000e389401c80c5019e05ac089c05902f1033e0028f3100b63cdc1b580cf1b660dd408940cf800e389401a8e73018a001479880511e5e09ac0be805b1e6e012479a80870d1e3ccc02f8373227e3cec85f9093019e177a003c0051e623ce467b8cf902ca0dac2d283e1000d05960288f2f04d605f402d8f3700923cd404380351ce605946d980590066031c0bcd04f03bd05960028f311e7233dc67c85a507c20e6c003c3e91fa20fea002c0511e5e09ac0be805b1e6e012479a8087006a39cc03b840f007a36cc003800500be3ccc0bb8e2502ca0e3c4364177879e1c32003c0491e6a021c02d8f3700a23cbc0be826b007a36cc01a8e73000e059471280c5079e2dec89f416586d63eda003c0491e6a021c02d8f3700a23cbc0be826b007a36cc01a8e73081e0cac00380c51c4a010c3e2885f1e76054c383870f09f63ccc1c7865f1e2613845e4415380923cd418a80351ce6103c01f833d0672131c1e6804d1e25001e0248f35010e05f4135803d1b660c5401a8e73081e00fc03b90a9227e1a4438590b106720f341e78e25008630644f8814d048622340038ce302ee3cb201ec05906f6031c827803c80a3016c79b8f3900923cd401a8e73033e247c79681531e6200fc207831502ca36cc02c837b018e00f433990cf0dce0ce41e78e25011222dc79e831b02f205ec76f80511d71059601a8e7300b63cdc0a98f31081e3ce40248f3500ee059479e8423116e389404583cf0e1a060e0668ede82cb00d473981531e6200fc79c819f123e3cb40d180491e6a0994418808b01123b7c0b6866f1c4a1ecc1e7877c82a705ac02d8f3702a60dd42df4153818e00d473980331e72016c79b81df0ce642fc0a98e2502aa02641218bf282a702244184113917e3cca02dc05b1e71037606280c7129a389202dc88f072e0dac0248f3501ba3ccc1f5805f010e00d473980771e620e941d18db31e76031c04f915d016e29ac33885bb0e36097c0608199033a3b7c75c814f00b5037624e8c708093012427b81531c4a044c77880351ce6055406e8f31007e012403b81eb079a1e446d98d3d0281054e1ed81131de207ac02441138092044c71283db0455044e06e80490f22044c1b5867b1a79044e01a804901ba39cc0898edf02a61e446d98f31007e01dc0a083cd0471044e02482d51d720d7c79c831309ee012206ec049072e0912061c2131e6d014606e8112809301243608e2480933cdc01a8e730122) (ReplayFast.packedGroup 6 0x2c47ef850700ea098e14f86e10cd6161a03ac657047a0dac2e68601111201d411e856b0cae3f7c283826880eb15ac2a7855115a61a74570807515ed097e11e856b0cae3f7c283860104d215142a98a010a2a11bc4f341338cae1804058823d03d204cc12f835b0ad617347ef85070b660b5c0f38263048a09a42a38ae484d318243ba426584a20b02131c72d0e621c4c3728d5909dd097e3048af715c210d4429842d0aa62b4c34e89e882670dac0994245886a40a211ec6571fbe091481f823d0162195c7ef850716ee1e7c5868b0103ea18242a7866484a7195c6448fde848b2ddc12285510aa62b545bb86570c021a744f5424594ae08f432b8fdf16ee1e7c122852b15c62c34304840313163424562424596ee1e7c5868609047a02c432b8fdf0a0e09140fa8664848b2ddc580423d96ee28da11cc0f111b504ce5bb86570cba3f7a058c0b1026608e407a80f3116908e60588239130508ae56f841904562b82058c24516ee295c11e8adf11ee10fc058423d94ae094c099824501e608f447d425382662ddc57180f311fd04ce11c8132848b1e7c51e8c8f15d108f623e8433151904ce5bb879f12d628f451b8a570ad604ca11cc09b11b6026c07a88f6845714ac0f48abc845340b47e5422780561d3a110c61300ed086e253807682b7056c07f42138a561a320fccea91b42045c72e41eb866a298a0f4c43b1885078e1a0845283bf178c403416588b2195429582a11fbd015625e852505c2015426e81650aaa420a0eac60b120107362a388368397155c49241c188e230420d8c45914b906762d98a7e8283148c0ce403180620502063c921018d034e27980d281bf037c08741af897a18ea0d6c08104d106462578190833b11340e6418f83763fca0c4c54b07a106162248ce482ff154c125407985d600ac50940558a4a01e41a08055206d05de561817702f308dc564417791e62b2c00d817702f205fc4c080ef030a060c4f04185815e2afc6138abd04fa2b020c1c5cd182607bc6dc417f811e31644f08a97048e2b1a0bcc01b0caa2b040bc8b81157905e62a38ac682ef2b2c4798abb0aa22cf455e416b89761ffa0b4c58b218505962f18525063a137204ac68d0ae1024e1db854b0262055c375910102fa1b8436d86e30e321cec86486b11f5211ac61f81590b3e1024205822704520254049853d07ea41ea0b0c5d12081054652082bd02a10576619859912c1055603881f5043a1d5c361415381e62b7a0a8cadf0f7a24220a7c6ff15bd052605f85788287235c4ef80f3141904ee2b384ea826b1e7c1818eea825f1494282411988de30ea089c97513260b9c4d440fd81ea166a07cc0f907da0fd47c440f99f0e0fbc7c840e192922f042268b8281bb10d47b240cf92623c72066cebd042a2382065ca6b0f19012e462804a818f007c16040c3a22e038409d40b198862b8a053c4330b96150a04fc58318dd026e07880ef145d022e51e847f146101f67db87ac80ef174462240739cde39e410a8d8480c315ac4c5405f88de3b3202cc51900b1016e304896080ab15747098275025a015463040598a9e25841a485990fd901462a781f511d616743e8404b91a607bc472404989962472021cbff14362cdc1238a84807f194c14289d303f100f67588da902363ba201cc653193d00d630f8b4080673a847c98ed31f0a3e647888e3b1f2e04640c4849100c100161398a8a8003000401e8f30800300fc1b580391b6600140008ef100ee33dc67c838d1e76086c78980330ce620b40f48e25166201341888cba806700d473980431e6e103c03b80391b66012479a8315000a00fc019836b071a3cec10d8f1300023bc4373906106720f341e78e251f0605340ae81831119010e01f838b000900fe0008ef1008600fc0254043807a3cc401c8db300023bc41bd82d11e6d00fe01c8db300023bc403b8cf719f200fc41687891c4900fe0248f3507da06c401e8f31062a00d473980391b6600cc03b86710ce61c14373833b077a131423f8057124500f6347800480731e44002838f00023bc401c8eb9031e25f201ccf37000a0e3c0008ef1083a012a002c0011de20b640024007857e1e1a002ceb91e660004778842902c10006000817f00923cd401a8e7300ee0014798803f0072001c01e836b074a0e2c6d98f33018e01cc8678816807b0014798800102fe012479a80351ce601dc01e80431c4a11e40304043800e00140288f330086118469e405180a2001a021c039006a39cc0028f31007e00040bf80491e6a01dc06e8817219e016a01ec03d000e00e40248f35000a3cc418a80351ce600fc00083ed02fe01dc02c8e2500a23ccc06e88170086433c37c83bd0662016e039805b1b65014667b8cf900a1016618a83cf1216281c1de40519ff2005c3d883e507d202aa021c03900923cd400083ed02fe021c02f80dd227d00f601a8e73000a3cc401f800100923cd403b803d1dbe03340a7846300a203e201ec007000a3cc4000817f00923cd401a8e7300ee33dc67c8169091e0184712803d018e36cc021809a807b01dc01a8e7300923cd4000817f000a3cc40b4848f00c23894003803d1d72118402c4061879e1eea02cc48f0072012479a800107da05fc04380771b6601643f0814d1d2900f60038169094a12ac24780351ce60014798803f00923cd4000807719ee)) (q (ReplayFast.packedGroup 6 0x35da045c65701f61a3c5dd84b31a0e01dc81b89d8805b022c016803787ee01ea016c03700ea00b446d8657011611bc0ce8126806f447407f8657011611bc0ce8037029200b446d81bb194e061c69488888117022c88e808b20fa037401688db146610fc09a818d020606640c9410381ba040c045419386b225aa0c6c193037d04d6045907d01ba11cc0b98175031a040e61b881d0915022e03a80dd104600b446d8127005a236c519843f0206022c07f410381ba208c01b8201005a040c46d40dd8cae173c06e847318ee04d483e911d107a003a09ac037005a236c519843f01ba022c10084730186040e07d810281bb03fc06e41039112061a06ec02d11b628cc21f865701ba41f447180fb020629dc23c85e121d625cc65c835882073a6c76881151e1d03ee183807481bb00b446d8a33087e00dc06e90d3021e43347758027119202fc53b908301f5037607f88db146610fc220813514ee2df406e4037820611cc07f8037005a236c32b81df104608fc7fb8441186e17f20efc0ff11b6195c0ef881d0bc2330c09a8c370881077e07f88db146610fc53b809b1d35040e01688db006e28cc21f85cf152628fc53b84851ab900de2af865708de1a7402f819d006d00b632b802d08de0674081869d147e00de2fe8c3707ee00dc0158ff8820700b41fb802d048a077c08181490cae11bc0ce80ff04fb222413ac09b1ac9091603a81cf03be040c016865708de06742e783671ff2178c3c0802b064617f41458507024e23cc02582990dc61c8c13a87e7048a24da13ac2990dc21c2447988c70f32147449d41df805a173c1fb81df1ff200ac76d82f083bf195c016846f033a052408183f7037601ec2e785c703be178c2fe8507006e312c444818711e623f413a88ad118e11443d288ee83bf2e5c2978367103a1ce45c541038cae00b42378103033b0b6441184b2820700b432b83f700f604bc1b381028293195c10088c9025e0fdc08783670cbe040e69480378c5e15a420f8606805b195c0168401006e067410040378cae10040ef802d020600dc14188890292042404d827d11f50a0e2ad81e38a5632320a4c09b1cd900b6016840081bb026c6c1402d81ba01d401685f50a5614a468281e313b6274c24381491031078e01680dd006e01ac081848500ea14ac5ca810f0a520c1c2208469071a075e72381cb8fce230c3b788bc805b00dc06e806b00ea195c2fe81e30b66178c53f8c911a0a2e541958345021e00b40eb83070602179c22088ef093223f206ec55f020600dc03a8657050641f4471807b04ba0774183903513b20af416880dd072a026c24281cb1c8e07d44bf40dd8bfa178c24288e318b60b4c2348b9101360372169cf41117a391a168cc370bfa178c05642bd986e2072141c401006e040c2af8283090a2074294865700ea3fdc180828116dd0a0e32b8283025e3234295853f057a2e5c07d84690e3e28441ad80710972375215ec2bd00e90a0e141809b0bc617840e581f5172e25fc039428380ea195c2fe8283057b0c0477542838136072c0fa897f1d3601cc29f8529172d072e7378e6d08d2042621c843f15bd040e01b807502060c1c654410385a211cc06185cf0cae31dc01b8109057a040c46388ef03960a0a081c07505a2195c01b84730b9e31dc061810901e62b7c21f830702050af60f781f516a2012a13acdad1e4e0f7c1b88f22821308042e7810918ea39b46b28e3f0a7e107473782751fee0a5a13ac1d30a521da201bc07501fe0b4476d85cf0cae09d40748c7702122d1401b8b33057a10fc16942bd857a3fea169c92511dd09d632b85cf10ae02944d88307105500de07f8473223a0b4c1b582d10b9e195c63b80e904ea00dc51f8108806f173c32b82b101fe11cc13a8105147e1e3c01b410983de07d450a898d02122822169c0ff05a2173c32b82b108e63b6c29f8a6f099a18bc51f88891b5a3c8c01b83711ff23c9a168c08b0b5214fa158c0ff109623245ca80af10ad0a0e1238956806f3c8c03a91171d6a053417a8dad006e211c1838eec84fb10fc47e874911fd040e07487d320fa040a13ac62f04bf1c547f4408b8cae07c42d4808a84a712dc0778c32833b14ac0ce85fc824f0c1c2204099821e004c054405d818a128404c81270cf2017441c423d9aee39b472b8e4b0fc62132093c1271af108ae4b58a3d0ad63952093ce77024e396210ec2e30181026e5d4809b130603cc4b541e983de0a7c37086c5043904ce3048c9a823b3b6c6488e6b082e315426d40dd9d3a392408e8e628163114c6008c90811701ec317407580ea08f432b8fdf0f3e28f40588a350a5628ac0458ddf0f521cd41f98a2e811701d43cf808a816301d43cf8a3d047a022c3b7407580ea195c7ef8399026601d4195823d077e02c411e807516ee0d8c06e879f02ee295c07f904281bb094c262865716ee01d41b18133047a3f7c3cf817706b6037411541338cae3f7c3cf825f098a14ac0bb81e9047a195c3cf8fdf0a5613140bb835b16ee04ca12fc79f160e08f40588a8e80eb08f43cf807504be09a658384b70fda1d743918ae91006241212fc6570f3e01d411e8b771fbe1314295817706b604cc0f4c43515d104ce1b38f6480eb173411e86571fbe1e7c03a84c50a5605dc09981e904bd01d632b8fdf0c0216cc2db85b50b9e185c32b823d0ad6) (ReplayFast.packedGroup 6 0x21c0428e2709e238dc2638cd91c45009e01382408167002c00380b3103e0a1c05f85e8816701cc005820d065202cc17780cd00e60ca400380830102385470b807f1c1902ce0058c6280ff18cc4528479113101ce00580070106020404284870332067c15d8e09041a2064242400b800e002c03f807308e604f4627817280ff002c1e5823b046a001c0058073011e11cc151807f0f161efc1028445080101fe00380b300e701fc0438081010a389c0e882ba80170f1c0038081010e021471382bb057e04f44a380070102021c15d80851c4e0afc716813d0102021c0428e270016122471c8e350c6601ca03ac25d10963432003c007014a020c0438085078e3b8465f8cc104aa03740d78849016a21e403a8c3c81bb001c0528083010e02144b480dd1116202445340dd814a17240418087010a25a41e38cc10f2a32d439d888318622242039c8a510fa020c0438081113231346208698800f001c32780a50106021c042884101ba01cc44c88af0aa22022039c0870102313403987210e761fca06ec08710fa21e46518874800f058c2e7800701b7092431440b981b6001c05c40cd98c617a2003c08701020214111800718ba0334634400784461d540528c73000e277206dc0870102021405c822321e626b2063c7f901171bb418c817e80fb022c42a802508b2031c0dd847100fa021c04280b9044615fc31680cd9d561522063c855004a10c441a80c711b61f7c0788c571025031e0128431018e1edc78387ce818f020c04080f318ae34443f587310d66311a05cc24901b502c60418081188e08e40ac409da0ca30c2045c84101161f5c420808b112a208444380f30896315a045c83b011620d204cc45b0049022e4008087010630c43a286ef0e821c4439f872b004a10c462b86570b9e020407b80f50ff21f0c3db8c77189a1f1a03ac71d19f901ce0438081010a31346338c6c80cf00640dd877a80bb15dc48d88f2809f18547fd86e5051a0a7c0f789f2809b302c530808f214100fe63d8c7f0c5100ee01282a6805b144428c8954804b009401683fe80670bcc02581a706c1009600f802d07f9007e01282bd007e126c0128c370cae00fc313803b03c60094471907d08e203fc366802d003e02fc0dc868b206a3fa400b838f0afa0f140eb8275009a1f9c45e8d1b0a1600ca026c845042e39dc20d8ebc803f195c2fe85b7007e189c01d81e3004a238c83e847101fe1b3401684a9071e3fa400a8011002608445518275003e10ac089804a803f007c161403b80d6009601f803b14ba009424d8d051dd609fc10e40258cae00ec2f086cd007e11c430d85cf009a074c012829721d6038c674404d80ea00ec52e86570bc2330c01f847101fe0c045d78eeb0906143413e403b807e126c027804d007e11c430d86270d9a123c03a830101fe00b417a8b971fa600ec88581d3173a061c01480171a36043c0548bfb00e61104033863304d605f41fa87d9035900ee32b8fd3172e03fc016803b030e03ec64683ab1a36022c04e810e80773f4c03a8b9701fe0dac2fa8399013600b42e782f517f601cc0c5808b196e037c866809901720c9c8b58067047a0aec121803b085e01741f880f881173594066842908363912027c4a9007d013601f84a90cae01d4016803f0936013c02681e708e203fc30d86270d9a173c1168fd30116114c5ca80b103a6043c20685070bea11040eb81db11b6257c145809b053a1b84384866b1ba22acc2c3408b8d9a2e4c0f380ff0a5617f42db85b30582230426c832b011632dc08780dd01f6031c4d18103013603fc1158991167a260a081c8bd135625dc21c8cd681f703fc7a088bd1b0a3d1c73c40dd81fe236c477869b0db61cec06e8f41125624e44ad832f128903760878cb7116a031e5c3841b1381022e07f844105a6236c4778bb112bd013e1808074807f195c07d84b31a0e047401f820104b2041201fc0c7023a022c32b80fb096601d4366804f0bea03741808baf007e049c081850d033205c407f4103a2d6123206ec075023a195c07d84b31a0e00b42e78f3f04b61582027c0c7023a04d404580fb0d9a324440e8657096611dc0ce802d06a639ac0278102818f0474045865701f612cc0ce86cd005a41f488e806b1fd230dc50f80150022004c2fe881d042216dc13e8275018e125406e81138292044c0fa897112f628e41ae896e818f209c0cc896d018d05262bb83590c6e270421c8217083e2f44769411d823a40d403589d8823b195c07d84b31a0e14ac09a80750d9a173c648811d09ae3cfa08ec02d0cae03ec2598d0700ee14ac09a86cd19220acc19585fd0b6606c40ce8c8d0a8a15dc0c38149023a03fa0a4c441143e05220c3cb970f69052646d8d1b0b362f4209ac08b002e3fa409a852b067e0eaa09ac65701f601d400b8fe90d9a022c25984771a0e06742e784531e7e217c09a8399103a3b6c0814135802e195c07d80751fd2022c36684530b9e12cc6838f3f10be00941d585f5007e3b6c093c657096611dc0ce81038882287c081403f8cae03ec25984830a1a00fa081c0dd0396359206ec8db03ea23f2045c65701f612cc6838075033a1b341b5848f005a173c17a8bbb0dd2442c1c78029002e207408084410116114c5ce83011e7e3f4c42f87b5143e346c0338bfb0a6e03140be81b30d72433c4748d79042e)))) (q (q (q (ReplayFast.packedGroup 6 0x100c68540978bc22b9a03ec07d0bc22c1203ec5e10bca014458540678bc214ea009c2df2246194c03381bb002643ac07188dc8027019c0dd811d046e298416f890316ce16dc3a88145002602a42c1809f00fa08dc88180970872214a033c2df0246019c8754123823a063c16f8b670ca60f9a06ec0250bc209dc32985fb01b90476012811d093e0ffa08ec0251dd60c0c0f0868c8227154424b4067860e019a087c65301c63322082c2e105be1fa48918ce88207143424189da81f705dc51540f983ea07aa07bc5250bc6239a073c50b1505037e7fd85a317b903762f08fe081b7159c5df40af88de02bc03b40938cbe01bc26f4007800e024a006c007001901ce2a88072819b1574057886e818f14ac1a1851b0b66180a05cc6090859016602c8aed017602e2062c07b1baa17ec6ec40b995ea178449688e70a4a23e400f836b06ce02e451840bb946223e405d805915d902ee57a8025003e0dac02a836701730dac56e8aef01e6148c038835b017217ec74084cd1b8102e66ec84cd1d31016656e80b90176016457a40bb95ea02e400f85170a9e28e41a48ca0817302e405d8add1622153c00f8517066a133c3af86c7018a22ec46d40c5803e00942188b1103d623e205dc289017328c400f8add03ea02e400f83350a9e145c0fa84cf0eba1c8c0128431181e2bd42f0830b0c22298c20a8941117203a42388ecd04b6287a05cc911089a07aa05bc025125902d61738a9a803f2bd400f80b3846e2bca058c5110b0d02b611b8a7c803f28c455f864f0bc2007c17a8059016202b45de40b180b202c417a864f0bc2019405984b517b502ce32785e105ea02b2058c2f50c9e178402c8943015b14ac17d401f957e23e405686cd08b2007c0d88b57169e2d540798a8e815b2bac56e880305ce1ca43a68aad153610fc2f087c921d502560798a6c810b16642ce81f50df901762a981a92159011653380fe805f01ac83e802d005e40d47f48017008a0174313855f02ea08dc2c1809f1d12399c73f8ca503ea0f145d983cf1d05017683e8fe9008a00bc016825d0f22021404a805d1e02048c7b840959d12399c10b81dd000102160168081846e240a02ec237194a03cc57d402f80d640d47f1402d9a6e34e42d9802f01022e5c000805d11c601ac7f48b09008a085c0168ee91d620454733405d8cae020469c802f004a1a344b2808508b2148c02e4085800e1a3469c802f0102195c4b28b97000200945f18219045a095c6cf8d6d1b1a15dc130817b018a3724152838b072e37043348dbe810300bc0428d390d1a15dc5cb80010102139c10c8dc88103195c69c80251a6e16c4042809504b21a342e7830d094e0a9458686571a6e00940178085012a09642d885cf061a129c7fb89650b6634e43468577060a020405b80ad1146059c0af8b6d01cd02b601284a70cae173c229816719d622f442b8b91078a30043ee8e2911e9025669c808b972e2f8a043c0f31711020683e8d39172e095c5f1402f9a7202145cb8081004a1a34140802f0afa0e2c065402f805e021c0dd80ff01363a22043c657054902163c88024805f195c4b28ec904860bd4780817b010a41f47f48e2b005e011474481150ce9021669c865712ca1a340408bed120a15ac04a40819b8e195c69c8b971a6e16dc4b28ec90102045c5f68e89060a2f8c1168265167e1e4c55040818d1a25744ad85670129019e32985e5061e17842e9806703760204042842711fa2bb451a85ef15c102164818b0b160a28ec129898e8103194c033830f0376068c2f085b70c2208dc4818af31476263c04080ef050a055c13682c1154902060dd821b14ea03fc04d8e8480cf019c2f0823715e611e457e40678bca17843298b9700ce2bf41878081147627bc0f78a3b15ce02140798902810b02ec14f40678ca60c3c0d185d300ce202c58e8adc80cf194c18781a30bca2e5c04080850a2628cc4f381ef1466174c56f843d0bd6210c4c3806702a102162f085e516162be458e8aee810708dc5854081846e194c2f085e50b66169c3088b0b010a15740438533010206d4655845d120643342b9806b074102062f080850502020404182510f0a3fcc7ab8f4d1dc60abc5524087800217942d984d91fe63f347ba84e91ecd02162f085e5110a14b47f98f74810717842f285b302c22c242998d2b08e902062db8b6d058501fe307896080fb448c44040738c961dc42c24027814a287a005cd011929001e11b8083010e001c356873b004e20ea003c00700161f92013c40708d9002e0588834800f215403e80b9000e0064005800700fe20a40038073010a1fc404185dd056e009a039c00b000e01fc23e807280ff020404287fd10ca031c4124073810602040428869114a2a743fa808b18f1009e36f88048017009c003800b00e6082c40f40738c9e17840d040278d923bac13f819705d1002e003864f0bc2020c043808500160684770400b800e002c32786110b9e058c06d400b8c9e17840438081010a06847134007810e02040428007001601cc0598e27057601fc775827f004e236203fc00701660aec0408087010a389c03f8a591c5901fe04380b30102001c0568e3900e601fc71a40ad800e020404380b300160aec5688e0300e638d4214841d1c6238cc6148e2f015a02d44bf855d1c2502b60408087010a02b471340b58102) (ReplayFast.packedGroup 6 0xfe5188add007e07bc47c80f3053e1b8c3918a4c808b17ec232403f808a2bac01f88f905ba2b72022c9e5008a016457683f7103602cc17a802308e2030c22c88f90542093428383a710d6108202cc00501661954011803f0c560bd4576805910ae22b41da82eb00f6120202ccaed003600fc567813715e10116002803f0c560bd40598023008a11c432a89e50382023c2ae81651ac601e2022c9e50046023c47c803f0c1217345758acf035611f4089403f8166016457a80b30c9e178456e88f900ca2baa011c02311f100de19a801a8047008c01f83d315b9008e011803f0bb225cc53481a5089e0f0a011c023006e007c01f8609039a2d6201fcaf31462008c0378037003600fc0b28aec807f00dc02d801e806f00dc05680450eb600dc1b58023007e2d6c0708bc1034a02ba044c54701bd00fe22a803e808b00dc4b989bb08aa011474889a6806f023404489b7006e0dac221836706b63d942878071018902260468037011201bc32a812f136a145c0aa408d81fe0224077803700de19541b5802300e202342268aab034a147c17f852316521bec62886dd17360a7c03481ef1409023603d8d82806f02240378655004610c4022808d006e0694555891320e60b9c3988b150dca0a7c0f7814113ee01a45a3403780de10c467089a7006e01644d086090f0500de038808900de011407f80371af6148c2fd8d86815f025434f9088811b01c401180ff01120114046822f1ae902361b5807a8113008c5238973034a01c453480890d4634ca044ca690eb61134094406f930a008c5188aad15d617343cb86fb03aa2bc2036c43101bd01a60028118808b03bc07989a68047008c059403f930a3e9c56e4023804a008c00d84310176182401f8add07062bb201fcadd000a00fc05d8023003602e42018025086201143048657159e02bc237855b1ac602d445c8ba7119d0116304897311b629a41c18bfd017229e42a98a5f015e275a01fc099004700941b58459003e026c56e803f004626ca01fc0250862100c6328412804725040348aea802332bc5ea4005804600142e885cf0a6a00140088045185a3122008c045000a16ac2d38011007e41645228c48802301b400880050b4e0d34200911b22d6040c7e9406d808a001400d85d10b9e01b42988111189201bc7ec8d49002e0d946a8836d0f22357a036c03f008a00142e885cf09fa073c43f8c48808b01b40028b990d1e0112036c0050036173c5cc80231aa20dd422f8d5e808b001400d85cf017a117c6a2837d1abd00fe0028b98804700142e885cf10fd00160028011802202340118089183a33ba018c237082100160228005037a0c1c0584005808a001403683a7029a173c1548be50062317c5cf8beb042a07cc00040318b9e0aa4283836b0ba20e8c692803f1206236c018876d086e07bc2c9403f8c4a1874311811f024a32648a9803e80db173c183806c808b189406a804520fa1eb2022c5cf054e173c040804501e1035607f86250c3a173c31180d5054e00fa06ac5d10b9e1a92022cc3919a2189430e862301ce04840ca803f01aa0112036c1bb1a2a301a002c00501f6046a002c005223601b418381b5016101b6002911b0b9e240c30e806d01f600bc187819b01cd03ee2e782a681e3334407d8c38800b01b406085ab0b4e0a0400280f082371484696406d8ba216ac2d385cf22d60a1403680051109039e0738c9881f7189430e86230242046c01f83b1193102c631285d10c3a173c31180ff016103c62d385af0c3a173c138826d04e60b043238411126a3502036c5d10b9e01b2073cc3902363342071c565186903765598c0481631a9401f400f9096003a034c0f1171d015e23880dc80ab11f4340401b80aa006c07d8961145501560bc80570bc201540348e13025a09ec2928181063901a65628a2b00d22b1c07380fa80d3038c0bc801b179e01a455489e10aa61ee436582c90ee220642b180b080d323cc071817900ae24b432785e10c2214445158aa9157a01945608cdd00d22602071c1790c2201542e7811d189623cc5158abd05ce038c54b411d813205e206ec6131d9901565158055155205e42e685450036205441980fa80ab2b1c02a862701ba015c0b08a2b048e2782072c5191965037602a80fb0a3232cc51540558c4e187c30c81790b9e04740918c111596015454b82df1032305c07280dc80ab187c30c86271822015400c8a9680ab156c0bc85e10c3e29ec02a801f199233d42038b1b163e11dc5e24123823a015c565411d8c5603ec2a2801b145637443848354819f033c790410f83de2f9a076c21f0aca339a071c10500ce043a034c0f3150e10c417a864f0b9e019c0a681a501fe025434f812900d2038c2ae80ed094e358c0c840ed9cc617ec4a540e38862069407980950d3e04a4038805681532434103409f86a20d2c20b80a5001d025e11b8a3a80cf08dc04b80670bc2179411b8b05046e2c2c2848237220618ac076856510ba1dc42c0409780ce178488185e516161cf431580ed15e6025c6408ad8812f15940b586f7126501f611b8ae680cf08dc033401380261dea033c5e11476178457e807d0bc21794585806714c2025c5f7851108f2111a04bc56509762bcc1b78ad880fb178488185e10bca2c2c39e807d21421b2c1188771016101f604b807d00ce17840478b0f131e)) (q (ReplayFast.packedGroup 6 0x1cec09780e1018a02dc39e812f0c4e028c00f811f155604a416680dc81c3007c306873d0c2a1c0c35f866b0c42019c09b80e1155504de00f860d016e1cf43ca873b025e031205bc01f0c1a1cf430a87030d7e19ac31380a308e605dc0938175221204dc03380b681bb1dfc2ca80dc825f04bc238801f08e605c423c816682e315440b840bb802a02ea0b8c62108ee019c32482c90e7a11c400f860d08f23f040c0412f88e207ac00f40dd9f7a070a066c17902ee091c0934035809a0a2402680a30032007409781bb019a00d456d40cd809a006401d81c301ba04ac00f8171019a1fbc08d41718c16060a09ec0590b1104be0db813d1a9502ae4938471037602ac0b8401d8c3e013400e40dd809a0462051c613025e028c06e412f809a006206ec289009b070c04b804d015f02bc0d740bb8866414a057c60b12c10136057804d003e023c0e180bb01ba025c0e580d7876e173430586d70f2a1c9437b853d1f6a167c10f8fa9025626e416240bb803e04bc05784e301ae008c04b85cd0386023c026817b025a0edc0df80bb210104be05780830046023c0e1855d039a34c4195812f02ce04dc0c2813a825f101c1db81890e421cec233847f025e198409441cd8046023c1fc40af811e157405783fe839704dc0e6817c83730edc0bd4145828a04d412381c282df06cc14d41218396245a08bcd7b00363a02082c11b01ea03ea062c32f038501de033810505be0a04062403b8076026a022c1930fce00940e381b9008900ee0748a1f0f82008c8b5803b0d8201dc001403b81d2287c05183e5007603541fe403b88e206ec01d80e9143e008c05183e513a202ac83e85a502de04845c68cb701021de408b81af068e144404141219906028a01ac1bb08e2196415384f920be00d208bc117024204546d084c71b3504866c584c71b1d045e0748121022e07e42638ea28077127401d403f82ae07bc0a8403b8076295a01ac03f04b600d20f6c1af03ea025a0f5c47f08f204ba00dc3710035078e1ba801a83c30dec00d407180e2006a0efc37d003507761b6801a83b70d6c00d41d7804645aa0e8c54f16fd073e07f894e839b172c49441cb898a0cca056c5bd015906a61959052822706a408941bf8976176c304816b076e10143b388a10e8615b20dec54d1962325a0dcc517003506ce14681228143157c05041b195be2aac7c080e6807b08dc01e4011846e00420d7c2371609013e11b804e828708dc0a14043846e010a0d6c23704f1068e11b85f0833f08dc5da419d846e2cea0cdc2371799065e11b8cae832b08dc4e54193846e160a0c8c23712c5063e11b8634831b08dc0f6418b846e1fea0c3c2371631060611b8b6482fb08dc5d1417b846e2b620bcc237140505de11b8a6482eb08dc5a64167846e2eb20b2c23710f5058e11b89a482c308dc4b3415f846e293a0acc2371485055e11b8a7282ab08dc55b4151846e28320a6c2371435052611b89f8828b08dc5124141846e2bf209bc237177104d611b8b42825f08dc601412d846e2c4a094c23717b1049e11b8b26824b08dc4f94123846e2a9208fc2371659047611b8860823708dc54a4119846e27ba088c2371339040e11b899681f708dc4e640f9846e277a078c23712f103be11b898e81cf08dc4d740e3846e298200ec237003a31645824013854e004a070c8b105ed013611b804c81bb08dc58785671625036e11b8a230ace289206cc237167a2c4a066c23717562a52062c65316dd030607180dc817711ec56f40a58f8213e43bb807784e2030202cc52300350056198801a801f1864007861300b21a5403b80151e090166052907d00b101de30d86190c261a543aa8170801f01ac0e3830100060f1c30d8613014a3aac00740238046023c1fe802308e2058403b855d01aa02ec1ee82371126033205dc4710376095c507403d965a33ec5394023804641f466287af143d008e011803d00b30f1c679403d818a11c402c825b143e096406a80231a2e036450f8cc50376105c11b8903007a02ec60f40d9818a0a9c06ac4590049031601183fc817708dc58281f5174902e621a801a816f1884458880c816b157c2378058801302dc24e832908b20022059c5cd0ee902263058088800b001415840b1800a0a5a057c005178502b600284fe8147001462540a1800a0a42004c0050011027e0028c76811b00144284079800a215a037c00501b10196002870080b300146ad403f800a18a2013c1f50b19008e0028471037619642af8069004e215c0528b7501461d541028694803f00fc00f8023013202ca011c8f915ba016400f801b066228c4059802301e600942188f950e621b94880806513ca11c407c8aed04422a6a032c0f303de335a02cc059159e00140598023003e195c03288ad18b22bb2032c0650376195c03c8b41060201ba03cc471147e157c052809f005643da037c00508e245ac65e82270142217c79f40658376195c0f8808f16820c0411340598166009422d801f86d6007c0598059007e009422c80b3004a10c403284eb15d5019635e80b3004a10c423e874b08fa01942b58aee80cb158c2ee80b31c3e0d5c44f80da80b302cc02c8459004a00fe01f8aac80b328c40598059004a10c41b5801f15d623e456e847d04510166576803f148e00fc1b5801f16a611f42ee803f06d6007c0fa876116b1) (ReplayFast.packedGroup 6 0x2b7c07980390d1210c401e803f81122fd201ec0070bc617fc30f8689097a384c1c3850101a6372a01ccadf01e604240448bf8806b0004407857b083a2fda018c47f08f2254a00ecd8d083e3702009cdbd1eaa078c0f08f5306c63d42008c1e70a8e2f9a006cdc31ebe006c7b2400b817e122a003c09703021734003901b1642007a003c013000e0034062816e800f060403b85cd0016070c003865305be00e4681400782e201dc00e80070b9a06040a68c8b0021007603e81c30c1600340c0810f01ea03ba003c01d000e0634005803b0b9a060436586bf0c2a1e9c38c86e502ce05ba00ec0830302007409480d901010076304800b0076060409b8be6800f02840034013801a06040c98cfa802300340a881ad19390036005800d000e33fc0d781c301ca002c006800719fe0074308865300f204940e181af033a237a006c011002600340268031023d0046009800d030224940f6808f002200c6079808080230044039817c8027002c0068023009a060467d803d032a019a006c035001a0514005803b024606041e48151014e0532006c1950e7a0604027400b802606040e1860b0016055c01880f08017020c0e1800b001a004c305811102be06442e581810c2a1b940c186af029205c40c3400d8302004c005803f012e172c0e1860b0c2a1b9402e80410ace0032020c6af026900362e5860b0c2a1b9407a829f0d7e1c643598091059a0b3c08e8a1701fa03ac14788730b42010429e83150cc6003435586cf0392165c62381390f3902462e587a30b2e285a02ec1c301f6040c16d801e807f070c305801302e200fc2b380db020a046a01fc00b0b96070c0ea877103021612005c00b0386182c00981291556039c0be8197012205c40a8873d19a6017402c83f715bd002e0e1800b0c1604a40cb809102e2054400980e70e7a00fc12740919556060408f818f02d22d8a018cbfd0101002e0e1812d0ace0604305800a803b0074051401380620aac051801d0026060403e812d0386182c3e64043990a007a018c0970366048c0218031012202746118118813b17340a481e5038502460aa80430062048c04b809105f205ea048c0b70569010e04b85cd0302048c30786bf0632070c0218119044a07bc7cd4043800e023c021408380fa020c04080f30112070a041c0070a760fdc05e4007800e070a03fd0fb003d001e003873d0026038c30787950e76007c23c890702f5010e04b81c301ca06ba003c0070086070c03f81af0bae004c041801f076e183c4998bb70e76158c0db4083802603940bb407f8ca2004c0718611038201fc0bb816319f501fe30886510382007c00981c301c601fc041873d012e12f42ae860f0d7e3474388818909bd01fe00f83b70026183c071856510ee1c6436a86bf01e2163c14a40438026001c0718a33124a079c021850700fe06bc2ae9049033d01fe519807f0025010e51980e3002624943078007038625840f386d50cd6183c0d7855d027a02cc1ee81bc800f004c15580070086004c0718091013a050c67d409d8122007c32881c3002608942e6860f01c61b5432582b90cda185418c87190df60b2437280391f6a15040b2817507720b2c0bf82ff03ee1df2048c15f003e070c0bb83b700260aac0d180f90ca2183c39e86d30f720b2401c40078386004c0038a33048e053201cc5630aca037432340078026070c071801f000e089401c8177012203c409882088123070c00982250556038c23881bb03ae02743b586d904960244538409d803e070c01c8177076e004c112865305560c247da80830ac6179444e81a1078e0c047a540398026089401d801f0556440445586e105921c641848083113a158c7da80cc800f00ec00f801301c603e40bc818b01c244041db86e10db6001c38c873b02c214f423881bb0b3e11b409580aa802700e4009812280ef182c0e1401380260a2201cc0e30386182c01c812702b2173403b8cfd0d7e1c8c335896119da06bc09e85110aba020c08f8d310336156203bc1590b9a182c00f83b712661afc37b866b10ee020c32881590c2225840d7813d0aba0f740e081e702061fdc08f40678336037a01cc1c301c6025c2e68067050201dc01c8083199e16dc0768b728073025c02682df175e182c07185e513b600e41aa85630aea1c640cc801f058a087c7da816280ef019c0e180970b9a182c07186d70e4601f403b8c9d0281019e00f81c301ae06e402680970b9a038c30586bf0e3211d430880af035e30440bd80670ac6190429e8fb50b3e087c8288a0a80cf182c0268141012e173408984770d7e1c64033864d05920b940d8809d025602ec0df8fb502d6087c04182c70a4e02b20dfc60b012e173436b871d017606fc0c4c32b031106fe2ae8d31037b159404141138c161b5c3928b2502822aac08980e6815f131405740d78386038c0bd83b7012e173430586d70e4a06dc2b180d6836f19440338645080e27ea0c2c47f17bd045e08b8e7e82e301f40b881818a8e070a0b8c18d009a172c3ca86f70d961e9c04b80ef01ea059e7fd816703850416082818282c705f407a8162820b041409441678b420a2c2cb81bd025904de0f78118825f1c0c5d040e1803e158c144803b0462020c6b0847703860edc146829b10c61b6a06ec5e50105031608180f5023d02de23980e3016e007c306873d0f2a))) (q (q (ReplayFast.packedGroup 6 0x17e4003402b800626e2013c0031021009600182a0802300444c14023882e29bc00385f309a201ba008c011145e000c5558adf0b9a1e5c37d81d515c900560018007145e27f4295852915c2014457140118022001c0048ae8802328bc00380030b9a2aac004805b15c203dc5718765190e004409989e28023001c32a806915ca010c566400f80e21a8417f4003800e003c0118adf004a00542fd80030022009c32b81f1159a10c400f90fb15c90046013800f009a00ac566809b003e18340c189e300620044572402b8046042a013c027009a00ac0fa8519005a013404d815c805b001c2a7800f0046195c04f8b2b009100ae0078ae0804f0ffc011c007002a009c01180ff01aa00bc020834b007600942fd80591d261e440158120804f001c06a802f00820d2c01d800f002a00942fd8201004e016401681211e49010600380d500760024007804d008224fc02c8045119a07bc1318567127501160038025002a17ec001855d00c9010600380d50076009400a85fb0082008c03d80ff0055010600380d50076003c026805900e207a44f1402f800e009400a85fb0006195c6138007004a00542fd8003016a035401d800f04020164013802d11ed009e013804c80331cb43848040801f43e4017809b001e00bc02680f311ea001c00c8045003e013401780f301d2009421885510352001c2ae8025002a17ec0fd804d09c213640f381fd0b8212fc49288ef124228644ca8303027d0116007804d005e03cc13388f511fa0cdc003804d03ea1464012843100cd0066007804d005e03cc01d8019013500ce4b088fc8033013401983c9003100ce46888cb0066006600c88ee8067001c00a80250bee01342e6843100e61e6c2b188d508ee3acc368400f800e0054026802f01e600942fd80030cae00cc007804503e2026a022c0070076013432b804b124a23bc04f8044801f003c017404592c21f9a007c00f013500ce02680f30aa6151c019800f028d00ce0038025002a17ec0018657116607c45eb402f805e154c2a389ed0a9e15442a38007009a00942188ad7003e1f2c39886e5053e079c5818031800e005401285fb0cae2c8c119402f800e0094036804c805b001c06a8025002a17ec73880ff222e13340dd8cde802b00b404d8055000e00b407f80151d020094022806301aa00c408384291d0e052c72d826f07520e7c035802f00ee00cc7334055800e00b407f865712ca390200ac007004a005401680ff008a018c1c983911af63a2410c8b9700010116003804508060054018804d004a10c402a84130e4e3e943998b970002343c47f890511f62d2423e84ed113d0156003802d01fe005401280d506ee3a040ed88fe808b23dc003802d01fe00c4012806301aa2b7c0228e8708fa2ba2022c007004a00b407f806301aa2b7c018814b1cb6069c0168982802b001c2648031005a01342e680250862195c02a81f5002a00ec4e2804501ea26fc4e18b70808b001c012843115be04ec5e54015800e013402a81f5099231ac0168079002a03fc49b807b00b90056003804d03ea1324635802d11122bdc022834b15a603fc00a8e7e80f3001c26480790e9a1b743948007009a0094218829b1d1e2b8203cc007099200c402680250862124c03c8ae10112303203cc47b003d0156026805502ba001c02a8d39099231ac018802d01fe399c44d865f022e35ec27880711d1625644ab4055800e34e428384c918d600b40268025086200ec02a8adf01ea26fc2a7803700cf2d2c4384055800e1324018802d009a019c4e2808500a9019e0038d390a0e13240168025086211f4223854f0fcd015600384c9006200b40268961138900c6003868d00123f9c012402d80aa06ec1ff8007004a019c1d1802d00aa01e40ad81b503761a3424582d907160e94635804d0cae027c2d48577003e0bb41018031172e1f74065818480f301e4239805503760ffa03cc007004a019c1d18d3700aa06ec1d28c6b0cae14541ff800f0b520f940b981d90152022a033c00700aa06ec04c405580aa019c1fe4077800e130469b4067800e035402a83fe806315dc24280311e3a3ddc0fa80c080ab001c32b830f04e2003c142404d809a28b40038055147203545198025086201fa015c0710055018e03887911af501760388d7a80ab0ff4026c007004a195c02a8473001e017446d845b037601ec02685fb0006030c0f8820100b2222466f404d800e0134052805e80bb015400789cf000e01542d48a35000e035432b8055013e28e40318a26801f001c32b800f00f1015651c8a2f12d6001c30588db004a10c42a382ac808b11bc00380ff147e01ec022404f82a628ca015c0591b0d000e00380250c22007c0158459090a000c07f804f0c6214e423f88c2809f001c01283a50055000e12f80070c3600ac2d88d370186007c308802508b2121431885690062013c2b781150a723b6c1d9800321ca1d62027c0070c22009422c84850c620c0c00183ad08521a0a022c0450a7100ae00385b11a6e00ac82b874e809b01ec0e34041869e2a2201cc0070a0e144401c868d008210fc0268a9100aa292a026c511009a2aac0438b6a809b10fc0d582ff0d021bec23e809517a50106003850700b214643468689007a10c451a851900822aac0438b68808306ac17f86fb012a2b8201cc0070a0e28cc288851900b2) (ReplayFast.packedGroup 5 0x40378dbd1ea2006c0ef8f531eb23fe403580b0800b0004256849d000e018c0e3868f000a252c0408ebf1eae10a47a9400580020764037806d03fe29bc0118053000a022c108832480030114000800981224332000c02b002600e40048073001a01fc00081d30052005c005806d00ee00c402185b708a604042b989f501020b0406480208017000403981d3002e00a47e6803900be01fc048848b121e002c02f809902020e74675840f11ed00060068073001200d4000803900be01fc04886f3058216dc018806d0016122c00e803b042a010c06782570043024401c81c700be01fc37980210582170c2db80310c3e1884036809d091602346758075013500e60048073001a01fc0488fd3013e1bcc83e803900b600d416085b7052600c401d809d0086011a02dc07318b500d602f807f00b6020c0658035008611dc3b7808480b73afc7a9841f1ea900e683e809100fe027c0398fd300be1d1c65b80d1021a05b43378021010e01847ad401380e600e2004c0730012016c0368077006214bc2d9855d0125002603980a106ce0024006805f00fe016c297806d09aa02441fe809f00d2004c03e80b90b21028603b805a801b00340488c92801b2e5c03380310c3e16b2004c0090019017e053807f00be01dc57f843315d1017e02f804300fe028458682691479029e00580a70a0e01da053c05f00fe3dc40508b0d00be028403f8b971fa602a4407405f880201b401885b107fa025c02f407380ce01cc02a803100da016a050c05500e5016e29f800b801601cc02a8400801702847b7807f0016016a050cd2700fe11dc05380390802016c13887371522258460480a107fd029e03f85771ee602ac7b2880f0ad6029c7b880ad00fe3dcc5c980c11e3607d451e40ad8086076a055c0a71ee21ba4054c36703a6010c1ca84530b21029e01c8f7309ca139c7b286e9000100e603f8576803f11fc00f4009801237040f08f5c801307740f18dbe8007000c01c40078012001a02bc057000d029600184b08147084c00340a1818e001a03ac00300e9027e001823a80bf017c003409d80061a5a04cc0031a41025e0018d228123000c88d408f8006083a045cb61000d022600185d4810f000c1e0408580062a7a041c0031335020600188ec80ff1e7c003407d80062a6203dc329000d01e6775800680ef181400340738d12001a037c459000d01b632a800680d717cc00340678bc6001a032c0031555018e00182ea80b7000c14340598006071202ac529000d013600188f08097000c514404980062ac2022c0030511010e2958006808317fc003403b8c06001a018c601000d00be0018ab8805b)) (q (ReplayFast.packedGroup 4 0x4218804d0452012a005c005001a004c00b800b000210c434088f680170014005800d0026005c00788db18a61d343948d1101d2252c11f87dc801f003c47f8019002a241200cc00f11fe006420c88fc803318ac47f80430a2215ac2b84017800210c45198adf15f223ec00b80950f4e377a009c005001a004c00f88fb002f00040278a3315be10c40a781f515fe028c01f401388ee11f4000800d0862004c032804b005e0134051880301e600640244013801a004c46d890511fe0056051805111f9004e00a81ab001e004a00ac01515d1004e51e80a300f201ec51a82c90ac60bf40e8400f9f9604bc3984007800a003c003804300b203fc01e809b1d12396c28880a4801f003400780050002016407f809b1cb631f405280890a163a241d4826f0021003e0028001001e00b407f809b00b23a240138e5a801f019c0208055001b0014003c45b000100160368007000a003404581cf001e004601988da801f000400280ff001a004c037806d011610c400880171cfe00dc4c48049034a003a00bc00100de22a402e4013800a026a006c00106ee0004002809b01fe3904740849d19a9002e3c88000800b00043c8800500ae00040378096800b00040378007093a12b4002800b010201c44a588591b1a3b6c2148ff91b81002e0038063038e) (q (ReplayFast.packedGroup 1 0x24000800508b60014003800b00ce0154020800d007a026400780030a3223f2007cd2f17da0042006d07d223a023a005c005001a004c00b800b00ca) (ReplayFast.packedGroup 0 0x4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29791 : (runProg 6 (evenMask 217) (s29791,get4 s29791 0) p29791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h43 h46 h56 h64 h76 h84 h88 h90 h91 h94 h103 h104 h106 h107 h109 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u88 (R u71 Z370 71) 88) 104)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s29791 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4255 u27 27) u90 90) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5264 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),(R Z5849 u117 117),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120)⟩,⟨Z3120,Z6909,Z3120,Z3120⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4570 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u88 Z1210 88),(R Z5397 u90 90),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2425,Z6136,Z2425,Z2425⟩,⟨Z3378,(R Z7130 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R (R Z4809 u27 27) u76 76) u91 91) u117 117),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u88 Z1637 88),(R (R Z5494 u27 27) u91 91),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2663,Z6428,Z2663,Z2663⟩,⟨Z3618,(R Z7451 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4954 u27 27) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1843 u40 40),(R (R Z5683 u109 109) u117 117),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z6741,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3854,Z7812,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4307 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,Z5301,Z1025,Z1025⟩,⟨(R u43 Z2200 43),Z5942,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u126 Z3202 126),Z6942,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z291,Z4667,Z291,Z291⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5426 u27 27) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u104 Z2488 104),Z6204,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3434,Z7172,Z3434,Z3434⟩⟩,⟨⟨Z557,(R Z4847 u76 76),Z557,Z557⟩,⟨(R u65 Z1698 65),(R Z5528 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6544 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3671,(R Z7530 u28 28),Z3671,Z3671⟩⟩,⟨⟨Z754,(R Z5004 u109 109),Z754,Z754⟩,⟨Z1860,(R (R Z5713 u106 106) u117 117),Z1860,Z1860⟩,⟨(R u57 Z2946 57),Z6785,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4343 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1075 u117 117),(R Z5333 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u43 Z2250 43),Z6004,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3246,(R Z7043 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4749 u76 76),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R Z1495 u94 94),(R (R Z5447 u27 27) u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2542 121),Z6271,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3505,(R Z7249 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z637,(R (R Z4876 u76 76) u109 109),Z637,Z637⟩,⟨Z1744,(R Z5583 u117 117),Z1744,Z1744⟩,⟨Z2743,Z6598,Z2743,Z2743⟩,⟨Z3738,Z7615,Z3738,Z3738⟩⟩,⟨⟨(R Z808 u72 72),Z5037,(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1895,(R (R Z5766 u106 106) u109 109),Z1895,Z1895⟩,⟨(R u121 Z2962 121),(R Z6841 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z3992 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4413,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5366 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6064 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3321,Z7078,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4789 u76 76) u90 90) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1588,(R (R (R Z5467 u27 27) u91 91) u106 106),Z1588,Z1588⟩,⟨Z2612,Z6348,Z2612,Z2612⟩,⟨Z3568,Z7337,Z3568,Z3568⟩⟩,⟨⟨Z683,(R Z4921 u90 90),Z683,Z683⟩,⟨(R (R Z1813 u103 103) u107 107),Z5633,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6700,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3789,(R Z7745 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5210 u27 27) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1963 104),(R Z5821 u109 109),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z3045 121),Z6883,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4271 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5271 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2100 57),Z5856,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6920,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4586 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R Z5404 u90 90) u117 117),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120)⟩,⟨(R (R Z2451 u103 103) u109 109),Z6148,(R (R Z2451 u103 103) u109 109),(R (R Z2451 u103 103) u109 109)⟩,⟨Z3386,(R Z7135 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z514 u27 27),(R Z4819 u76 76),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u88 Z1650 88),(R (R (R Z5499 u27 27) u91 91) u117 117),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u56 Z2667 56),(R Z6456 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3633,Z7466,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4960 u27 27) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1847,(R Z5689 u117 117),Z1847,Z1847⟩,⟨(R (R u56 (R (R Z2904 u24 24) u40 40) 56) u64 64),Z6749,(R (R u56 (R (R Z2904 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u40 40) 56) u64 64)⟩,⟨Z3861,Z7822,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4315 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1041,(R (R (R Z5314 u27 27) u90 90) u91 91),Z1041,Z1041⟩,⟨(R u43 Z2207 43),Z5960,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z6998 u28 28),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R Z295 u72 72),Z4706,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5431 u27 27) u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u104 Z2495 104),Z6224,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3445,Z7194,Z3445,Z3445⟩⟩,⟨⟨(R Z572 u28 28),(R Z4853 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1704 65),(R (R Z5543 u106 106) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2700,(R Z6556 u28 28),Z2700,Z2700⟩,⟨Z3708,Z7561,Z3708,Z3708⟩⟩,⟨⟨Z774,(R Z5015 u106 106),Z774,Z774⟩,⟨Z1864,(R Z5730 u109 109),Z1864,Z1864⟩,⟨(R u121 Z2950 121),(R Z6796 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4351 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1099 u24 24),(R Z5345 u90 90),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2254,Z6022,Z2254,Z2254⟩,⟨Z3260,Z7051,Z3260,Z3260⟩⟩,⟨⟨Z387,(R Z4772 u76 76),Z387,Z387⟩,⟨Z1553,(R (R Z5452 u27 27) u91 91),Z1553,Z1553⟩,⟨Z2581,Z6292,Z2581,Z2581⟩,⟨Z3517,(R Z7255 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4881 u76 76) u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1757,Z5602,Z1757,Z1757⟩,⟨(R u62 Z2777 62),Z6622,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3756,Z7632,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z817 1),Z5050,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5773 u106 106),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6847 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4010 u76 76) u106 106)⟩⟩,⟨⟨⟨Z141,Z4443,Z141,Z141⟩,⟨(R u7 Z1148 7),(R (R (R Z5374 u90 90) u106 106) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2318 u46 46),Z6080,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3328,Z7086,Z3328,Z3328⟩⟩,⟨⟨Z440,(R (R (R Z4795 u76 76) u90 90) u117 117),Z440,Z440⟩,⟨(R Z1600 u91 91),(R (R (R Z5472 u27 27) u91 91) u106 106),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2623,Z6368,Z2623,Z2623⟩,⟨Z3591,(R Z7401 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z693,Z4936,Z693,Z693⟩,⟨(R (R Z1817 u103 103) u107 107),Z5642,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u56 Z2828 56),Z6715,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3806,(R Z7752 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u20 Z866 20),(R (R Z5216 u27 27) u91 91),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1975,(R (R Z5828 u109 109) u117 117),Z1975,Z1975⟩,⟨Z3071,Z6887,Z3071,Z3071⟩,(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4282 u90 90) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5288 u109 109) u117 117),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z2157 u46 46),Z5868,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6926,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z247,(R (R Z4635 u109 109) u117 117),Z247,Z247⟩,⟨(R u57 Z1245 57),(R Z5411 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2461,Z6176,Z2461,Z2461⟩,⟨Z3415,Z7149,Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4830 u76 76) u109 109),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1659,(R (R (R Z5505 u27 27) u91 91) u117 117),Z1659,Z1659⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6472,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3644,Z7488,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4965 u27 27) u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1852,Z5696,Z1852,Z1852⟩,⟨(R u57 Z2938 57),Z6757,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3866,Z7831,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4322 u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R (R (R (R Z5319 u27 27) u90 90) u91 91) u109 109),Z1049,Z1049⟩,⟨Z2242,Z5972,Z2242,Z2242⟩,⟨Z3230,Z7016,Z3230,Z3230⟩⟩,⟨⟨(R u7 Z305 7),Z4730,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1464,(R (R Z5437 u27 27) u91 91),Z1464,Z1464⟩,⟨(R u104 Z2500 104),Z6240,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3456,(R Z7205 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z609,(R Z4858 u76 76),Z609,Z609⟩,⟨Z1723,(R Z5561 u109 109),Z1723,Z1723⟩,⟨(R Z2716 u84 84),(R Z6564 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3715,(R Z7589 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z781,(R Z5020 u106 106),Z781,Z781⟩,⟨Z1874,(R Z5739 u117 117),Z1874,Z1874⟩,⟨(R u121 Z2954 121),Z6805,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4356 u27 27) u91 91) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1103 88),(R Z5352 u90 90),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2260,Z6032,Z2260,Z2260⟩,⟨(R u126 Z3293 126),Z7061,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4777 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1568,(R (R Z5457 u27 27) u91 91),Z1568,Z1568⟩,⟨Z2589,(R Z6310 u28 28),Z2589,Z2589⟩,⟨Z3527,Z7287,Z3527,Z3527⟩⟩,⟨⟨Z654,(R Z4887 u76 76),Z654,Z654⟩,⟨(R Z1762 u106 106),(R Z5615 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6646,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3762,(R Z7733 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u1 Z828 1),(R Z5194 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5779 u106 106) u117 117),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6860,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4486,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u126 Z2390 126),Z6108,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3351,Z7093,Z3351,Z3351⟩⟩,⟨⟨Z453,(R (R (R Z4800 u27 27) u76 76) u91 91),Z453,Z453⟩,⟨(R Z1604 u91 91),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u117 117),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2645,Z6394,Z2645,Z2645⟩,⟨Z3609,(R Z7413 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4942 u90 90) u106 106),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1822,(R (R Z5664 u106 106) u109 109),Z1822,Z1822⟩,⟨Z2839,Z6731,Z2839,Z2839⟩,⟨Z3827,(R Z7764 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R u20 Z877 20),Z5229,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1995 7),(R (R Z5834 u109 109) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6892,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4195 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4291 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z980 20),(R Z5294 u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2162 u46 46),Z5898,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3197 126),Z6932,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z268,(R Z4647 u109 109),Z268,Z268⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5421 u27 27) u91 91) u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6194 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3425,Z7156,Z3425,Z3425⟩⟩,⟨⟨Z550,(R (R Z4839 u76 76) u106 106),Z550,Z550⟩,⟨(R u1 Z1677 1),Z5519,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6492,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3656,(R Z7523 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z746 71),Z4985,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z1856 104),(R Z5704 u117 117),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u57 Z2942 57),Z6764,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3875,Z7852,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4338 u27 27) u91 91) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,(R (R (R (R Z5323 u27 27) u90 90) u91 91) u117 117),Z1070,Z1070⟩,⟨(R u43 Z2246 43),(R Z5990 u28 28),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3234 u64 64),Z7026,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4743 u76 76) u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1472 u30 30),(R (R Z5442 u27 27) u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2512 57),Z6260,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3471,(R Z7217 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z625,(R (R Z4863 u76 76) u106 106),Z625,Z625⟩,⟨Z1734,(R Z5573 u117 117),Z1734,Z1734⟩,⟨Z2731,Z6580,Z2731,Z2731⟩,⟨Z3729,(R Z7594 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z794,(R (R Z5032 u109 109) u117 117),Z794,Z794⟩,⟨Z1885,Z5752,Z1885,Z1885⟩,⟨(R u121 Z2958 121),Z6825,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4366 u27 27) u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u88 Z1115 88),(R Z5357 u90 90),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2285,Z6048,Z2285,Z2285⟩,⟨(R u126 Z3306 126),Z7069,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4783 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1579 u27 27),(R (R Z5462 u27 27) u91 91),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2607,Z6324,Z2607,Z2607⟩,⟨Z3534,(R Z7297 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4893 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u43 Z1770 43),(R (R Z5628 u109 109) u117 117),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u62 Z2792 62),Z6664,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3778,(R Z7739 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z845 65),(R Z5201 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1953 104),(R Z5788 u106 106),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6867,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,(R Z4045 u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4539 u117 117),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u71 Z1171 71),(R (R Z5391 u90 90) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2402 43),Z6124,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3372,Z7104,Z3372,Z3372⟩⟩,⟨⟨Z462,(R (R (R (R Z4805 u27 27) u76 76) u91 91) u109 109),Z462,Z462⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5489 u27 27) u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2649,(R Z6412 u28 28),Z2649,Z2649⟩,⟨Z3614,(R Z7445 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z707 7),(R Z4950 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1832,(R Z5670 u106 106),Z1832,Z1832⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),Z6735,(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩,⟨Z3831,(R Z7768 u28 28),Z3831,Z3831⟩⟩,⟨⟨Z882,Z5245,Z882,Z882⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u120 120),(R Z5843 u117 117),(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R u104 (R Z2077 u103 103) 104) u120 120)⟩,⟨Z3114,Z6897,Z3114,Z3114⟩,(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4256 u27 27) u90 90) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),Z5266,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5852,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3121,Z6911,Z3121,Z3121⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4575 u106 106) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R (R Z5399 u90 90) u117 117),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨Z2437,Z6138,Z2437,Z2437⟩,⟨Z3382,(R Z7131 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z4811 u27 27) u76 76) u91 91),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1638,(R (R (R Z5495 u27 27) u91 91) u117 117),Z1638,Z1638⟩,⟨Z2664,Z6440,Z2664,Z2664⟩,⟨Z3619,(R Z7452 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4956 u27 27) u91 91) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1844 u40 40),(R Z5685 u109 109),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R u56 (R Z2900 u24 24) 56) u64 64),Z6744,(R (R u56 (R Z2900 u24 24) 56) u64 64),(R (R u56 (R Z2900 u24 24) 56) u64 64)⟩,⟨Z3858,Z7813,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4310 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1027,(R Z5308 u117 117),Z1027,Z1027⟩,⟨(R u43 Z2202 43),Z5950,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R u126 Z3204 126),Z6953,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z292,Z4670,Z292,Z292⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5427 u27 27) u91 91) u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u104 Z2489 104),Z6208,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3439,Z7188,Z3439,Z3439⟩⟩,⟨⟨Z559,(R Z4848 u76 76),Z559,Z559⟩,⟨(R u65 Z1700 65),(R Z5534 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6548 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3675,Z7542,Z3675,Z3675⟩⟩,⟨⟨Z758,(R Z5008 u117 117),Z758,Z758⟩,⟨(R u104 Z1861 104),(R Z5715 u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u57 Z2947 57),Z6786,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4344 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R Z5338 u90 90),Z1076,Z1076⟩,⟨(R u43 Z2251 43),Z6008,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3257,Z7046,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z335 7),(R Z4750 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1496 u94 94),(R (R Z5448 u27 27) u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2556 u117 117),Z6272,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3509,(R Z7250 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z646,(R (R Z4877 u76 76) u109 109),Z646,Z646⟩,⟨Z1750,Z5586,Z1750,Z1750⟩,⟨Z2744,Z6600,Z2744,Z2744⟩,⟨Z3739,Z7627,Z3739,Z3739⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R Z5043 u117 117),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨Z1897,(R Z5768 u106 106),Z1897,Z1897⟩,⟨(R u121 Z2963 121),(R Z6844 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z3995 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4418,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,Z6068,Z2310,Z2310⟩,⟨Z3323,Z7080,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4791 u76 76) u90 90) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1589,(R (R (R Z5468 u27 27) u91 91) u106 106),Z1589,Z1589⟩,⟨Z2613,Z6356,Z2613,Z2613⟩,⟨Z3569,(R Z7359 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z687,(R Z4927 u106 106),Z687,Z687⟩,⟨(R Z1814 u103 103),(R Z5634 u117 117),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2825,Z6708,Z2825,Z2825⟩,⟨Z3801,(R Z7747 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1965 104),(R Z5822 u109 109),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z3046 121),Z6884,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4062 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4274 u90 90) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z943 u27 27),(R (R Z5273 u106 106) u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u57 Z2102 57),(R Z5858 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6922 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4627 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R Z5406 u90 90),Z1235,Z1235⟩,⟨(R (R Z2452 u103 103) u107 107),Z6160,(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,⟨Z3388,(R Z7136 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4822 u76 76) u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1651,(R (R Z5501 u27 27) u91 91),Z1651,Z1651⟩,⟨(R u20 Z2670 20),Z6460,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3635,Z7470,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4961 u27 27) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 Z1849 104),Z5692,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z2933 57),Z6750,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3862,Z7827,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4316 u27 27) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,(R (R (R Z5315 u27 27) u90 90) u91 91),Z1044,Z1044⟩,⟨(R u43 Z2208 43),Z5962,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨Z3211,(R Z6999 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z296 u72 72),Z4707,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1447,(R (R (R Z5433 u27 27) u91 91) u106 106),Z1447,Z1447⟩,⟨(R u104 Z2497 104),Z6228,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3446,Z7195,Z3446,Z3446⟩⟩,⟨⟨Z599,(R Z4854 u76 76),Z599,Z599⟩,⟨Z1712,(R (R Z5547 u106 106) u117 117),Z1712,Z1712⟩,⟨Z2706,(R Z6560 u28 28),Z2706,Z2706⟩,⟨Z3710,Z7566,Z3710,Z3710⟩⟩,⟨⟨Z777,(R Z5016 u106 106),Z777,Z777⟩,⟨Z1868,(R Z5734 u117 117),Z1868,Z1868⟩,⟨(R u121 Z2951 121),Z6798,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4353 u27 27) u91 91) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5347 u90 90),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2255,Z6024,Z2255,Z2255⟩,⟨Z3261,Z7054,Z3261,Z3261⟩⟩,⟨⟨(R u1 Z389 1),(R Z4773 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1555,(R (R Z5453 u27 27) u91 91),Z1555,Z1555⟩,⟨Z2582,Z6296,Z2582,Z2582⟩,⟨Z3519,(R Z7256 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4882 u76 76) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1759 u106 106),(R Z5604 u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u62 Z2780 62),Z6628,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3758,(R Z7646 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u1 Z823 1),(R Z5053 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R Z5775 u106 106) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6852,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4012 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4462,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u7 Z1149 7),(R (R Z5375 u90 90) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2319 u46 46),Z6092,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3335,Z7088,Z3335,Z3335⟩⟩,⟨⟨Z446,(R (R Z4797 u76 76) u90 90),Z446,Z446⟩,⟨(R Z1601 u91 91),(R (R (R Z5481 u27 27) u91 91) u109 109),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2629,Z6376,Z2629,Z2629⟩,⟨Z3593,Z7404,Z3593,Z3593⟩⟩,⟨⟨Z696,(R (R (R Z4937 u27 27) u90 90) u91 91),Z696,Z696⟩,⟨Z1818,Z5646,Z1818,Z1818⟩,⟨(R u56 Z2830 56),Z6716,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3809,(R Z7753 u28 28),Z3809,Z3809⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z5217 u27 27) u91 91),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u7 Z1990 7),(R Z5830 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3092 u64 64),Z6888,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4283 u90 90) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5290 u109 109),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z2159 u46 46),(R Z5871 u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6928,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z262,(R (R Z4636 u109 109) u117 117),Z262,Z262⟩,⟨(R u121 Z1279 121),(R (R Z5413 u90 90) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6180,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3420,Z7150,Z3420,Z3420⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4832 u76 76),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u1 Z1663 1),(R (R Z5508 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u20 Z2675 20),Z6480,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3645,(R Z7491 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z740 71),Z4973,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1853,(R Z5698 u117 117),Z1853,Z1853⟩,⟨(R u57 Z2939 57),Z6760,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3868,Z7842,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4330 u27 27) u91 91) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1051,(R (R (R Z5320 u27 27) u90 90) u91 91),Z1051,Z1051⟩,⟨(R u43 Z2243 43),Z5976,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3231,Z7023,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z316 7),(R Z4734 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1469 u30 30),(R (R Z5438 u27 27) u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2503,Z6244,Z2503,Z2503⟩,⟨Z3458,Z7207,Z3458,Z3458⟩⟩,⟨⟨Z620,(R (R (R Z4860 u76 76) u106 106) u109 109),Z620,Z620⟩,⟨Z1724,(R (R Z5562 u109 109) u117 117),Z1724,Z1724⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6568 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3716,(R Z7590 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z783,(R Z5029 u109 109),Z783,Z783⟩,⟨Z1876,Z5741,Z1876,Z1876⟩,⟨(R u121 Z2955 121),(R Z6808 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z3898⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4362 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1105 88),(R (R Z5353 u90 90) u106 106),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2261,Z6036,Z2261,Z2261⟩,⟨(R u126 Z3294 126),Z7064,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4778 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1574 u27 27),(R (R Z5458 u27 27) u91 91),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2598,(R Z6312 u28 28),Z2598,Z2598⟩,⟨Z3528,Z7292,Z3528,Z3528⟩⟩,⟨⟨Z657,(R Z4888 u76 76),Z657,Z657⟩,⟨(R Z1763 u106 106),(R Z5625 u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6648,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3763,(R Z7734 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u1 Z830 1),(R Z5197 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5782 u106 106),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z3018,Z6861,Z3018,Z3018⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨Z163,Z4506,Z163,Z163⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R Z5380 u90 90) u106 106),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u126 Z2394 126),Z6112,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3352,(R Z7097 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z456,(R (R (R Z4801 u27 27) u76 76) u91 91),Z456,Z456⟩,⟨(R Z1605 u91 91),(R (R (R Z5486 u27 27) u91 91) u109 109),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2646,Z6400,Z2646,Z2646⟩,⟨Z3610,Z7416,Z3610,Z3610⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4944 u90 90) u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1826,(R Z5665 u106 106),Z1826,Z1826⟩,⟨Z2842,Z6732,Z2842,Z2842⟩,⟨Z3828,(R Z7765 u28 28),Z3828,Z3828⟩⟩,⟨⟨(R u20 Z878 20),Z5233,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u7 Z1996 7),(R Z5837 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3105,Z6893,Z3105,Z3105⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4294 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z986 20),Z5296,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u43 Z2194 43),Z5902,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u126 Z3198 126),Z6933,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z269,(R Z4648 u109 109),Z269,Z269⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5423 u27 27) u91 91) u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u104 Z2482 104),(R Z6196 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3427,Z7167,Z3427,Z3427⟩⟩,⟨⟨Z551,(R Z4842 u76 76),Z551,Z551⟩,⟨(R u1 Z1678 1),Z5521,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u20 Z2681 20),(R Z6536 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3661,(R Z7527 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z748 71),Z4986,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 Z1857 104),(R (R Z5709 u106 106) u109 109),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2943 57),Z6779,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4339 u27 27) u91 91) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z5325 u27 27) u90 90) u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u43 Z2247 43),(R Z5992 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3235 u64 64),Z7036,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4745 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1484,(R (R Z5443 u27 27) u91 91),Z1484,Z1484⟩,⟨(R u57 Z2518 57),Z6264,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3472,Z7219,Z3472,Z3472⟩⟩,⟨⟨Z626,(R (R (R Z4864 u76 76) u106 106) u117 117),Z626,Z626⟩,⟨Z1735,Z5575,Z1735,Z1735⟩,⟨Z2735,Z6588,Z2735,Z2735⟩,⟨Z3733,(R Z7595 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z800,(R Z5034 u109 109),Z800,Z800⟩,⟨Z1888,(R (R Z5761 u106 106) u109 109),Z1888,Z1888⟩,⟨(R u121 Z2959 121),Z6828,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4392 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u88 Z1118 88),(R Z5362 u90 90),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6052,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3318,(R Z7072 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4784 u27 27) u76 76) u90 90) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1581,(R (R Z5463 u27 27) u91 91),Z1581,Z1581⟩,⟨Z2608,Z6328,Z2608,Z2608⟩,⟨Z3563,Z7300,Z3563,Z3563⟩⟩,⟨⟨Z679,(R (R Z4894 u76 76) u117 117),Z679,Z679⟩,⟨(R u43 Z1773 43),(R Z5630 u109 109),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u126 Z2815 126),Z6672,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3780,(R Z7740 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z847 65),(R Z5202 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1954 104),(R Z5817 u109 109),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3029 57),Z6878,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4545,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u71 Z1172 71),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2404,(R Z6130 u28 28),Z2404,Z2404⟩,⟨Z3373,Z7105,Z3373,Z3373⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4806 u27 27) u76 76) u91 91),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z5490 u27 27) u91 91) u117 117),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨Z2658,Z6416,Z2658,Z2658⟩,⟨Z3615,(R Z7446 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z710 7),(R Z4951 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1833,(R Z5671 u106 106),Z1833,Z1833⟩,⟨(R (R (R Z2875 u103 103) u117 117) u120 120),(R Z6738 u28 28),(R (R (R Z2875 u103 103) u117 117) u120 120),(R (R (R Z2875 u103 103) u117 117) u120 120)⟩,⟨Z3832,Z7773,Z3832,Z3832⟩⟩,⟨⟨Z897,(R Z5258 u106 106),Z897,Z897⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),Z5845,(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,⟨Z3117,Z6898,Z3117,Z3117⟩,Z4245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4263 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5269 u106 106) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R Z5853 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3123,Z6918,Z3123,Z3123⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4582 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R Z5401 u90 90),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u109 109),Z6142,(R (R (R Z2448 u103 103) u107 107) u109 109),(R (R (R Z2448 u103 103) u107 107) u109 109)⟩,⟨Z3384,(R Z7133 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z4812 u27 27) u76 76) u91 91),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u88 Z1640 88),(R (R Z5497 u27 27) u91 91),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2665,Z6444,Z2665,Z2665⟩,⟨Z3620,Z7454,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4958 u27 27) u91 91) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 Z1845 104),(R Z5686 u109 109),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64),Z6745,(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64)⟩,⟨Z3859,Z7817,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4311 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,Z5312,Z1032,Z1032⟩,⟨(R u43 Z2204 43),Z5956,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u126 Z3205 126),(R Z6961 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z293,Z4671,Z293,Z293⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5429 u27 27) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u104 Z2491 104),Z6212,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3441,Z7189,Z3441,Z3441⟩⟩,⟨⟨Z561,(R (R Z4849 u76 76) u106 106),Z561,Z561⟩,⟨(R u65 Z1701 65),(R Z5538 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2694,(R Z6554 u28 28),Z2694,Z2694⟩,⟨Z3677,Z7544,Z3677,Z3677⟩⟩,⟨⟨Z770,Z5010,Z770,Z770⟩,⟨(R u104 Z1862 104),(R Z5727 u109 109),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u57 Z2948 57),Z6789,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4346 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R Z5341 u90 90),Z1082,Z1082⟩,⟨(R u43 Z2252 43),Z6016,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3258,Z7049,Z3258,Z3258⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4768 u76 76) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1497 u94 94),(R (R Z5449 u27 27) u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2560,Z6280,Z2560,Z2560⟩,⟨Z3512,(R Z7253 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4878 u76 76) u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1751,Z5592,Z1751,Z1751⟩,⟨Z2772,Z6614,Z2772,Z2772⟩,⟨Z3741,Z7630,Z3741,Z3741⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5046,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R Z5770 u106 106) u117 117),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u121 Z2964 121),(R Z6845 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4419,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5371 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2313,Z6072,Z2313,Z2313⟩,⟨Z3325,Z7081,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4793 u76 76) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1594,(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),Z1594,Z1594⟩,⟨Z2619,(R Z6362 u28 28),Z2619,Z2619⟩,⟨Z3570,(R Z7360 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z689,Z4931,Z689,Z689⟩,⟨(R Z1815 u107 107),Z5636,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2826 56),Z6712,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3803,(R Z7750 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5214 u27 27) u91 91) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1966 104),(R (R Z5824 u109 109) u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z3055 121),Z6885,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4063 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4275 u90 90) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5275 u106 106),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R Z5859 u117 117),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6923,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4630 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5407 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u109 109),Z6168,(R (R (R Z2453 u103 103) u107 107) u109 109),(R (R (R Z2453 u103 103) u107 107) u109 109)⟩,⟨Z3390,Z7145,Z3390,Z3390⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4825 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u88 Z1652 88),(R (R Z5502 u27 27) u91 91),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u56 Z2671 56),Z6464,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3641,Z7472,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4962 u27 27) u91 91) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 Z1850 104),Z5693,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u57 Z2935 57),(R Z6754 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3863,Z7828,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4318 u27 27) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,(R (R (R Z5316 u27 27) u90 90) u91 91),Z1046,Z1046⟩,⟨(R u43 Z2210 43),Z5964,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3228,Z7003,Z3228,Z3228⟩⟩,⟨⟨(R Z297 u72 72),(R Z4714 u117 117),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1459,(R (R (R Z5435 u27 27) u91 91) u109 109),Z1459,Z1459⟩,⟨(R u104 Z2498 104),Z6232,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3451,Z7198,Z3451,Z3451⟩⟩,⟨⟨Z605,(R (R Z4855 u76 76) u117 117),Z605,Z605⟩,⟨Z1713,(R Z5549 u106 106),Z1713,Z1713⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6562 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3712,(R Z7568 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z779,(R (R Z5017 u106 106) u117 117),Z779,Z779⟩,⟨Z1871,Z5736,Z1871,Z1871⟩,⟨(R u121 Z2952 121),Z6802,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4354 u27 27) u91 91) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1101 u30 30),(R (R Z5348 u90 90) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2257,Z6028,Z2257,Z2257⟩,⟨Z3263,Z7055,Z3263,Z3263⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4774 u76 76) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1557,(R (R (R Z5454 u27 27) u91 91) u106 106),Z1557,Z1557⟩,⟨Z2585,Z6300,Z2585,Z2585⟩,⟨Z3521,Z7268,Z3521,Z3521⟩⟩,⟨⟨Z652,(R Z4883 u76 76),Z652,Z652⟩,⟨(R Z1760 u106 106),Z5606,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u62 Z2781 62),Z6632,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3759,(R Z7649 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u1 Z825 1),Z5056,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1924,(R Z5777 u106 106),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6856,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4018 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4473 u106 106),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z5376 u90 90) u106 106),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R Z2320 u46 46),Z6100,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3337,Z7091,Z3337,Z3337⟩⟩,⟨⟨Z450,(R (R Z4798 u76 76) u90 90),Z450,Z450⟩,⟨(R Z1602 u91 91),(R (R (R Z5482 u27 27) u91 91) u109 109),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2632,Z6380,Z2632,Z2632⟩,⟨Z3594,Z7407,Z3594,Z3594⟩⟩,⟨⟨(R Z699 u94 94),(R Z4940 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1820,Z5656,Z1820,Z1820⟩,⟨Z2836,(R Z6721 u28 28),Z2836,Z2836⟩,⟨Z3823,(R Z7756 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z869,(R (R (R Z5218 u27 27) u91 91) u117 117),Z869,Z869⟩,⟨(R u7 Z1992 7),(R Z5831 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6889,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4286 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z973 20),Z5292,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2160,Z5878,Z2160,Z2160⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6929,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z265,(R Z4643 u109 109),Z265,Z265⟩,⟨(R u121 Z1280 121),(R Z5417 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6184,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3422,Z7154,Z3422,Z3422⟩⟩,⟨⟨Z547,(R Z4833 u76 76),Z547,Z547⟩,⟨(R u1 Z1666 1),(R Z5513 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2677 56),Z6484,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3651,Z7500,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z742 71),(R Z4975 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1854,Z5700,Z1854,Z1854⟩,⟨(R u57 Z2940 57),Z6761,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3873,Z7849,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4331 u27 27) u91 91) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1054,(R (R (R Z5321 u27 27) u90 90) u91 91),Z1054,Z1054⟩,⟨(R u43 Z2244 43),Z5980,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3232 u64 64),Z7024,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4736 u27 27) u76 76) u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1470 u30 30),(R (R (R Z5439 u27 27) u91 91) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2507,Z6248,Z2507,Z2507⟩,⟨Z3469,Z7211,Z3469,Z3469⟩⟩,⟨⟨Z621,(R (R Z4861 u76 76) u106 106),Z621,Z621⟩,⟨Z1726,(R Z5565 u109 109),Z1726,Z1726⟩,⟨(R (R Z2718 u84 84) u120 120),Z6572,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3719,(R Z7591 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z787,(R Z5030 u109 109),Z787,Z787⟩,⟨Z1877,Z5742,Z1877,Z1877⟩,⟨(R u121 Z2956 121),Z6814,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4363 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R (R Z5355 u90 90) u109 109),Z1108,Z1108⟩,⟨Z2262,Z6040,Z2262,Z2262⟩,⟨(R u126 Z3302 126),Z7067,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4780 u76 76) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1577,(R (R Z5459 u27 27) u91 91),Z1577,Z1577⟩,⟨Z2602,Z6316,Z2602,Z2602⟩,⟨Z3530,Z7293,Z3530,Z3530⟩⟩,⟨⟨Z663,(R Z4889 u76 76),Z663,Z663⟩,⟨(R Z1764 u106 106),(R Z5626 u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u62 Z2789 62),Z6652,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3775,(R Z7737 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5198 u90 90) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1951 104),(R (R Z5784 u106 106) u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3019 57),Z6865,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4523 u109 109),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R (R Z5381 u90 90) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2396 u106 106) u109 109),Z6116,(R (R Z2396 u106 106) u109 109),(R (R Z2396 u106 106) u109 109)⟩,⟨Z3353,Z7098,Z3353,Z3353⟩⟩,⟨⟨Z459,(R (R (R Z4802 u27 27) u76 76) u91 91),Z459,Z459⟩,⟨Z1606,(R (R (R Z5487 u27 27) u91 91) u109 109),Z1606,Z1606⟩,⟨Z2647,Z6404,Z2647,Z2647⟩,⟨Z3611,Z7421,Z3611,Z3611⟩⟩,⟨⟨(R Z704 u94 94),(R Z4946 u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1827,(R Z5666 u106 106),Z1827,Z1827⟩,⟨Z2869,Z6733,Z2869,Z2869⟩,⟨Z3829,(R Z7766 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R u20 Z879 20),Z5236,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u7 Z1997 7),(R Z5839 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3106,Z6894,Z3106,Z3106⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4299 u90 90) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),Z5297,(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨(R u43 Z2196 43),Z5906,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u126 Z3200 126),(R Z6936 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z270,Z4665,Z270,Z270⟩,⟨(R Z1312 u28 28),(R (R Z5424 u27 27) u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u104 Z2485 104),Z6200,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3428,Z7168,Z3428,Z3428⟩⟩,⟨⟨Z553,(R Z4843 u76 76),Z553,Z553⟩,⟨(R u65 Z1689 65),Z5526,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u20 Z2682 20),(R Z6538 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3663,(R Z7528 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z749 71),Z4989,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1858,(R Z5710 u106 106),Z1858,Z1858⟩,⟨(R u57 Z2944 57),Z6780,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4340 u27 27) u91 91) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1073 u117 117),(R (R (R Z5326 u27 27) u90 90) u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u43 Z2248 43),Z5996,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3244,Z7038,Z3244,Z3244⟩⟩,⟨⟨(R u71 Z328 71),(R Z4746 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1485,(R (R (R Z5444 u27 27) u91 91) u106 106),Z1485,Z1485⟩,⟨(R u121 Z2535 121),Z6268,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3501,Z7220,Z3501,Z3501⟩⟩,⟨⟨Z628,(R (R Z4866 u76 76) u106 106),Z628,Z628⟩,⟨Z1736,(R Z5577 u117 117),Z1736,Z1736⟩,⟨Z2740,Z6592,Z2740,Z2740⟩,⟨Z3735,(R Z7596 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R Z5035 u109 109),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1893,(R (R Z5762 u106 106) u109 109),Z1893,Z1893⟩,⟨(R u121 Z2960 121),(R Z6839 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4405 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5363 u90 90) u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6056,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3319,Z7074,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4787 u76 76) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1582,(R (R (R (R Z5465 u27 27) u91 91) u106 106) u109 109),Z1582,Z1582⟩,⟨Z2610,Z6336,Z2610,Z2610⟩,⟨Z3564,Z7303,Z3564,Z3564⟩⟩,⟨⟨Z680,(R Z4897 u76 76),Z680,Z680⟩,⟨(R u43 Z1779 43),(R Z5631 u109 109),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u126 Z2816 126),Z6692,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3782,(R Z7741 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5204 u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1961 104),(R Z5818 u109 109),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6879,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4551,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R (R Z5395 u90 90) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2407 43),(R Z6131 u28 28),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3375,(R Z7128 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R (R Z4807 u27 27) u76 76) u91 91),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R Z5492 u27 27) u91 91),(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨Z2660,Z6420,Z2660,Z2660⟩,⟨Z3616,(R Z7449 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4952 u27 27) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1834,(R Z5680 u109 109),Z1834,Z1834⟩,⟨(R (R Z2876 u103 103) u120 120),Z6739,(R (R Z2876 u103 103) u120 120),(R (R Z2876 u103 103) u120 120)⟩,⟨Z3833,Z7799,Z3833,Z3833⟩⟩,⟨⟨Z909,Z5261,Z909,Z909⟩,⟨(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),Z5846,(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120)⟩,⟨Z3118,Z6899,Z3118,Z3118⟩,Z4251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4266 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z915 u90 90),(R Z5270 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5855,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3124,Z6919,Z3124,Z3124⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4583 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R Z5402 u90 90),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u109 109),Z6144,(R (R (R Z2449 u103 103) u107 107) u109 109),(R (R (R Z2449 u103 103) u107 107) u109 109)⟩,⟨Z3385,(R Z7134 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z493,(R (R Z4818 u76 76) u109 109),Z493,Z493⟩,⟨(R u88 Z1649 88),(R (R Z5498 u27 27) u91 91),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2666,Z6448,Z2666,Z2666⟩,⟨Z3632,Z7461,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4959 u27 27) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1846,Z5687,Z1846,Z1846⟩,⟨(R (R u56 (R (R Z2903 u24 24) u40 40) 56) u64 64),Z6746,(R (R u56 (R (R Z2903 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u40 40) 56) u64 64)⟩,⟨Z3860,Z7820,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4314 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R (R (R Z5313 u27 27) u90 90) u91 91),Z1038,Z1038⟩,⟨(R u43 Z2206 43),Z5958,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨(R u126 Z3207 126),Z6976,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4679 u117 117),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5430 u27 27) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2493,Z6220,Z2493,Z2493⟩,⟨Z3443,(R Z7192 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z564,(R Z4852 u76 76),Z564,Z564⟩,⟨(R u65 Z1703 65),Z5540,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2695,(R Z6555 u28 28),Z2695,Z2695⟩,⟨Z3707,Z7548,Z3707,Z3707⟩⟩,⟨⟨Z771,(R (R Z5013 u106 106) u109 109),Z771,Z771⟩,⟨(R u104 Z1863 104),(R (R Z5728 u109 109) u117 117),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u121 Z2949 121),Z6791,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4350 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5344 u90 90) u109 109),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2253,Z6020,Z2253,Z2253⟩,⟨Z3259,Z7050,Z3259,Z3259⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4769 u27 27) u76 76) u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1498 u94 94),(R (R (R Z5450 u27 27) u91 91) u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2576,Z6284,Z2576,Z2576⟩,⟨Z3515,(R Z7254 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z4879 u76 76) u109 109) u117 117),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1754,(R Z5600 u109 109),Z1754,Z1754⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6620,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3754,Z7631,Z3754,Z3754⟩⟩,⟨⟨Z811,(R Z5047 u117 117),Z811,Z811⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z5772 u106 106),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6846 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4007 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4420,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5372 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2316 u46 46),Z6076,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3326,(R Z7085 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z436,(R (R Z4794 u76 76) u90 90),Z436,Z436⟩,⟨Z1595,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1595,Z1595⟩,⟨Z2620,(R Z6364 u28 28),Z2620,Z2620⟩,⟨Z3589,Z7398,Z3589,Z3589⟩⟩,⟨⟨Z691,Z4935,Z691,Z691⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5639 u117 117),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u56 Z2827 56),Z6713,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3805,(R Z7751 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z864,(R (R Z5215 u27 27) u91 91),Z864,Z864⟩,⟨Z1968,(R Z5827 u109 109),Z1968,Z1968⟩,⟨(R (R Z3069 u91 91) u107 107),Z6886,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4276 u90 90) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R Z5276 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2151,(R Z5864 u117 117),Z2151,Z2151⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6925,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4633 u109 109) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1244 57),(R Z5410 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2454,Z6172,Z2454,Z2454⟩,⟨Z3413,Z7148,Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4827 u76 76),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1655 u94 94),(R (R (R Z5504 u27 27) u91 91) u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u56 Z2672 56),Z6468,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3642,Z7483,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4964 u27 27) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u104 Z1851 104),(R Z5694 u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2936 57),Z6756,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3864,Z7830,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4319 u27 27) u91 91),Z35,Z35⟩,⟨Z1047,(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),Z1047,Z1047⟩,⟨(R u43 Z2212 43),Z5968,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3229,Z7010,Z3229,Z3229⟩⟩,⟨⟨Z298,(R Z4719 u117 117),Z298,Z298⟩,⟨Z1461,(R (R Z5436 u27 27) u91 91),Z1461,Z1461⟩,⟨Z2499,Z6236,Z2499,Z2499⟩,⟨Z3454,Z7200,Z3454,Z3454⟩⟩,⟨⟨Z606,(R Z4857 u76 76),Z606,Z606⟩,⟨Z1717,(R Z5559 u109 109),Z1717,Z1717⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6563 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3713,(R Z7588 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z780,(R Z5019 u106 106),Z780,Z780⟩,⟨Z1873,Z5737,Z1873,Z1873⟩,⟨(R u121 Z2953 121),Z6804,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4355 u27 27) u91 91) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5350 u90 90),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2258,Z6030,Z2258,Z2258⟩,⟨(R u126 Z3291 126),(R Z7058 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4776 u76 76) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1562,(R (R (R Z5456 u27 27) u91 91) u109 109),Z1562,Z1562⟩,⟨Z2586,Z6304,Z2586,Z2586⟩,⟨Z3524,Z7269,Z3524,Z3524⟩⟩,⟨⟨Z653,(R Z4884 u76 76),Z653,Z653⟩,⟨Z1761,(R (R Z5609 u106 106) u109 109),Z1761,Z1761⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6644,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3760,(R Z7650 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5193 u27 27) u90 90) u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1931,(R Z5778 u106 106),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6859,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4019 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4474 u106 106),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R Z5377 u90 90) u106 106),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u126 Z2388 126),Z6104,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3341,Z7092,Z3341,Z3341⟩⟩,⟨⟨Z452,(R (R (R Z4799 u27 27) u76 76) u91 91),Z452,Z452⟩,⟨Z1603,(R (R (R Z5483 u27 27) u91 91) u109 109),Z1603,Z1603⟩,⟨Z2634,Z6392,Z2634,Z2634⟩,⟨Z3596,Z7409,Z3596,Z3596⟩⟩,⟨⟨(R Z701 u94 94),(R Z4941 u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1821,Z5657,Z1821,Z1821⟩,⟨Z2837,Z6727,Z2837,Z2837⟩,⟨Z3826,(R Z7763 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z5220 u27 27) u91 91),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u7 Z1993 7),(R (R Z5833 u109 109) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6891 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4194 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4288 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z974 20),Z5293,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2161 u46 46),Z5886,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3195 126),Z6931,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z267,(R Z4646 u109 109),Z267,Z267⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5419 u27 27) u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6188,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3424,Z7155,Z3424,Z3424⟩⟩,⟨⟨Z548,(R Z4838 u76 76),Z548,Z548⟩,⟨(R u1 Z1672 1),(R Z5517 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2678 56),Z6488,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3653,(R Z7522 u28 28),Z3653,Z3653⟩⟩,⟨⟨(R u71 Z745 71),Z4977,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 Z1855 104),Z5701,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u57 Z2941 57),Z6762,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3874,Z7851,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4332 u27 27) u91 91) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1060,(R (R (R Z5322 u27 27) u90 90) u91 91),Z1060,Z1060⟩,⟨(R u43 Z2245 43),Z5984,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3233 u64 64),Z7025,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4739 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1471 u30 30),(R (R Z5441 u27 27) u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2509 57),(R Z6256 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3470,Z7213,Z3470,Z3470⟩⟩,⟨⟨Z623,(R (R Z4862 u76 76) u106 106),Z623,Z623⟩,⟨Z1729,Z5570,Z1729,Z1729⟩,⟨Z2722,Z6576,Z2722,Z2722⟩,⟨Z3722,(R Z7593 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z788,(R Z5031 u109 109),Z788,Z788⟩,⟨Z1879,(R Z5748 u117 117),Z1879,Z1879⟩,⟨(R u121 Z2957 121),Z6817,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4364 u27 27) u91 91),Z88,Z88⟩,⟨(R u88 Z1114 88),(R Z5356 u90 90),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2268,Z6044,Z2268,Z2268⟩,⟨(R u126 Z3303 126),Z7068,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4782 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1578 u27 27),(R (R (R Z5460 u27 27) u91 91) u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2605,Z6320,Z2605,Z2605⟩,⟨Z3531,Z7294,Z3531,Z3531⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4890 u76 76) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1765,(R Z5627 u109 109),Z1765,Z1765⟩,⟨(R u62 Z2790 62),Z6660,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3776,(R Z7738 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5200 u90 90) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1952 104),(R (R Z5785 u106 106) u117 117),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z3020 57),Z6866,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4531,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u71 Z1169 71),(R (R Z5390 u90 90) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2401,Z6120,Z2401,Z2401⟩,⟨Z3355,Z7103,Z3355,Z3355⟩⟩,⟨⟨Z460,(R (R (R (R Z4803 u27 27) u76 76) u91 91) u106 106),Z460,Z460⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z5488 u27 27) u91 91),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2648,(R Z6410 u28 28),Z2648,Z2648⟩,⟨Z3613,Z7427,Z3613,Z3613⟩⟩,⟨⟨Z705,(R Z4947 u90 90),Z705,Z705⟩,⟨Z1828,(R (R Z5668 u106 106) u117 117),Z1828,Z1828⟩,⟨(R (R (R Z2872 u103 103) u117 117) u120 120),Z6734,(R (R (R Z2872 u103 103) u117 117) u120 120),(R (R (R Z2872 u103 103) u117 117) u120 120)⟩,⟨Z3830,(R Z7767 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z881,(R Z5239 u109 109),Z881,Z881⟩,⟨(R u104 Z2067 104),Z5842,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3107,Z6895,Z3107,Z3107⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4306 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5299 u117 117),Z1023,Z1023⟩,⟨(R u43 Z2198 43),Z5918,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u126 Z3201 126),Z6939,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z271,Z4666,Z271,Z271⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5425 u27 27) u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2487,Z6202,Z2487,Z2487⟩,⟨Z3433,Z7170,Z3433,Z3433⟩⟩,⟨⟨Z555,(R (R Z4845 u76 76) u117 117),Z555,Z555⟩,⟨(R u65 Z1692 65),Z5527,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2683 56),(R Z6542 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3665,(R Z7529 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z751 71),(R Z4992 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1859,(R Z5712 u106 106),Z1859,Z1859⟩,⟨(R u57 Z2945 57),(R Z6783 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4342 u27 27) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u117 117),(R Z5328 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u43 Z2249 43),Z6000,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3245,Z7039,Z3245,Z3245⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4747 u76 76) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1487,(R (R (R Z5446 u27 27) u91 91) u109 109),Z1487,Z1487⟩,⟨(R u121 Z2541 121),Z6269,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3503,(R Z7248 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z631,(R (R Z4867 u76 76) u106 106),Z631,Z631⟩,⟨Z1741,Z5580,Z1741,Z1741⟩,⟨Z2741,Z6596,Z2741,Z2741⟩,⟨Z3737,Z7614,Z3737,Z3737⟩⟩,⟨⟨(R (R Z806 u72 72) u76 76),Z5036,(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨Z1894,(R (R (R Z5764 u106 106) u109 109) u117 117),Z1894,Z1894⟩,⟨(R u121 Z2961 121),(R Z6840 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z3990 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4408 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R (R Z5365 u90 90) u109 109),Z1129,Z1129⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6062 u28 28),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3320,Z7075,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4788 u76 76) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1583,(R (R (R Z5466 u27 27) u91 91) u106 106),Z1583,Z1583⟩,⟨Z2611,Z6340,Z2611,Z2611⟩,⟨Z3566,(R Z7322 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z682,(R (R Z4900 u76 76) u117 117),Z682,Z682⟩,⟨Z1788,Z5632,Z1788,Z1788⟩,⟨(R u126 Z2818 126),Z6694,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3783,(R Z7744 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u65 Z851 65),(R Z5206 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1962 104),(R (R Z5819 u109 109) u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6881,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4562 u106 106),Z194,Z194⟩,⟨(R u71 Z1175 71),(R (R Z5396 u90 90) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2413 43),(R Z6132 u28 28),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3376,(R Z7129 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z4808 u27 27) u76 76) u91 91),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5493 u27 27) u91 91),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2661,Z6424,Z2661,Z2661⟩,⟨Z3617,(R Z7450 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4953 u27 27) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1838,(R Z5681 u109 109),Z1838,Z1838⟩,⟨(R (R Z2877 u103 103) u117 117),Z6740,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,⟨Z3837,Z7801,Z3837,Z3837⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5262,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),(R Z5848 u117 117),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120)⟩,⟨Z3119,Z6900,Z3119,Z3119⟩,(R (R (R Z4254 u27 27) u90 90) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29791 ok29791)
