import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s32979 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348502523928) (lf 90117) (lf 90117)) (node (lf 14966579351) (lf 1117002666804314136) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 126457528238132) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857656139946) (lf 936849886958714892) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 109960827576454) (lf 15704883211) (lf 109960827576454) (lf 109960827576454)) (node (lf 57727112224777) (lf 8264979100320919928860) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040845519) (lf 1053952276450312250) (lf 16040845519) (lf 16040845519)) (node (lf 3252619) (lf 747680007421476886) (lf 3252619) (lf 3252619))) (node (node (lf 9731940489) (lf 1008911878707740736) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 981886979388424232) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224275530) (lf 1035944476218802260) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244331) (lf 828753601907441700) (lf 3244331) (lf 3244331))) (node (node (lf 10330573015638421438472) (lf 1116978477548142616) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12550856863) (lf 128655746760768) (lf 12550856863) (lf 12550856863)) (node (lf 9445746397716005126304) (lf 7674584199774221926408) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211615))) (node (node (node (lf 1597573) (lf 954848888546885643) (lf 1597573) (lf 1597573)) (node (lf 864779649745649808) (lf 1035951066443415576) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127556839325832) (lf 1117019159478976564) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449747505) (lf 7305604288900155785236) (lf 7449747505) (lf 7449747505))) (node (node (lf 112710479126669) (lf 119852807651339) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 9150485866255372320796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1008921229322158224) (lf 9150593969139103825978) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3244301) (lf 720660608680460314) (lf 3244301) (lf 3244301))) (node (node (lf 10403094675) (lf 119860458373131) (lf 10403094675) (lf 10403094675)) (node (lf 1396180759362289702) (lf 119860458373160) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14832853205) (lf 9150593983432754987092) (lf 14832853205) (lf 14832853205)) (node (lf 3440955) (lf 891813892429758502) (lf 3440955) (lf 3440955))) (node (node (lf 8043618171440365453450) (lf 105564659515416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17248559265) (lf 1035944474071318612) (lf 17248559265) (lf 17248559265)) (node (lf 15571108004) (lf 101164197117960) (lf 15571108004) (lf 15571108004)) (lf 3359091))) (node (node (node (lf 1409392645) (lf 109960223064104) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 94568469397532) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478226456714) (lf 8486403093894271664182) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8121147447) (lf 828753600833699860) (lf 8121147447) (lf 8121147447))) (node (node (lf 385035) (lf 954863182198259723) (lf 385035) (lf 385035)) (node (lf 846771849111306380) (lf 11543150632) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 8043735284817523802176) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277079) (lf 7674611231267590848538) (lf 3277079) (lf 3277079))) (node (node (lf 46732801122309) (lf 1035947770123173978) (lf 46732801122309) (lf 46732801122309)) (node (lf 136352328261814) (lf 136355146301480) (lf 136352328261814) (lf 136352328261814)) (node (lf 1576312102422429726) (lf 5534689829625983565832) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3162439) (lf 936849889374634032) (lf 3162439) (lf 3162439))) (node (node (lf 86322065875085) (lf 126450682724376) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 981884780365135924) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 6124985642184786214924) (lf 131407277777095) (lf 131407277777095)) (lf 126452897726475))) (node (node (node (lf 1122439) (lf 102266124582919) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 1035913683047710748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 9150566945342316298294) (lf 7449747535) (lf 7449747535)) (node (lf 17181671612) (lf 81369766592532) (lf 17181671612) (lf 17181671612))) (node (node (lf 1695879) (lf 981886979388424203) (lf 1695879) (lf 1695879)) (node (lf 1433767) (lf 123151745187880) (lf 1433767) (lf 1433767)) (node (lf 122059885166742) (lf 128656552296520) (lf 122059885166742) (lf 122059885166742)) (node (lf 3178785) (lf 747685504979615776) (lf 3178785) (lf 3178785))) (node (node (lf 10256632915856606773254) (lf 1117019160754192486) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559227) (lf 981884785868357686) (lf 12953559227) (lf 12953559227)) (node (lf 53332689952801) (lf 828744803935240200) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391829) (lf 1044946176573243466) (lf 3391829) (lf 3391829))) (node (node (lf 8117414157133615890572) (lf 1008908577555300376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13893181639) (lf 954868679756480564) (lf 13893181639) (lf 13893181639)) (node (lf 66527500754985) (lf 828747003226963980) (lf 66527500754985) (lf 66527500754985)) (lf 109960223064088)))) (node (node (node (node (lf 155655) (lf 85771235426332) (lf 155655) (lf 155655)) (node (lf 35736342732825) (lf 126457528238104) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933166948361) (lf 1008922871206674484) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 5682272796012252938260) (lf 1957999) (lf 1957999))) (node (node (lf 352267) (lf 100059182432267) (lf 352267) (lf 352267)) (node (lf 10920940888539839889416) (lf 7822284264148849655836) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12396644407632502259728) (lf 1008918479200059450) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3482023) (lf 7674638250666331865110) (lf 3482023) (lf 3482023))) (node (node (lf 10805715081) (lf 1116998268757737483) (lf 10805715081) (lf 10805715081)) (node (lf 12550856883) (lf 954868679756480552) (lf 12550856883) (lf 12550856883)) (node (lf 121510733439179) (lf 1035947774753685594) (lf 121510733439179) (lf 121510733439179)) (node (lf 3391797) (lf 828759099465662500) (lf 3391797) (lf 3391797))) (node (node (lf 85231410240267290920763402) (lf 102258474024984) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1499311) (lf 981894681473007688) (lf 1499311) (lf 1499311)) (node (lf 6913024035) (lf 828753600028393480) (lf 6913024035) (lf 6913024035)) (lf 3408225))) (node (node (node (lf 1204363) (lf 1008892084880637963) (lf 1204363) (lf 1204363)) (node (lf 1008911880453079184) (lf 94568469299228) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1486230763019452426) (lf 7822257256844736544822) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 7047094321) (lf 6272613642368306118676) (lf 7047094321) (lf 7047094321))) (node (node (lf 112711552835717) (lf 126453166161972) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 8265096193911231774748) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586627) (lf 7822320312737077985344) (lf 6107586627) (lf 6107586627)) (node (lf 3211535) (lf 828753601236353050) (lf 3211535) (lf 3211535))) (node (node (lf 12013723795) (lf 136353133035531) (lf 12013723795) (lf 12013723795)) (node (lf 12416639155) (lf 136353133035560) (lf 12416639155) (lf 12416639155)) (node (lf 15101305037) (lf 8486511200076538052698) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 999900283486847014) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 119858310889496) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288670369) (lf 1035947772606201946) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616135) (lf 1044936277747367944) (lf 61029942616135) (lf 61029942616135)) (lf 3408249))) (node (node (node (lf 4630683653) (lf 116557561364520) (lf 4630683653) (lf 4630683653)) (node (lf 15235113123) (lf 981879287236476956) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082829) (lf 1008918478931623990) (lf 114912724082829) (lf 114912724082829)) (node (lf 206716307161192) (lf 7674593213570546450452) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 647215) (lf 1008906381149601846) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 116559775957032) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522401300) (lf 8265123235300205346880) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3424537) (lf 936849887898239002) (lf 3424537) (lf 3424537))) (node (node (lf 85771907383428) (lf 128657490919435) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 109962706092084) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 6124985639985762959368) (lf 1843423) (lf 1843423)) (node (lf 3293511) (lf 891809487940780080) (lf 3293511) (lf 3293511))) (node (node (lf 121506572230797) (lf 900819985864507416) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734143692867) (lf 1116992771199516724) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143526567) (lf 666609715228344332) (lf 131407143526567) (lf 131407143526567)) (lf 9060024344))) (node (node (node (lf 1122313) (lf 109962706608200) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 7084369465202851627036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 1117021362663129142) (lf 6375989319) (lf 6375989319)) (node (lf 1958111) (lf 8560226080294565445652) (lf 1958111) (lf 1958111))) (node (node (lf 7600842271574581133446) (lf 1035930175722176523) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416622121) (lf 837769590141796392) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426865737) (lf 8486457146985404858440) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326241) (lf 7305703374689027883040) (lf 3326241) (lf 3326241))) (node (node (lf 18143619768341) (lf 94568469200920) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559197) (lf 1116992774689718326) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457250336) (lf 6272586614173472079880) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3539285) (lf 1044957171689521246) (lf 3539285) (lf 3539285))) (node (node (lf 6375612447) (lf 900825483422728216) (lf 6375612447) (lf 6375612447)) (node (lf 8486430125394151096454) (lf 128655745876020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047028777) (lf 693631314334793740) (lf 7047028777) (lf 7047028777)) (lf 13691346968)))) (node (node (node (node (lf 286739) (lf 85771235524636) (lf 286739) (lf 286739)) (node (lf 87046200935750735069642768) (lf 1008922871206674456) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57730333745161) (lf 1008926169741606964) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943823) (lf 6493929535256949604372) (lf 16040943823) (lf 16040943823))) (node (node (lf 1400971) (lf 102263909990452) (lf 1400971) (lf 1400971)) (node (lf 1342097980609806346) (lf 1053947876390469660) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 123709085556937) (lf 8265096210403906191418) (lf 123709085556937) (lf 123709085556937)) (node (lf 3178761) (lf 891795195497594902) (lf 3178761) (lf 3178761))) (node (node (lf 14027071633) (lf 954873077803057163) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 112163608395816) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 1117015866581385312) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522869) (lf 1044936279626416164) (lf 3522869) (lf 3522869))) (node (node (lf 120407194837147) (lf 116553870016536) (lf 120407194837147) (lf 120407194837147)) (node (lf 21475369008) (lf 1117002670294368328) (lf 21475369008) (lf 21475369008)) (node (lf 1859747) (lf 747672310840082440) (lf 1859747) (lf 1859747)) (lf 3539297))) (node (node (node (lf 1597587) (lf 1116978477548142603) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 864776894657396764) (lf 2885984291) (lf 2885984291)) (node (lf 129206509478091) (lf 7822284278442500816950) (lf 129206509478091) (lf 129206509478091)) (node (lf 811091) (lf 7305631310497920057364) (lf 811091) (lf 811091))) (node (node (lf 7527046280383705464964) (lf 136348770959412) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 8265123215508996046876) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1053952276852965440) (lf 14295916739) (lf 14295916739)) (node (lf 3326223) (lf 747682206444732442) (lf 3326223) (lf 3326223))) (node (node (lf 7748434236364146507923) (lf 1035944471588290644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 128657088217128) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832738461) (lf 9150621008329054142554) (lf 14832738461) (lf 14832738461)) (node (lf 3473729) (lf 936839987327434790) (lf 3473729) (lf 3473729))) (node (node (lf 1279039888305635348) (lf 100059182432280) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1597507) (lf 1117015864433901664) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 7674737322161552801800) (lf 61029808136231) (lf 61029808136231)) (lf 3506553))) (node (node (node (lf 11074084997) (lf 126452897726504) (lf 11074084997) (lf 11074084997)) (node (lf 1315073083908046852) (lf 819740897712701468) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 114362968260748) (lf 8043735279319965663286) (lf 114362968260748) (lf 114362968260748)) (node (lf 17181909224) (lf 792714904183635988) (lf 17181909224) (lf 17181909224))) (node (node (lf 1302673) (lf 1035927979182309430) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 15704883240) (lf 7449468967) (lf 7449468967)) (node (lf 14765695124) (lf 1053965470992695360) (lf 14765695124) (lf 14765695124)) (node (lf 3195163) (lf 8191264180520473935898) (lf 3195163) (lf 3195163))) (node (node (lf 954848892909928580) (lf 1035951068658057312) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414162721943142426) (lf 123156845822004) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967070927) (lf 7305577260705321746440) (lf 14967070927) (lf 14967070927)) (node (lf 3195211) (lf 1044931877553242160) (lf 3195211) (lf 3195211))) (node (node (lf 121506840682637) (lf 1008906378532012056) (lf 121506840682637) (lf 121506840682637)) (node (lf 1459212463588810756) (lf 954865381221548084) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1071984270166999206) (lf 666609716570521612) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 9060122648))) (node (node (node (lf 79791760533807327459983364) (lf 116559775957003) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 8486322014807327686684) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448519) (lf 8043645209526441345082) (lf 14027448519) (lf 14027448519)) (node (lf 2105537) (lf 828750302432985110) (lf 2105537) (lf 2105537))) (node (node (lf 3288473613) (lf 900825487650652224) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 954863182198259752) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287234073) (lf 8486484168583169130568) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211559) (lf 936849888300892192) (lf 3211559) (lf 3211559))) (node (node (lf 48930482233367) (lf 864776894657298456) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953542831) (lf 981886984891613242) (lf 12953542831) (lf 12953542831)) (node (lf 141302345490641) (lf 828750301493461000) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277145) (lf 114355115524164) (lf 3277145) (lf 3277145))) (node (node (lf 10805829787) (lf 128655745875992) (lf 10805829787) (lf 10805829787)) (node (lf 57729259987013) (lf 981894675969933364) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 828750301761896460) (lf 136904835915977) (lf 136904835915977)) (lf 119855827861528)))) (node (node (node (node (lf 1106053) (lf 837755296490422283) (lf 1106053) (lf 1106053)) (node (lf 106113677893777) (lf 1008926169741606936) (lf 106113677893777) (lf 106113677893777)) (node (lf 128106595147913) (lf 1035951066443415604) (lf 128106595147913) (lf 128106595147913)) (node (lf 1076488969238724782) (lf 6125012668180596998164) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9887580933094851559428) (lf 13690634251) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 129205167038635) (lf 8043681221830785957916) (lf 129205167038635) (lf 129205167038635)) (node (lf 1008921229322191048) (lf 1053962172055109690) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3293449) (lf 828750302701420570) (lf 3293449) (lf 3293449))) (node (node (lf 1543675923) (lf 1035937874518523976) (lf 1543675923) (lf 1543675923)) (node (lf 1387137825643986964) (lf 1035937872303685672) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999920078253801626) (lf 8265123246295321624660) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3473719) (lf 7305703377987562766374) (lf 3473719) (lf 3473719))) (node (node (lf 120409073868947) (lf 15703801880) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559201) (lf 15705145516) (lf 12953559201) (lf 12953559201)) (node (lf 15772442819) (lf 7305703361494888349704) (lf 15772442819) (lf 15772442819)) (lf 3285391))) (node (node (node (lf 872488965) (lf 9328558120) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 1008892084880736284) (lf 11208532131) (lf 11208532131)) (node (lf 129207314800843) (lf 918844287360761910) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859763) (lf 6493992585651732906004) (lf 1859763) (lf 1859763))) (node (node (lf 253969) (lf 900819990092513334) (lf 253969) (lf 253969)) (node (lf 103915460010125) (lf 1053965468576776220) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728659) (lf 1008918479602712640) (lf 1728659) (lf 1728659)) (node (lf 3326229) (lf 828755800259641370) (lf 3326229) (lf 3326229))) (node (node (lf 29139004497941) (lf 1117009264881107028) (lf 29139004497941) (lf 29139004497941)) (node (lf 828762948696850582) (lf 1035951066443415592) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1576312652513886286) (lf 1117021365884354662) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3178821) (lf 1044926379995103270) (lf 3178821) (lf 3178821))) (node (node (lf 88521223397525) (lf 13690634264) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 864791188308672564) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118569510) (lf 5534689831825006821388) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3416479))) (node (node (node (lf 73735) (lf 11543150603) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 112160655441948) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 9150539923744552026166) (lf 1695823) (lf 1695823)) (node (lf 140754200363192) (lf 999900282278887444) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1433739) (lf 900822189384204346) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 109955995041832) (lf 16040468655) (lf 16040468655)) (node (lf 14899888326) (lf 954875284611039304) (lf 14899888326) (lf 14899888326)) (node (lf 3391773) (lf 738678305724858400) (lf 3391773) (lf 3391773))) (node (node (lf 84022336846697872777953286) (lf 1117015860944044043) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824091) (lf 837769597792239670) (lf 12550824091) (lf 12550824091)) (node (lf 1826975) (lf 5903633718300100444168) (lf 1826975) (lf 1826975)) (node (lf 3211601) (lf 936857586492899398) (lf 3211601) (lf 3211601))) (node (node (lf 8117288054694580748428) (lf 900822184887795736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736542807803314182) (lf 128655343173684) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 6272568601973985820684) (lf 1908841) (lf 1908841)) (lf 100064886702104))) (node (node (node (lf 110510650499205) (lf 123156845821963) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727649128487) (lf 7379535384781250838556) (lf 57727649128487) (lf 57727649128487)) (node (lf 14966972619) (lf 7822320309438543102010) (lf 14966972619) (lf 14966972619)) (node (lf 3162371) (lf 6493992586751244533782) (lf 3162371) (lf 3162371))) (node (node (lf 5435957257) (lf 954868679756480523) (lf 5435957257) (lf 5435957257)) (node (lf 97318457409680) (lf 128655074705448) (lf 97318457409680) (lf 97318457409680)) (node (lf 12691900403601361141784) (lf 9150593976835685220424) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3326247) (lf 891800693055733792) (lf 3326247) (lf 3326247))) (node (node (lf 48929945329673) (lf 981870486713761816) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581239) (lf 900825490133680192) (lf 1581239) (lf 1581239)) (node (lf 141302345375905) (lf 6125057697579801018376) (lf 141302345375905) (lf 141302345375905)) (lf 3440987)) (node (node (lf 10671579287) (lf 981894675969933336) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 1117002666804314164) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962027) (lf 720652912099065868) (lf 131407411962027) (lf 131407411962027)) (lf 123154362794008))))) (node (node (node (node (node (lf 155653) (lf 136347495104523) (lf 155653) (lf 155653)) (node (lf 1826975) (lf 116561923440664) (lf 1826975) (lf 1826975)) (node (lf 57729796874309) (lf 15705145396) (lf 57729796874309) (lf 57729796874309)) (node (lf 130857655943338) (lf 101164465717260) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1138699) (lf 15704883339) (lf 1138699) (lf 1138699)) (node (lf 57727649128457) (lf 1053944577855537180) (lf 57727649128457) (lf 57727649128457)) (node (lf 1712209) (lf 9150485882748046737466) (lf 1712209) (lf 1712209)) (node (lf 3260675) (lf 7453250300183650320406) (lf 3260675) (lf 3260675))) (node (node (lf 10805715085) (lf 1008911876090232843) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 1008908577555300392) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275482) (lf 128657089200212) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326251) (lf 7305658340891777351716) (lf 3326251) (lf 3326251))) (node (node (lf 1269787) (lf 11543052312) (lf 1269787) (lf 1269787)) (node (lf 1532087) (lf 1116998272247857216) (lf 1532087) (lf 1532087)) (node (lf 1153045214564843680) (lf 738665111585325064) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3277151))) (node (node (node (lf 1204359) (lf 954848892238331932) (lf 1204359) (lf 1204359)) (node (lf 1008894837821505680) (lf 128657893621784) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1044949476249747592) (lf 136355146301492) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 860241) (lf 693635712381304852) (lf 860241) (lf 860241))) (node (node (lf 112711552868493) (lf 119856096297012) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695816810634) (lf 128656551936028) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1008921229187940496) (lf 9150620990736868098106) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3260685) (lf 7453223280784909303834) (lf 3260685) (lf 3260685))) (node (node (lf 12013707411) (lf 126457528238091) (lf 12013707411) (lf 12013707411)) (node (lf 1396180759362289686) (lf 123158993305640) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14832853197) (lf 1053968770869805140) (lf 14832853197) (lf 14832853197)) (node (lf 3473723) (lf 909828290939273254) (lf 3473723) (lf 3473723))) (node (node (lf 8043618172539877081226) (lf 109962706092056) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557171377) (lf 128657088938068) (lf 106115557171377) (lf 106115557171377)) (node (lf 1851556) (lf 891813890416492552) (lf 1851556) (lf 1851556)) (lf 3391859))) (node (node (node (lf 2483134469) (lf 109960491499560) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 819749700650844188) (lf 12013854883) (lf 12013854883)) (node (lf 8634058123378647646346) (lf 1053952276181876790) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986798647) (lf 747678906567671828) (lf 7986798647) (lf 7986798647))) (node (node (lf 385031) (lf 954863185889493046) (lf 385031) (lf 385031)) (node (lf 846773498580074636) (lf 100067101294632) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1531272257522516036) (lf 8265096213702441074752) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293463) (lf 765696604954247194) (lf 3293463) (lf 3293463))) (node (node (lf 83418980732527781374738436) (lf 1035947767908483083) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16644513974) (lf 100067101294644) (lf 16644513974) (lf 16644513974)) (node (lf 15101321435) (lf 5682263782215928414216) (lf 15101321435) (lf 15101321435)) (node (lf 3211591) (lf 101166881636400) (lf 3211591) (lf 3211591))) (node (node (lf 103914386186389) (lf 15703900184) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161633475) (lf 1008906378532012084) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 6272559594774731063308) (lf 131407277777063) (lf 131407277777063)) (lf 85770966892568))) (node (node (node (lf 1237127) (lf 102266124582923) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 128653329858588) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 8486511180285328752694) (lf 5302214727) (lf 5302214727)) (node (lf 17248936159) (lf 7674737328758622568468) (lf 17248936159) (lf 17248936159))) (node (node (lf 1433759) (lf 981886982677020730) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 126450682724392) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332425) (lf 1117004871196672072) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211553) (lf 8560036935707285307424) (lf 3211553) (lf 3211553))) (node (node (lf 12282159251) (lf 136355146301451) (lf 12282159251) (lf 12282159251)) (node (lf 12685107373) (lf 1008906383632629814) (lf 12685107373) (lf 12685107373)) (node (lf 53332287299617) (lf 675614716802023432) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424597) (lf 114361558040656) (lf 3424597) (lf 3424597))) (node (node (lf 1302559) (lf 1035930175722176536) (lf 1302559) (lf 1302559)) (node (lf 15503794375) (lf 981890277923356724) (lf 15503794375) (lf 15503794375)) (node (lf 57731273269289) (lf 693631312992616460) (lf 57731273269289) (lf 57731273269289)) (lf 109960491499544)))) (node (node (node (node (lf 155659) (lf 94568469200907) (lf 155659) (lf 155659)) (node (lf 53328528777241) (lf 15705145368) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729259970569) (lf 1035944469373550644) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927727) (lf 5903633724897170210836) (lf 7449927727) (lf 7449927727))) (node (node (lf 614411) (lf 100064886702132) (lf 614411) (lf 614411)) (node (lf 10920940892388331913224) (lf 8043645193033766928412) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 114912858317001) (lf 128656552181818) (lf 114912858317001) (lf 114912858317001)) (node (lf 3514795) (lf 792716003695263766) (lf 3514795) (lf 3514795))) (node (node (lf 11879456905) (lf 112163608395783) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 981890277923356712) (lf 12282388643) (lf 12282388643)) (node (lf 121510733373595) (lf 128657491853402) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424565) (lf 7305703376888051138596) (lf 3424565) (lf 3424565))) (node (node (lf 85232590831888008332066826) (lf 105557411561496) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1499295) (lf 1008916279237279816) (lf 1499295) (lf 1499295)) (node (lf 1892579) (lf 747672309497905160) (lf 1892579) (lf 1892579)) (lf 3440993))) (node (node (node (lf 1335435) (lf 1035913683047514123) (lf 1335435) (lf 1335435)) (node (lf 1008911880453062800) (lf 85765396955164) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1486237360290619402) (lf 8043618185729653817398) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1657385142991847472) (lf 6493974571253223391252) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 112711552966797) (lf 15704580148) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511147) (lf 8486457122796149047324) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107586579) (lf 8043681241621995257920) (lf 6107586579) (lf 6107586579)) (node (lf 3244303) (lf 747682205102555162) (lf 3244303) (lf 3244303))) (node (node (lf 14161207443) (lf 981901273039798283) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 981901273039798312) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101304989) (lf 1053965472737525850) (lf 15101304989) (lf 15101304989)) (node (lf 3375425) (lf 1044936279760633894) (lf 3375425) (lf 3375425))) (node (node (lf 15944730714125) (lf 123156845821976) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197695665) (lf 128657491591258) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029942616103) (lf 891787497708224520) (lf 61029942616103) (lf 61029942616103)) (lf 3424633))) (node (node (node (lf 4630814725) (lf 123151745089543) (lf 4630814725) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 1035922482765021212) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121509793849485) (lf 1035940076695896118) (lf 121509793849485) (lf 121509793849485)) (node (lf 206716307161176) (lf 747678907909849108) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81605370723245044590002182) (lf 1008906378532012043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 119858310889512) (lf 7449485359) (lf 7449485359)) (node (lf 14765695186) (lf 8486484164185122619456) (lf 14765695186) (lf 14765695186)) (node (lf 3490073) (lf 101165405241370) (lf 3490073) (lf 3490073))) (node (node (lf 954848892909928580) (lf 128657491320922) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 172627285393450) (lf 13691617332) (lf 172627285393450) (lf 172627285393450)) (node (lf 15101321375) (lf 6493920521460625080328) (lf 15101321375) (lf 15101321375)) (node (lf 3342663) (lf 96762929381424) (lf 3342663) (lf 3342663))) (node (node (lf 88521223348365) (lf 112162400288792) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953868501719538221060) (lf 864793387331960884) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 127008828350631) (lf 7305577262904345001996) (lf 127008828350631) (lf 127008828350631)) (lf 11542921227))) (node (node (node (lf 40134926016521) (lf 109962706092043) (lf 40134926016521) (lf 40134926016521)) (node (lf 1035927981061849222) (lf 7379517370382741323804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731143) (lf 7379562422871689527354) (lf 7449731143) (lf 7449731143)) (node (lf 17181819102) (lf 6272586621870053474326) (lf 17181819102) (lf 17181819102))) (node (node (lf 1187857) (lf 128655343173643) (lf 1187857) (lf 1187857)) (node (lf 4362477615) (lf 864791188308672552) (lf 4362477615) (lf 4362477615)) (node (lf 48933972287513) (lf 1053958874459701320) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195173) (lf 7674638256163890004000) (lf 3195173) (lf 3195173))) (node (node (lf 13745439023113) (lf 85765396856856) (lf 13745439023113) (lf 13745439023113)) (node (lf 12684992669) (lf 900822191598796858) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401054597152) (lf 6051252706886319079432) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178841) (lf 1071984267011932264) (lf 3178841) (lf 3178841))) (node (node (lf 2080595991) (lf 954868679756480536) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 1116998268757737524) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 8781343810401557757964) (lf 66527500509225) (lf 66527500509225)) (lf 116557292929048)))) (node (node (node (node (lf 548883) (lf 819740897712504843) (lf 548883) (lf 548883)) (node (lf 87046201075363972919787536) (lf 1035944469373550616) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99135754527527676485877768) (lf 1035947767908483124) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943791) (lf 828744804740546580) (lf 16040943791) (lf 16040943791))) (node (node (lf 1663115) (lf 105557411659787) (lf 1663115) (lf 1663115)) (node (lf 102816082665643) (lf 9150449837458353291292) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724066449) (lf 8486457139288823463994) (lf 114912724066449) (lf 114912724066449)) (node (lf 3211529) (lf 936831191771381782) (lf 3211529) (lf 3211529))) (node (node (lf 14027202705) (lf 1008916274136809479) (lf 14027202705) (lf 14027202705)) (node (lf 837769598262853778) (lf 954873077803057192) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120410684874907) (lf 128658297159782) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359031) (lf 828755801064947750) (lf 3359031) (lf 3359031))) (node (node (lf 102814874558611) (lf 119852807553048) (lf 102814874558611) (lf 102814874558611)) (node (lf 21475368992) (lf 116561924161620) (lf 21475368992) (lf 21475368992)) (node (lf 15772475619) (lf 8560036922513145774088) (lf 15772475619) (lf 15772475619)) (lf 3359079))) (node (node (node (lf 1597603) (lf 1116978478823964700) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 900805692213231644) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 8043645207327418089526) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 720657310145576980) (lf 679987) (lf 679987))) (node (node (lf 7527046286980976582794) (lf 837769590141796363) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915728511141) (lf 8486484144393913319452) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916691) (lf 9150485886046581620800) (lf 14295916691) (lf 14295916691)) (node (lf 3178773) (lf 8560036932408750424090) (lf 3178773) (lf 3178773))) (node (node (lf 1220629) (lf 1035944469373550603) (lf 1220629) (lf 1220629)) (node (lf 12282388647) (lf 1008926169741606952) (lf 12282388647) (lf 12282388647)) (node (lf 8265136760400524181660) (lf 1117021365079048282) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3506497) (lf 91265371242534) (lf 3506497) (lf 3506497))) (node (node (lf 1279039888305635340) (lf 102258474123288) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4765294659) (lf 1117019162968784998) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 891787498916200456) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539321))) (node (node (node (lf 10000375941) (lf 126453166161960) (lf 10000375941) (lf 10000375941)) (node (lf 11611185315) (lf 837755296490618908) (lf 11611185315) (lf 11611185315)) (node (lf 990906280989769868) (lf 8265096208204882935862) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140754200363192) (lf 909828289731313684) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1433745) (lf 128655074705419) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 136350985551912) (lf 11879702699) (lf 11879702699)) (node (lf 14967005383) (lf 9150593972437638709312) (lf 14967005383) (lf 14967005383)) (node (lf 3244315) (lf 6125057710773940551712) (lf 3244315) (lf 3244315))) (node (node (lf 116558702747780) (lf 1035951066443415563) (lf 116558702747780) (lf 116558702747780)) (node (lf 12685107371) (lf 126455380754484) (lf 12685107371) (lf 12685107371)) (node (lf 1827035) (lf 7674512142180183867400) (lf 1827035) (lf 1827035)) (node (lf 3244363) (lf 108863999754308) (lf 3244363) (lf 3244363))) (node (node (lf 103914386137229) (lf 128655074705432) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 981886979388424244) (lf 1630279) (lf 1630279)) (node (lf 1044962122311188646) (lf 8191020978444014092300) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3489857547))) (node (node (node (lf 79791760605864921497911300) (lf 116559776407636) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 1053942378832248860) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966989007) (lf 8265006138411358617658) (lf 14966989007) (lf 14966989007)) (node (lf 17249018081) (lf 7674566193072293806102) (lf 17249018081) (lf 17249018081))) (node (node (lf 5435957261) (lf 900825487919087680) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 981884780365135912) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769369) (lf 9150566955237920948296) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227943) (lf 101165807894560) (lf 3227943) (lf 3227943))) (node (node (lf 48929945346057) (lf 900805692213133336) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953542815) (lf 1008908582655885370) (lf 12953542815) (lf 12953542815)) (node (lf 123710025113761) (lf 7674566185375712411656) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342681) (lf 936857580050448454) (lf 3342681) (lf 3342681))) (node (node (lf 10805829783) (lf 1116998268757737496) (lf 10805829783) (lf 10805829783)) (node (lf 40136939708425) (lf 1008916274136809524) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016073) (lf 720652910756888588) (lf 16712016073) (lf 16712016073)) (lf 119852807421963)))) (node (node (node (node (lf 1138821) (lf 837755301926486044) (lf 1138821) (lf 1138821)) (node (lf 123705863938193) (lf 1035947767908483096) (lf 123705863938193) (lf 123705863938193)) (node (lf 128107132035209) (lf 128657893621812) (lf 128107132035209) (lf 128107132035209)) (node (lf 909361) (lf 6272586620770541846548) (lf 909361) (lf 909361))) (node (node (lf 1206973497100812292) (lf 116557292929076) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 129205167055019) (lf 8265042150715703230492) (lf 129205167055019) (lf 129205167055019)) (node (lf 8265082710607389065360) (lf 9150566947541339553850) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3326217) (lf 720660607338283034) (lf 3326217) (lf 3326217))) (node (node (lf 1812111379) (lf 1117002668079775816) (lf 1812111379) (lf 1812111379)) (node (lf 169328347742228) (lf 128656282812456) (lf 169328347742228) (lf 169328347742228)) (node (lf 990912328639266970) (lf 9150566961834990714964) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522871) (lf 792724799788285990) (lf 3522871) (lf 3522871))) (node (node (lf 6862900449933387776138) (lf 136347495235608) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526449) (lf 136353133461624) (lf 12953526449) (lf 12953526449)) (node (lf 15772442787) (lf 7674638242969750470664) (lf 15772442787) (lf 15772442787)) (lf 3309935))) (node (node (node (lf 1409359877) (lf 100059182333963) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 1035913683047612444) (lf 11476967587) (lf 11476967587)) (node (lf 129207314768067) (lf 7822320307239519846454) (lf 129207314768067) (lf 129207314768067)) (node (lf 1728691) (lf 7674584206371291693076) (lf 1728691) (lf 1728691))) (node (node (lf 385041) (lf 900819990360948790) (lf 385041) (lf 385041)) (node (lf 846773498580123812) (lf 9150593952646429409308) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698569923) (lf 1035940077366984768) (lf 14698569923) (lf 14698569923)) (node (lf 3162391) (lf 765696603612069914) (lf 3162391) (lf 3162391))) (node (node (lf 46731190542357) (lf 1117009263874179083) (lf 46731190542357) (lf 46731190542357)) (node (lf 136902151184567) (lf 128657893621800) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913153249393756454942) (lf 5460866824533992112136) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195205) (lf 1044936280029069354) (lf 3195205) (lf 3195205))) (node (node (lf 88521223397517) (lf 116553870114840) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570617411) (lf 900819985864507444) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777123) (lf 5682263784414951669772) (lf 131407277777123) (lf 131407277777123)) (lf 3383707))) (node (node (node (lf 188423) (lf 11543863348) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 954848888547082268) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465227) (lf 8265123229802647207990) (lf 5436465227) (lf 5436465227)) (node (lf 2105565) (lf 1044936278552674324) (lf 2105565) (lf 2105565))) (node (node (lf 1695883) (lf 112162668757003) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 13690634280) (lf 11745452199) (lf 11745452199)) (node (lf 14899888278) (lf 981896882375311432) (lf 14899888278) (lf 14899888278)) (node (lf 3440925) (lf 6494001599448057430048) (lf 3440925) (lf 3440925))) (node (node (lf 10256524826167014998022) (lf 128658296324107) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550758555) (lf 900819992575541302) (lf 12550758555) (lf 12550758555)) (node (lf 1843297) (lf 6051207670890045292552) (lf 1843297) (lf 1843297)) (node (lf 3244369) (lf 1044943977549987910) (lf 3244369) (lf 3244369))) (node (node (lf 8117414157133615939732) (lf 112162668757016) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736546106405347334) (lf 1116994970222805044) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8121032807) (lf 6493929530858903093260) (lf 8121032807) (lf 8121032807)) (lf 102263641554968))) (node (node (node (lf 79174032212100) (lf 123156846174304) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727112241161) (lf 918836589034422300) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714443) (lf 8043681238323460374586) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 738672808166719510) (lf 3187075) (lf 3187075))) (node (node (lf 3288604689) (lf 954868683447631936) (lf 3288604689) (lf 3288604689)) (node (lf 105564995960976) (lf 1116992771199516712) (lf 105564995960976) (lf 105564995960976)) (node (lf 12691900407449987383320) (lf 1117021363871088712) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3457321) (lf 936836689329520672) (lf 3457321) (lf 3457321))) (node (node (lf 48930482233353) (lf 1008892084880637976) (lf 48930482233353) (lf 48930482233353)) (node (lf 1581231) (lf 112163072344128) (lf 1581231) (lf 1581231)) (node (lf 1153045214564942032) (lf 6493992579054663139336) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490139)) (node (node (lf 1302683) (lf 1008916274136809496) (lf 1302683) (lf 1302683)) (node (lf 57730333745223) (lf 116561923440692) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407411765419) (lf 828753600296828940) (lf 131407411765419) (lf 131407411765419)) (lf 126452897726488))))) (node (node (node (node (node (lf 286725) (lf 136348770959384) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 119860458373144) (lf 1318945) (lf 1318945)) (node (lf 44535120437257) (lf 136353133035572) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207784521898) (lf 1044936278015803404) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 106507) (lf 136350985551883) (lf 106507) (lf 106507)) (node (lf 10920940892388331929636) (lf 9150422815860589019164) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6510223439) (lf 954875283671515194) (lf 6510223439) (lf 6510223439)) (node (lf 3318163) (lf 792716002353086486) (lf 3318163) (lf 3318163))) (node (node (lf 11879456909) (lf 1035933474257109003) (lf 11879456909) (lf 11879456909)) (node (lf 3557187619) (lf 1116994970222805032) (lf 3557187619) (lf 3557187619)) (node (lf 1558297154224209946) (lf 1117009269511618644) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244337) (lf 747687704002871332) (lf 3244337) (lf 3244337))) (node (node (lf 50031738724379) (lf 3489988632) (lf 50031738724379) (lf 50031738724379)) (node (lf 1532079) (lf 112163609215048) (lf 1532079) (lf 1532079)) (node (lf 1153045214430625952) (lf 8560027915313891016712) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3318163))) (node (node (node (lf 1335431) (lf 981870486713761803) (lf 1335431) (lf 1335431)) (node (lf 1008911880453079196) (lf 1117015860944044056) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127557309112456) (lf 7379535399074901999670) (lf 127557309112456) (lf 127557309112456)) (node (lf 860209) (lf 6051252713483388846100) (lf 860209) (lf 860209))) (node (node (lf 95118293049477) (lf 123154631229492) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633913990596238000266) (lf 1117004868243882012) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1728595) (lf 1117021362931564602) (lf 1728595) (lf 1728595)) (node (lf 3326221) (lf 6272640667264605274138) (lf 3326221) (lf 3326221))) (node (node (lf 14161191059) (lf 15705145355) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 126457528238120) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853149) (lf 9150621005030519259220) (lf 14832853149) (lf 14832853149)) (node (lf 3506491) (lf 936849888703545382) (lf 3506491) (lf 3506491))) (node (node (lf 1286173) (lf 13691617304) (lf 1286173) (lf 1286173)) (node (lf 106115557171361) (lf 1117009267364134996) (lf 106115557171361) (lf 106115557171361)) (node (lf 1900708) (lf 936849886690279432) (lf 1900708) (lf 1900708)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 13691346984) (lf 4630618117) (lf 4630618117)) (node (lf 15235080355) (lf 112161730035740) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478159274122) (lf 9150485880549023481910) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2039929) (lf 7305658332095684329492) (lf 2039929) (lf 2039929))) (node (node (lf 385055) (lf 981884780365135883) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 109962706092072) (lf 1433647) (lf 1433647)) (node (lf 1531272257522515988) (lf 1053958873922830400) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326231) (lf 8191120065332397817882) (lf 3326231) (lf 3326231))) (node (node (lf 117108525670547) (lf 1035947770391609434) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261814) (lf 102266124582964) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321435) (lf 5903624711100845686792) (lf 15101321435) (lf 15101321435)) (node (lf 3227975) (lf 999900284157935664) (lf 3227975) (lf 3227975))) (node (node (lf 121506572230805) (lf 136347495333912) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235375299) (lf 1035927976698888244) (lf 15235375299) (lf 15235375299)) (node (lf 128108608413863) (lf 6493920523659648335884) (lf 128108608413863) (lf 128108608413863)) (lf 85763786211339))) (node (node (node (lf 1368199) (lf 102266125246522) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 1116978477548339228) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989323) (lf 9150593966940080570422) (lf 6375989323) (lf 6375989323)) (node (lf 2105583) (lf 891794095985967124) (lf 2105583) (lf 2105583))) (node (node (lf 1695903) (lf 1008908580172857402) (lf 1695903) (lf 1695903)) (node (lf 1958063) (lf 15703900200) (lf 1958063) (lf 1958063)) (node (lf 66526963769429) (lf 8043735289215570313288) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244321) (lf 828759099197227040) (lf 3244321) (lf 3244321))) (node (node (lf 12282224791) (lf 136355146457208) (lf 12282224791) (lf 12282224791)) (node (lf 12685107357) (lf 1035927981396901942) (lf 12685107357) (lf 12685107357)) (node (lf 1585320401457315920) (lf 5903651732698609958920) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473749) (lf 1044949475108126800) (lf 3473749) (lf 3473749))) (node (node (lf 2214846491) (lf 128655343173656) (lf 2214846491) (lf 2214846491)) (node (lf 15503777987) (lf 1008911876090232884) (lf 15503777987) (lf 15503777987)) (node (lf 8121032777) (lf 7305604284502109274124) (lf 8121032777) (lf 8121032777)) (lf 13691314200)))) (node (node (node (node (lf 286731) (lf 85770967089180) (lf 286731) (lf 286731)) (node (lf 53330676293661) (lf 136353133035544) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852041) (lf 128657088217140) (lf 48933703852041) (lf 48933703852041)) (node (lf 1648378493358686254) (lf 6051207677487115059220) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1155211) (lf 102263641554996) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 8265006121918684200988) (lf 1400875) (lf 1400875)) (node (lf 123709085573325) (lf 1117004870257147962) (lf 123709085573325) (lf 123709085573325)) (node (lf 3547567) (lf 101165136805910) (lf 3547567) (lf 3547567))) (node (node (lf 14026940553) (lf 112163608944712) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 1008911876090232872) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 1117012568046501978) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473717) (lf 792723700276658212) (lf 3473717) (lf 3473717))) (node (node (lf 85232590957989897410068490) (lf 109955994943512) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864793395251757214) (lf 1035937877001551944) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1925347) (lf 7305658325498614562824) (lf 1925347) (lf 1925347)) (lf 3490145))) (node (node (node (lf 1597579) (lf 128653329661963) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 819740897712603164) (lf 1335331) (lf 1335331)) (node (lf 12175256455500754599946) (lf 8264979114614571089974) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974931) (lf 828750302298767380) (lf 974931) (lf 974931))) (node (node (lf 6346382602072256233604) (lf 15704612916) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 1053958871506911260) (lf 97318390292621) (lf 97318390292621)) (node (lf 1745107) (lf 8265042170506912530496) (lf 1745107) (lf 1745107)) (node (lf 3260687) (lf 7453232287984164061210) (lf 3260687) (lf 3260687))) (node (node (lf 12013756563) (lf 1008922873824018516) (lf 12013756563) (lf 12013756563)) (node (lf 12416639143) (lf 1008922871206674472) (lf 12416639143) (lf 12416639143)) (node (lf 14832804045) (lf 9150593986731289870426) (lf 14832804045) (lf 14832804045)) (node (lf 3408193) (lf 1071957877524906022) (lf 3408193) (lf 3408193))) (node (node (lf 18143888187405) (lf 15704883224) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197630113) (lf 1117012565899018330) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273252903) (lf 936823494653018120) (lf 57731273252903) (lf 57731273252903)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 123154362794024) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 128654404452380) (lf 1351717) (lf 1351717)) (node (lf 121510062301325) (lf 128656552149046) (lf 121510062301325) (lf 121510062301325)) (node (lf 206716307046488) (lf 8191102047635353419796) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1187979) (lf 1008906381418037302) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 123156845821992) (lf 3154468903) (lf 3154468903)) (node (lf 14295908500) (lf 1053962172457762880) (lf 14295908500) (lf 14295908500)) (node (lf 3522841) (lf 1044936278955327514) (lf 3522841) (lf 3522841))) (node (node (lf 116558702747794) (lf 1117012562409111563) (lf 116558702747794) (lf 116558702747794)) (node (lf 172627285393434) (lf 116559775957044) (lf 172627285393434) (lf 172627285393434)) (node (lf 15101321423) (lf 828743704423596040) (lf 15101321423) (lf 15101321423)) (node (lf 3408201) (lf 891809489148756016) (lf 3408201) (lf 3408201))) (node (node (lf 103914654638229) (lf 954863182198259736) (lf 103914654638229) (lf 103914654638229)) (node (lf 1459205866317692932) (lf 900822184887795764) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407143297191) (lf 7453151215494289850380) (lf 131407143297191) (lf 131407143297191)) (lf 11543863320))) (node (node (node (lf 40134926082057) (lf 13691617291) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981531652230) (lf 7822239228152575868956) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449862223) (lf 918839889582620730) (lf 7449862223) (lf 7449862223)) (node (lf 2105593) (lf 6125039690877872898070) (lf 2105593) (lf 2105593))) (node (node (lf 1140957193) (lf 128655343837242) (lf 1140957193) (lf 1140957193)) (node (lf 4362477609) (lf 900819985864507432) (lf 4362477609) (lf 4362477609)) (node (lf 66526426865689) (lf 9150539933640156676168) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227941) (lf 792721501253402656) (lf 3227941) (lf 3227941))) (node (node (lf 48929945346069) (lf 819740897712504856) (lf 48929945346069) (lf 48929945346069)) (node (lf 864795044787617948) (lf 112162669690938) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123710025212113) (lf 6125039683181291503624) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211609) (lf 936857579513495620) (lf 3211609) (lf 3211609))) (node (node (lf 6375596059) (lf 981890277923356696) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 112163608395828) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016103) (lf 6272613637970259607564) (lf 16712016103) (lf 16712016103)) (lf 116553869885451)))) (node (node (node (node (lf 548899) (lf 819740903416971292) (lf 548899) (lf 548899)) (node (lf 123705863954589) (lf 128657088217112) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107132035271) (lf 128657490919476) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911055) (lf 675621313871790100) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 105562444922932) (lf 1155085) (lf 1155085)) (node (lf 129204361732267) (lf 918844285615931420) (lf 129204361732267) (lf 129204361732267)) (node (lf 123709085556881) (lf 9150539925943575281722) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227913) (lf 1044917583902081046) (lf 3227913) (lf 3227913))) (node (node (lf 7674638256168252833928) (lf 1008916276754251848) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 169328347856932) (lf 981894675969933352) (lf 169328347856932) (lf 169328347856932)) (node (lf 999920078253867210) (lf 1117019165116268646) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408183) (lf 7453250308979743342630) (lf 3408183) (lf 3408183))) (node (node (lf 120407060603027) (lf 123151745089560) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926222913568) (lf 119860459044954) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007363) (lf 828759097586614280) (lf 15504007363) (lf 15504007363)) (lf 3457383))) (node (node (node (lf 7158066364012550996100) (lf 11543052299) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3422871587) (lf 954848888546983964) (lf 3422871587) (lf 3422871587)) (node (lf 129206375243971) (lf 8486367065097252634678) (lf 129206375243971) (lf 129206375243971)) (node (lf 1666396739890462770) (lf 8560009907512451268628) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 139275) (lf 837769595577647158) (lf 139275) (lf 139275)) (node (lf 97318390243469) (lf 9150566931048665137180) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794259) (lf 954875284074168384) (lf 1794259) (lf 1794259)) (node (lf 3195157) (lf 8781397861293667696666) (lf 3195157) (lf 3195157))) (node (node (lf 46731190509587) (lf 128657088217099) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282388631) (lf 1035947767908483112) (lf 12282388631) (lf 12282388631)) (node (lf 1826911) (lf 9150621011627589025888) (lf 1826911) (lf 1826911)) (node (lf 3522881) (lf 891803991590617126) (lf 3522881) (lf 3522881))) (node (node (lf 1279038238836817932) (lf 105557411659800) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033730115) (lf 136355146727544) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 936823495189987336) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 15704612904) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 864776894657495068) (lf 11611185285) (lf 11611185285)) (node (lf 120960038027404) (lf 8486457137089800208438) (lf 120960038027404) (lf 120960038027404)) (node (lf 17181909176) (lf 936849887495585812) (lf 17181909176) (lf 17181909176))) (node (node (lf 1695889) (lf 1116992771199516683) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 102258474123304) (lf 11879702695) (lf 11879702695)) (node (lf 14161600663) (lf 9150620994035402981440) (lf 14161600663) (lf 14161600663)) (node (lf 3326235) (lf 6493992592248802672672) (lf 3326235) (lf 3326235))) (node (node (lf 1237015) (lf 128657893621771) (lf 1237015) (lf 1237015)) (node (lf 12685107355) (lf 15704883252) (lf 12685107355) (lf 12685107355)) (node (lf 14967070927) (lf 666607517547266056) (lf 14967070927) (lf 14967070927)) (node (lf 3342667) (lf 114361557975108) (lf 3342667) (lf 3342667))) (node (node (lf 121506572181645) (lf 1116992771199516696) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027628456416746422278) (lf 1008908577555300404) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1071984270166769830) (lf 8559955859918876213260) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 9328558104))) (node (node (node (lf 79791760605869319544422404) (lf 119858310889483) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 9150404801462079504412) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040730831) (lf 9150449853951027707962) (lf 16040730831) (lf 16040730831)) (node (lf 17249018049) (lf 720658409657204758) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214731785) (lf 112163071459339) (lf 2214731785) (lf 2214731785)) (node (lf 864788446912544912) (lf 1008906378532012072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426767385) (lf 8486511190180933402696) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260711) (lf 1044936279357980704) (lf 3260711) (lf 3260711))) (node (node (lf 18143619751945) (lf 112160655245336) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581243) (lf 1035930180420157498) (lf 1581243) (lf 1581243)) (node (lf 141302345490593) (lf 720650713075810312) (lf 141302345490593) (lf 141302345490593)) (lf 3359067)) (node (node (lf 1319071) (lf 112163608395800) (lf 1319071) (lf 1319071)) (node (lf 48933703852103) (lf 1035937872303685684) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355080093896) (lf 7305631306099873546252) (lf 136355080093896) (lf 136355080093896)) (lf 119856096296984)))) (node (node (node (node (lf 1204357) (lf 864776894657298443) (lf 1204357) (lf 1204357)) (node (lf 123708011454621) (lf 128657490919448) (lf 123708011454621) (lf 123708011454621)) (node (lf 127557309112518) (lf 1117015860944044084) (lf 127557309112518) (lf 127557309112518)) (node (lf 7449944145) (lf 828747003763834900) (lf 7449944145) (lf 7449944145))) (node (node (lf 1206980094371930122) (lf 116553870114827) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 129205167022243) (lf 8486403079600620503068) (lf 129205167022243) (lf 129205167022243)) (node (lf 941365585509941392) (lf 8486511182484352008250) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3178765) (lf 7305631313796454940698) (lf 3178765) (lf 3178765))) (node (node (lf 1812127763) (lf 116561923440651) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 1117002666804314152) (lf 1499191) (lf 1499191)) (node (lf 999919527894007962) (lf 8486511196778003169364) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3359035) (lf 8560081975002093977638) (lf 3359035) (lf 3359035))) (node (node (lf 8043492070650799079562) (lf 11543150616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526433) (lf 981901278542774356) (lf 12953526433) (lf 12953526433)) (node (lf 15638225061) (lf 792708307113869320) (lf 15638225061) (lf 15638225061)) (lf 3457393))) (node (node (node (lf 2483101701) (lf 102258474024971) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 128653329760284) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 8043681236124437119030) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15168323762) (lf 738671708655091732) (lf 15168323762) (lf 15168323762))) (node (node (lf 647185) (lf 112162400288779) (lf 647185) (lf 647185)) (node (lf 792728653582860428) (lf 9150620974244193681436) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 128656552230976) (lf 14698569875) (lf 14698569875)) (node (lf 3211543) (lf 7305676349792728727578) (lf 3211543) (lf 3211543))) (node (node (lf 46732801155093) (lf 1008926169741606923) (lf 46732801155093) (lf 46732801155093)) (node (lf 12886417590) (lf 128658296324136) (lf 12886417590) (lf 12886417590)) (node (lf 12913153249393756454942) (lf 5682227753418909384712) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227973) (lf 8560199070791429079082) (lf 3227973) (lf 3227973))) (node (node (lf 103914654638235) (lf 119852807651352) (lf 103914654638235) (lf 103914654638235)) (node (lf 13624729795) (lf 112162400288820) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643271) (lf 5903624713299868942348) (lf 128108608643271) (lf 128108608643271)) (lf 85771235328007))) (node (node (node (lf 319495) (lf 100067101294603) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 981870486713958428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465223) (lf 8486484158687564480566) (lf 5436465223) (lf 5436465223)) (node (lf 2105533) (lf 891794094777991188) (lf 2105533) (lf 2105533))) (node (node (lf 1302663) (lf 954865381221548043) (lf 1302663) (lf 1302663)) (node (lf 1433771) (lf 116553870114856) (lf 1433771) (lf 1433771)) (node (lf 14094483606) (lf 1008918480139583560) (lf 14094483606) (lf 14094483606)) (node (lf 3490077) (lf 828753601639006240) (lf 3490077) (lf 3490077))) (node (node (lf 10256632912558071889926) (lf 128658296627302) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 102816351084699) (lf 112162401255478) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018385) (lf 6124994647185017716744) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260753) (lf 1071965575314260038) (lf 3260753) (lf 3260753))) (node (node (lf 8117414157133615939724) (lf 954865381221548056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736546106338197510) (lf 900825483422728244) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274537) (lf 6125012663782550487052) (lf 7047274537) (lf 7047274537)) (lf 102258473893899))) (node (node (node (lf 900799099506311300) (lf 126455380754443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786647049) (lf 7822257242551085383708) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 8265042167208377647162) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 6494001593950499291158) (lf 3195139) (lf 3195139))) (node (node (lf 5436088337) (lf 981890277923356683) (lf 5436088337) (lf 5436088337)) (node (lf 105564995944592) (lf 900822184887795752) (lf 105564995944592) (lf 105564995944592)) (node (lf 1794139) (lf 981901280690258004) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 1044923081460219936) (lf 3162411) (lf 3162411))) (node (node (lf 10330573015638421454868) (lf 1035913683047514136) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1581215) (lf 954868685662224448) (lf 1581215) (lf 1581215)) (node (lf 1013431976714698912) (lf 828752500516749320) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3539291)) (node (node (lf 14966579355) (lf 1035937872303685656) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964745) (lf 119860458373172) (lf 48933166964745) (lf 48933166964745)) (node (lf 129207851638955) (lf 828755799320117260) (lf 129207851638955) (lf 129207851638955)) (lf 126450682494987))))) (node (node (node (node (node (lf 548869) (lf 85764591550475) (lf 548869) (lf 548869)) (node (lf 35736342749213) (lf 123158993305624) (lf 35736342749213) (lf 35736342749213)) (node (lf 57730333745221) (lf 981901273039798324) (lf 57730333745221) (lf 57730333745221)) (node (lf 1071985919098699946) (lf 909804096448970764) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 221195) (lf 136350985707640) (lf 221195) (lf 221195)) (node (lf 89464347790445215167578120) (lf 7379562406379015110684) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 6510223433) (lf 981896881435787322) (lf 6510223433) (lf 6510223433)) (node (lf 3449251) (lf 7305703369191469744150) (lf 3449251) (lf 3449251))) (node (node (lf 14026940557) (lf 1116998269764829248) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 900825483422728232) (lf 3959873587) (lf 3959873587)) (node (lf 1558295504352788506) (lf 1008926176989413466) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375413) (lf 8560036937906308562980) (lf 3375413) (lf 3375413))) (node (node (lf 50031738740763) (lf 100059182333976) (lf 50031738740763) (lf 50031738740763)) (node (lf 1532063) (lf 954873083708735560) (lf 1532063) (lf 1532063)) (node (lf 1859683) (lf 6494001586253917896712) (lf 1859683) (lf 1859683)) (lf 3342687))) (node (node (node (lf 1597575) (lf 981870490002604060) (lf 1597575) (lf 1597575)) (node (lf 8265006124671624773776) (lf 136355146301464) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1663051) (lf 918836590779252790) (lf 1663051) (lf 1663051)) (node (lf 663601) (lf 6125039689778361270292) (lf 663601) (lf 663601))) (node (node (lf 112710479093893) (lf 126450682724363) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633913991695749628042) (lf 8043735265026314502172) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6107603027) (lf 918844288031850560) (lf 6107603027) (lf 6107603027)) (node (lf 3162383) (lf 6494001596149522546714) (lf 3162383) (lf 3162383))) (node (node (lf 10403111059) (lf 15705145483) (lf 10403111059) (lf 10403111059)) (node (lf 1396180759362191382) (lf 15705145384) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 15101305045) (lf 1117021364676395092) (lf 15101305045) (lf 15101305045)) (node (lf 3522875) (lf 101166210547750) (lf 3522875) (lf 3522875))) (node (node (lf 18143888236565) (lf 116559775957016) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115557105825) (lf 1008926174841929818) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 101164197281800) (lf 1892455) (lf 1892455)) (lf 3375481))) (node (node (node (lf 2483200005) (lf 116557292929064) (lf 2483200005) (lf 2483200005)) (node (lf 12013887651) (lf 954857689472204828) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301387) (lf 981896881167351862) (lf 121510062301387) (lf 121510062301387)) (node (lf 1693419988264484952) (lf 7453232284685629177876) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 647199) (lf 981884783653765174) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 13691617320) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 9150539929242110165056) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3408153) (lf 7453277323980437848090) (lf 3408153) (lf 3408153))) (node (node (lf 117108525670533) (lf 128657491288154) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644571321) (lf 105564659515444) (lf 16644571321) (lf 16644571321)) (node (lf 15101321423) (lf 6051198663690790535176) (lf 15101321423) (lf 15101321423)) (node (lf 3260743) (lf 1044936280431722544) (lf 3260743) (lf 3260743))) (node (node (lf 103914386186381) (lf 837769590141796376) (lf 103914386186381) (lf 103914386186381)) (node (lf 1017928978064261315) (lf 128655074705460) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 131407143526599) (lf 828743704692031500) (lf 131407143526599) (lf 131407143526599)) (lf 85771235328024))) (node (node (node (lf 1630343) (lf 105564659515403) (lf 1630343) (lf 1630343)) (node (lf 819750800901554310) (lf 6863008536317934354460) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731147) (lf 9150620988537844842550) (lf 7449731147) (lf 7449731147)) (node (lf 2105567) (lf 936830092259754004) (lf 2105567) (lf 2105567))) (node (node (lf 1695919) (lf 1008908580441292858) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 136347495333928) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 8265096218100487585864) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277089) (lf 792721499911225376) (lf 3277089) (lf 3277089))) (node (node (lf 819742003734659206) (lf 85764591550488) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 128655075672118) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315872) (lf 6125012661583527231496) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490133) (lf 127555697705048) (lf 3490133) (lf 3490133))) (node (node (lf 2214846487) (lf 1116994970222805016) (lf 2214846487) (lf 2214846487)) (node (lf 15503843527) (lf 1035933474257109044) (lf 15503843527) (lf 15503843527)) (node (lf 8121032745) (lf 7453178237092054122508) (lf 8121032745) (lf 8121032745)) (lf 13690404875)))) (node (node (node (node (lf 548875) (lf 85765396856843) (lf 548875) (lf 548875)) (node (lf 53330676293657) (lf 981901273039798296) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874249) (lf 1117009263874179124) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943847) (lf 6124994653782087483412) (lf 16040943847) (lf 16040943847))) (node (node (lf 1269899) (lf 102258474123275) (lf 1269899) (lf 1269899)) (node (lf 10994520702000933650442) (lf 8486367050803601473564) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 123709085573321) (lf 8043735281518988918842) (lf 123709085573321) (lf 123709085573321)) (node (lf 3383707) (lf 1044936278686892054) (lf 3383707) (lf 3383707))) (node (node (lf 11879587985) (lf 954873081225707592) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 1035933474257109032) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 1035951073288568928) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506485) (lf 8560081973902582349860) (lf 3506485) (lf 3506485))) (node (node (lf 102815008792731) (lf 13690535960) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581121) (lf 128656283631688) (lf 1581121) (lf 1581121)) (node (lf 1859779) (lf 7674593206973476683784) (lf 1859779) (lf 1859779)) (lf 3514795))) (node (node (node (lf 1335443) (lf 1116978478555529244) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 837755296490520604) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 7379562420672666271798) (lf 120410416455883) (lf 120410416455883)) (node (lf 974899) (lf 720657308803399700) (lf 974899) (lf 974899))) (node (node (lf 7526974222789667537028) (lf 136347495333899) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460059301) (lf 9150539909450900865052) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698586323) (lf 8486403099391829803072) (lf 14698586323) (lf 14698586323)) (node (lf 3293455) (lf 7674593216869081333786) (lf 3293455) (lf 3293455))) (node (node (lf 14161240211) (lf 1008922874092453972) (lf 14161240211) (lf 14161240211)) (node (lf 12416639127) (lf 1035944469373550632) (lf 12416639127) (lf 12416639127)) (node (lf 14832803997) (lf 1053968771272458330) (lf 14832803997) (lf 14832803997)) (node (lf 3440961) (lf 891803990382641190) (lf 3440961) (lf 3440961))) (node (node (lf 10477894764999764770828) (lf 136350985551896) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9445602263833815416992) (lf 128657894244448) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 65428391780423) (lf 74772696825864) (lf 65428391780423) (lf 65428391780423)) (lf 3473785))) (node (node (node (lf 10000343173) (lf 123151745089547) (lf 10000343173) (lf 10000343173)) (node (lf 10773132748219717271556) (lf 1116987276057837596) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 120960239378634) (lf 1117004869988712502) (lf 120960239378634) (lf 120960239378634)) (node (lf 141303956185273) (lf 7674638249566820237332) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187975) (lf 1035927976698888203) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 126455380754472) (lf 7449468971) (lf 7449468971)) (node (lf 120960574963860) (lf 9150566950839874437184) (lf 120960574963860) (lf 120960574963860)) (node (lf 3162395) (lf 909811793030365210) (lf 3162395) (lf 3162395))) (node (node (lf 116558232961156) (lf 1117012563684425818) (lf 116558232961156) (lf 116558232961156)) (node (lf 172627285327898) (lf 119858310889524) (lf 172627285327898) (lf 172627285327898)) (node (lf 15101321375) (lf 666607516205088776) (lf 15101321375) (lf 15101321375)) (node (lf 3162443) (lf 936845485422542896) (lf 3162443) (lf 3162443))) (node (node (lf 103914654638221) (lf 981884780365135896) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953868501719538221060) (lf 112162668757044) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1071984270166999238) (lf 7674512144379207122956) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3489857543))) (node (node (node (lf 79790579942186610048679940) (lf 13691617419) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 8043600157037493141532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027448523) (lf 7822284280641524072506) (lf 14027448523) (lf 14027448523)) (node (lf 2105569) (lf 6493974572352735019030) (lf 2105569) (lf 2105569))) (node (node (lf 2214731789) (lf 1116994970222805003) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681310224) (lf 112162400288808) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526963769417) (lf 8265123239698251857992) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162407) (lf 8560081971703559094304) (lf 3162407) (lf 3162407))) (node (node (lf 18143619768329) (lf 837755296490422296) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953542839) (lf 954865387127341114) (lf 12953542839) (lf 12953542839)) (node (lf 123710025212065) (lf 6493974564656153624584) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227993) (lf 108857557303364) (lf 3227993) (lf 3227993))) (node (node (lf 6375596055) (lf 1008911876090232856) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 954873077803057204) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257865) (lf 6493974566855176880140) (lf 15638257865) (lf 15638257865)) (lf 116557561364504)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755301658050588) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 1117009263874179096) (lf 123708011454623) (lf 123708011454623)) (node (lf 114912455614601) (lf 1117012562409111604) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911023) (lf 5903651739295679725588) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887580933094851559428) (lf 109960491499572) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 129204227498147) (lf 7822320292945868685340) (lf 129204227498147) (lf 129204227498147)) (node (lf 123709085524113) (lf 8265123232001670463546) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260681) (lf 6272613645666841002010) (lf 3260681) (lf 3260681))) (node (node (lf 1204243) (lf 1008916274136809483) (lf 1204243) (lf 1204243)) (node (lf 169328347856916) (lf 1008916274136809512) (lf 169328347856916) (lf 169328347856916)) (node (lf 999920078253867162) (lf 136355146989688) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3424567) (lf 828759099599880230) (lf 3424567) (lf 3424567))) (node (node (lf 120409073885339) (lf 126450682626072) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559225) (lf 123158993928288) (lf 12953559225) (lf 12953559225)) (node (lf 15504007331) (lf 792708305771692040) (lf 15504007331) (lf 15504007331)) (lf 3539303))) (node (node (node (lf 1089541) (lf 9060122664) (lf 1089541) (lf 1089541)) (node (lf 6644097059) (lf 981870486713860124) (lf 6644097059) (lf 6644097059)) (node (lf 129207314784459) (lf 1053947878135300150) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859795) (lf 6125057704176870785044) (lf 1859795) (lf 1859795))) (node (node (lf 139271) (lf 864791188308672523) (lf 139271) (lf 139271)) (node (lf 103915728511117) (lf 8486511165991677591580) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728707) (lf 981896881838440512) (lf 1728707) (lf 1728707)) (node (lf 3227925) (lf 6494019610548032061466) (lf 3227925) (lf 3227925))) (node (node (lf 46732801122323) (lf 128657088667732) (lf 46732801122323) (lf 46732801122323)) (node (lf 100617327796375) (lf 1117012562409111592) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034719) (lf 1117021365481701472) (lf 53332690034719) (lf 53332690034719)) (node (lf 3547567) (lf 936839987864404006) (lf 3547567) (lf 3547567))) (node (node (lf 1279039888305586188) (lf 109955995041816) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 6644342851) (lf 837769590141796404) (lf 6644342851) (lf 6644342851)) (node (lf 108203214755541699262988326) (lf 1044909887320686600) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 136348502523944) (lf 11074183301) (lf 11074183301)) (node (lf 94569074278532) (lf 900805692213329948) (lf 94569074278532) (lf 94569074278532)) (node (lf 120960239378572) (lf 1053958873251741750) (lf 120960239378572) (lf 120960239378572)) (node (lf 16712007864) (lf 101165002588180) (lf 16712007864) (lf 16712007864))) (node (node (lf 1302667) (lf 864793387331960843) (lf 1302667) (lf 1302667)) (node (lf 1450159) (lf 105557411659816) (lf 1450159) (lf 1450159)) (node (lf 14966907031) (lf 1117021363334217792) (lf 14966907031) (lf 14966907031)) (node (lf 3375389) (lf 828752502127362080) (lf 3375389) (lf 3375389))) (node (node (lf 30238650343447) (lf 1117015861950873696) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824107) (lf 136350985551924) (lf 12550824107) (lf 12550824107)) (node (lf 1827023) (lf 8559955857719852957704) (lf 1827023) (lf 1827023)) (node (lf 3178833) (lf 127555697705028) (lf 3178833) (lf 3178833))) (node (node (lf 6936696433977169445004) (lf 864793387331960856) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217785703672605851654) (lf 1035930175722176564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071983720075411622) (lf 8781316788803793485836) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 100064618266648))) (node (node (node (lf 79791760605869320014209030) (lf 119858311290970) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786663433) (lf 7084387479601361141788) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198023) (lf 918844287629197370) (lf 13893198023) (lf 13893198023)) (node (lf 17248821441) (lf 8560009908611962896406) (lf 17248821441) (lf 17248821441))) (node (node (lf 3288473609) (lf 954868683179196480) (lf 3288473609) (lf 3288473609)) (node (lf 105564995961004) (lf 1035927976698888232) (lf 105564995961004) (lf 105564995961004)) (node (lf 12691792317210304249880) (lf 1053965471529566280) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3309863) (lf 1071957877122252832) (lf 3309863) (lf 3309863))) (node (node (lf 48930482233365) (lf 954848888546885656) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953510063) (lf 1116994973712973882) (lf 12953510063) (lf 12953510063)) (node (lf 123709890896033) (lf 8560009900915381501960) (lf 123709890896033) (lf 123709890896033)) (lf 3391835)) (node (node (lf 14966595743) (lf 954873077803057176) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874311) (lf 128656282812468) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407411962059) (lf 7453205258689818394636) (lf 131407411962059) (lf 131407411962059)) (lf 123151744958471)))) (node (node (node (node (lf 1335429) (lf 954848891969896476) (lf 1335429) (lf 1335429)) (node (lf 123708011454609) (lf 1117012562409111576) (lf 123708011454609) (lf 123708011454609)) (node (lf 114362699792520) (lf 128658296324148) (lf 114362699792520) (lf 114362699792520)) (node (lf 7449944113) (lf 693635711039127572) (lf 7449944113) (lf 7449944113))) (node (node (lf 95118293082253) (lf 116557561364532) (lf 95118293082253) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 1053952274437046300) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1008921229322190992) (lf 1053965470590042170) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195149) (lf 7453205266386399789082) (lf 3195149) (lf 3195149))) (node (node (lf 10134659219) (lf 116561923891284) (lf 10134659219) (lf 10134659219)) (node (lf 1396146124410372118) (lf 116561923440680) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15101305051) (lf 1053965472334872660) (lf 15101305051) (lf 15101305051)) (node (lf 3391803) (lf 101166210383910) (lf 3391803) (lf 3391803))) (node (node (lf 8043618172539944263818) (lf 102266124582936) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953460897) (lf 1008922876307046484) (lf 12953460897) (lf 12953460897)) (node (lf 1900770) (lf 8560081958509419560968) (lf 1900770) (lf 1900770)) (lf 3482023))) (node (node (node (lf 4630585349) (lf 105562176487464) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 1116978477548240924) (lf 15235063971) (lf 15235063971)) (node (lf 8634004080183119200394) (lf 8265042165009354391606) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147495) (lf 6494001592850987663380) (lf 8121147495) (lf 8121147495))) (node (node (lf 253963) (lf 954863185621057590) (lf 253963) (lf 253963)) (node (lf 846773498580123788) (lf 1117021360918298652) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1744981) (lf 1117004870659801152) (lf 1744981) (lf 1744981)) (node (lf 3227927) (lf 7453250302382673575962) (lf 3227927) (lf 3227927))) (node (node (lf 46732801187861) (lf 1008926172627337306) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261814) (lf 1117019159478976552) (lf 136352328261814) (lf 136352328261814)) (node (lf 1576312652513787934) (lf 5903588682303826657288) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3342661) (lf 8781587021274110623786) (lf 3342661) (lf 3342661))) (node (node (lf 121506840682651) (lf 123151745187864) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161600707) (lf 954863182198259764) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643239) (lf 6051198665889813790732) (lf 128108608643239) (lf 128108608643239)) (lf 9060024331))) (node (node (node (lf 581639) (lf 100067101990966) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 1008892084880834588) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 1053962171786674230) (lf 6376005711) (lf 6376005711)) (node (lf 1810621) (lf 936830091722784788) (lf 1810621) (lf 1810621))) (node (node (lf 1433735) (lf 954865384912748602) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 119852807651368) (lf 16040452267) (lf 16040452267)) (node (lf 14899789974) (lf 1035940077903855688) (lf 14899789974) (lf 14899789974)) (node (lf 3522845) (lf 7674593220167616217120) (lf 3522845) (lf 3522845))) (node (node (lf 10256632915856673923078) (lf 1117019159478976523) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 846779546229620890) (lf 954863188104085558) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690018337) (lf 6493929528659879837704) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342673) (lf 111063023157322) (lf 3342673) (lf 3342673))) (node (node (lf 8117414155484147122316) (lf 981886979388424216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13490512067) (lf 112163071459380) (lf 13490512067) (lf 13490512067)) (node (lf 66527500755017) (lf 6272586616372495335436) (lf 66527500755017) (lf 66527500755017)) (lf 102263909990424))) (node (node (node (lf 109960357789828) (lf 126455381057638) (lf 109960357789828) (lf 109960357789828)) (node (lf 57727649128485) (lf 8043618171436002656284) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714439) (lf 8486403096093294919738) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 828753600967917590) (lf 3227907) (lf 3227907))) (node (node (lf 5436219409) (lf 981890281211904064) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 954865381221548072) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 1008922878454530132) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 6494001601647080685604) (lf 3195179) (lf 3195179))) (node (node (lf 10330573011789929414664) (lf 128653329661976) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12550856879) (lf 981890283426496576) (lf 12550856879) (lf 12550856879)) (node (lf 1153045214564941984) (lf 7305649318299359805448) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162463)) (node (node (lf 1302679) (lf 128656282812440) (lf 1302679) (lf 1302679)) (node (lf 57729259986953) (lf 123158993305652) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857656139978) (lf 7453250294686092181516) (lf 130857656139978) (lf 130857656139978)) (lf 15704612888))))))
set_option maxRecDepth 524288 in
private def p32979 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x158c82186a6a1df041417d50ed811e07f486d50eb80ca07cc1988166a1d30b5417c50e783e603a2356c3e309b9032e06586ad0f321e0c29d50e580c2014403e50e38d5a032a83cc45b20f143860288fb4a1bf106403e50dd822611c407450db8226436623980e8a1af059c00e901ea1ab0b6417d50d38e821a42868c6d10e85433e1dc842ca0530b3481450cd82264322865c7430ea31edc3a850c981220b4c074444181261102863c10f044511160498444a18b019416a80e8a187101424450c1a0fe084a85fc0d501ce0be285ec039013542e607b846321711aae06586ab20fa01ca358c6b10195056e02c816f02b542ee83e875aa1730a0c1ff868180b21a0285bc6a7019540b6816825e8f471ee43d18634a0c70164139803d00dd40e60b780f504ee0b2434c46f780b200fc20580708d33016434c87850dee0974008800520711a6602c86990d86418a85ac05902de057a859c0d101c60bea822c0170196411433e50498122412239ec7a50e7942c611d82bea15f047c840474b8e521d2a856c39b05f542ae0e58fd0a153015415890a78476095a354c6a901953e8e06584891f461a9a852d0950729428e08282f4a0a308e4828409780b203b404b8071214341f4350477780ca1dda147c089051d427e142909d8df61eba38fc7b90e3d423e082908ea137043c17d50998ebe1ca4352509785aa0bea836c08d020a0ad483650958f561cba849d0911386303409d8a62a123424409c813d1559424650a813f12fd423e15a82f8a11b0b54133508b8e1a1bee3cf86faa02f034406e807a8f3b129c27690168d171a2c3b3477785aa1e72395c7b90eed1c7638e87bb0e5642261768390a00f401c38e47ab8f5a1eaa357c6af01951d863dc8760a10f0c0c18b468f87221a3c38e508586060c52812c10320491ad635a87b70d25420e23a80e88d0b0404342508180c607fc1978166a0ef0c0c83b46fd8f6a1bf2379c7a50de541fe372907d8f4a1a5283dc05b02b5416602d9058a0f303fc0655077862a41d67ff834ca0e71eec38e5071862a41be80786488d3f1edc34f506d80aa02b2833c08900ba08cc83382910de21bfe3db86fea0af017483346ef83ca06a406580990d4e1ed434e4685811a0134056467b8dde1bdc33d86850d221d2482b47458d56032a340c0cb0d4e1aac33d86810d221d1482bd05700e541ae3d28744a0d31bdc3c28748a0cf08cc12f506587720f72831c06f00060562830c0511f5d01ee027807aa0bf024c82ec46f01d1416e82d80ca8d7f1e9435f505b8d5a1b040ac505981961aac34086bf02c1415e00383d6a04b02340e590248d771ed435d503f80b640fa82ac05b007a03d40b7905380de409e06590270d2141461708065065a099a81ad0350ddd413e0f58158a09b1ed437746d18f6e1b42825c09105ba412611d82a68e831ed43a0504781961aac340874507a941163db86a8a08719ec820c6e10421067e047819ea07f047481ec0cb0d561a0435f815aa077047c0b3503982b201bc81bc6bb206b1ed434850338dc640c63db86b4a05702448154fbf81263efa817c6850ded40b637b80cb0d0a1aba815c2dd0545068e04781a2a05308cc12e41a3824e068a813c7b50d4d409602980aca0470194170879d8472099a03fc06100fd1a26344879ca04300840198256a03f042403d501d811e068a80dc3d309b93f8e27784870bca3f8a38dc52d09951a36346871a9fff3ffc38e42438486091431e50198be2194280bc4c50ece192c345c68b0f6140561058566a027028422b5011830a06c27f8cff10e39403e3d487098f721c22343c7ab0d0e1cbc1c8500d8cea0cec32a500b9f8200d2347c68f0e5540261078392a00f1a3c3958392a00b0e4c19190038e561c4e3dd8712a00308341c9470b8e160e4c343872e9fff1eec3834ffd8602096c1904ffb8db61d8e3d687628eeb1dd43dd86d69ff304b431e46cb8d161b2a7fbc77b0f1e1c927fac7bb0ee93fce3ba8ff18f761e9a7f7c21d0b093fb636d8feb8f5a1c2a7f4c3690cc13f9e16e829e8957129c25583cb002e1ce43da86789fcb148c21b844e9fc7191c2b284a38f561eb43c54499893203542514fe1847a08ec1af4fdf86be024411d82dd05413f7611d82af053d3f6e26b84d302613f66030810b00f53f5e29381f504453f5609181489f430ef47d04fd3812611dc1de84449fa3047c0a44fcf86c60d7a7e6c6711f970d9c3304fc981aa03941114fc78e8e1b063cc86c09f8b0fa42de863c9f87036c07080349f8308f411f863c9f7f11e42224fbd821207cc1104fbb890203a27dcc63709b5196633a86589f6f04240f982229f6b04247d9c06100f51dfe3da877e9f63047c0a5422b8a52115a112c22b01a2089263acb8306c631d27d7c061083601f27d6c5731f5711cc2504fa980c2042c03e4fa7821e0ea417d4fa589121d047d1c7b50ead3e86049847708793e7e2bc85770cc115c62b8856d0cc13e760fb8221044619dc2b786609f3311c47cc4f9b80c211c420b83e89f33105c2504f978c8213cc3254f958a623e4e1b586609f230da47c7c5310cc13e36120829e9f1714a43304f898b9a3de27c3c125025e076a7c2c48f092e03a27c1c12f03393e062f584ef0c993dfe320864a9efb12c425980349ef70c1c1a54f7984820b6c1374f7784b60a127bac4871a21) (ReplayFast.packedGroup 6 0x16028f2d1dd12a6477c043808b23a2141c49984a50995477e043808b0a3e149c8f251dd810e022c8ef91dd0e4a1dec8f451dda3be47744158531124547768ef80870116477448291d50dae3fd48f4c9230a4614b48f2c94323a224ca8efd1e511d2477c4158087011221f47e688a7120a0c0c8ea835123cf41cc36b51e58cc20d8c43e51e3853218028f0c77b0a09477e330836b10f947760438089069e0dd447451db91d2229c8ecc30306a1475e11d82a0a3ab021c042820d0365474e23d8618a3a3129c28351cf80ba1d24835902f0e8a003412f51cd811a040c07451cb8626472600e8256a38f148c28d51638222458a8e2c3d72387434c03951c183ee044486c51bf80b61e947e38160a37b00fc07b8283081601ca8ddc5930bfd46e629581e0a36f00fc1f983d7236b434c03851b3809a02ba8d8c12703b115462a884b50a2946be0fc81270335160e2878f828afb160c32d857ca35b12b47e051ab83f2059a8d4c4b50a3e150c28a51a781e6011404d51a58336067c0978514a34707cc1cf8228a343044c17c519f9f821e3a34ac59b0d2946762e3863ca33714bc3305199892201f28cbc6730cc146562a4857a86570cac8c9c3c1077e18f28c8c2d70736461a1d6c1d123220e9e1d683a70cc146460e78f9f05f60bf407380ab093d463e23883e8a31b053c29781dca317129c28051898d46026281ac22f20c640d412e518782260bea8c2c45f0e9d460e03181ff01d1460616b90eea2ff15cc114517d874619828bdc039080a41528bcc20102cd45de8018390a2eb0e6c1c65173803a3eca820c6bb208145c62c6859ea2df0b6417c50e780c6439a8b6c41700f945ae0718220a2d314a42275055a0aa01c28b3c39f22cb0b5c84d51638ae6089a8b0c52d0cc1457e16b82fa86e70dcc07450db85ae080c86d515d84063eea879c23121e5456e2c98604a2b312b438d51578ac612228aac3b307a943e60ff806321f1454e10880990d3e1b8a8a8c3350c793eee1728fbaa29f1634302514d8d6e1a828a5c6cf031545262ce863ca28f0c0c1a54e0782ee381a8a2c31d07193ebe0868faea28714b426751418d2244fe35d910ca27b0c54384872d072144ee2b18210a2730ae433041d5820e075422680aea26f1d3c35886910e9601cc89ac00707a944ce12f91318df21d2c1ec512f8982050a896cfe104ad44ae0d28150a253072c11051278466413437e825d051e0c74892c3490719448e3b8853ea24340d4814511fa0fa01ca88ec0511f65446e1c6911985ca19aa88bc3b307ad44567cf8226a2273e7c1145111873a0cf2887c1ff0e0944360f5811d20f543ce8798290a2171d5c24451098d8241ea827c6bb209d441e092863ca20b0d241c7838ca2071af4880c69f013543fe0888222a1bf07b43a750dd80de40dc82750cf8cda1952861c66f0a9219aa85ec06f21731a4435d907aa16f0424834c04f1f65419e20c90e4a0cb12b426550558d261a7c04c50398dea1b040b0502d823e43f27ebd06907ad3f1608e81608ddf017481644ab81de1bba254c4a909551eee0338fc48f73022c85c467b80be19ea3dbc1e720a91ed607c90c28f5b022c86747a588ca419204bc085012d1e862978fd68f3f019c86f479b80ce43720adc1e702b51e660f390388f2b021485e4793859a419a3c7c05704ad01ce02c807280df0164037407580b201d2038c05900e101de02c80768313021c0c4425d80ba097204dc08501350a4604482908317021c0c5418d810e06321ecc05f07b10f5e02f83d68853022c21443d580be0f521eec05f07b90f6e02f83da84c30174130425f80ba097a0b0c05b02c1057602d815c82bf016c0af415980b60562215c08b085502660428098813b021404e442d811610b203dc06300f51c5e3d687168d931eb436446d98f721b6233fc7a50cfd1dbe3d2876e8d6f1e9435b474f8f6a42da33cc7b50cf11cde3da874e8e6b1cdc39a47278e6e1c9a388c7370e211b7e39b86de8d9b1cdc366478d8f1e1e323bdc78f0ef51d9e3c787668dbb1e3c36e47878f3e1e5231ac7bb0c691e163dd87928e531ca43c347738e521dca3afc7290ebd1cfe394873e8f071e143cd47718f321e0a39dc7990ee11b9e3cc86e68cfb1edc33e46eb8f6e1cea341c7b70dd518d63d08634802f1a0c00b467f8cfe005a33ec67d002d19e633c8016a0530174814504f823a016c82750fd80ae0522846c06521193f9e0488fe69fab015c7ea4fdd81223f727ccc10d1f313eb60888fac887b024c21e40b1811a02c27c4c0651f11099e0328266887f024c21f44438126110a137c06504dd09ae032826a84d30194134426d80ca09b2153c091054d0a7e048829e8543024415042a381220a8a7c6c0911f190a9604882a487d3019c1f4416780c6059a040c061010102be04680ae815b023405640b3811a02ca03ec06100f93e0e0478f82833b023c0ce419b811e066a0d0c08f03413ea60288fa8a0c304348304f7980ca3de287dc66f0cc143e61729082a03f018c80f50f782f6084281dc1f30e0b018c81d46958b3200d2177c6950f4a1c1417750f5a1222f620ecc06303e6059a0ebc1d90cbe075a879c6ed0e01435e03181f321ad407e026901ea1e301340808fb2a0f3008c01883e88eab1ca43aa504380a23f62367c7b50d9d1bb63d286ed04a11a9e07d808b20f2)) (q (ReplayFast.packedGroup 6 0x1f34183887309da04f418b870f0e221d9c3d984c51f2e129c93b48c3811a024415f48b5860204e418b489f86020c5a356c4ad0d5921ee29384d090ef190431f88d090931ea4413c7092109208e3d987e88fdf024c04785450a311fa62f386488fb319d43f78369231a08743ec87e910b60ea41b4809124091fa61b4918d043a0ea433a919b011a00a400d8091011e053c0ef85310a4a0afc43b83010fd21f7c46f88e7102304f418b928510111fa640887e910f520468438873027a1f323f4c8110fd204f448f48118fd21c3c3b388731013139c3fac4a709891f6604680290036023c45a87d91116233418187f5062e1c3c3b3919b029e230c0ef84e70a4a131425388c68feb02340478133027a077c29788c28fdf1fbc014801b0292256a3f7c029003605240668fb324fe023404787ef0fea22d43ec88151116230c18183170e1e1b743b3880910224a3404984a7118e46a494588cc9023205406b80cd0126081411181b1030a46a44634809873a38223f7c80910221f5409f87ee902304ec09c889e90131f1c408813d10451fd63fa80290036052406c802b04ce49fc06b80cd1046202483a8222901321243f780cd00363ecc046808f1c12238c0b8816f1aa91fd6014801b029203640158267019a3ecc93f87f510361f1c4088809060e0c5c383870f0e261d9c1ce88e31c5635040b884c5094e49844134e2b860e05bc0bd83230c5a1312471ce271a8a09dc1cd8e2a8feb00a400d8149019a3ecc93f87f50fbe224418083170e1e1d9c937839d012602340478e092352238c253928d898a05c40b98d44a4df1f7c06b80cd11ce088c94547f58052006c0a480cd1f6649fc06b808d011e49843fa9075044638249378185251624fa937c08f1a8605cc9374e099c1236e40d48e0aa0eb49fc33a80db005a19448618549073a137c2be85c1082a0fa23fac3070faa1fd418b818520e94a2e273820b1c654a262629287862e4a163888768a31b0234014801b011e46340eb5283a29e2592940c08d01220b0293fc0d70052059a93ec2fb057916ee2dd863ca4f70afc06c80cd05f549e62c5863c924f024c048914f124d4986049808f24c149de0498877235221ea939c64124e549d638f8714a4df0234047926f1c4549ce191864b24e31a343d9526f9d4206b46f4526d8a9215fa935c4a108a549a601c90a180e242843ca50058c820c1c802468b8d161312933c13f1121499632f83aea4c719d432a4df9835637e2930c4b50aa61472701ce571d9606ac701525f85b60904134525d85aa496292dc247049218f292cc23904d1495e089849ea4ab10fc222852323b9494e0b9815ea4a3157429f524f820a0ab4058524d83f60d6c0cd524b821e49260fa80e8a48f0ea417b5245821e490e0fb80e8a4830b4c154923f84760a7a91ec1f505ae0e7c1c6523b894e140a917c063245d48e691380e9011e0d7a919c34503ea48ca8dad1b507a948de6e881731b7148ce9198228a46b13ec3b9869aa46719cc918c33d0ca948be03384dea45b11fc33551c38222040c6e7432788ba0fe48e183da863f0c7c3178326a457015c0a7522985ae0e32897c049225d489e04882dd01d148961198290a44718047e9522185c2099a90fc4c109ed073e0e786608d6b102426086b500e1487609683590aa6407290dc119023a36ea35ac6b502854866096901ca42f1cb41c9503d80b640f290ac66f0cd5484e179836701460afa908c2c704620a42907c46b0b520f5a906c0e701aa09a400f807ca3eb11dc8fa520b83f60d6c16e838ca4130d6c7f342fd820a02c217bc2fd01a60bda903cfeb0e5d481615d82bf03a244e2901c53101560782900c6750cc1054e29384ca829b054c00e814ca3ff17cc32849439286132a8fec4af099547ee16f8fdca3ef041c24f51f5877a0fa28f8c1070161257e29084af099d256e25684cc92a719dc2bd49438c6e167a499c4372351248e3908feb210d241614c8fce914f16342ff487d8a4610dc28a482b810e022c8e884a70ef21d8c26247c18f52192a1aac92306aa19c4482866f12a61f0439286dd23aa20ac32d887d12b602ac453894311d310dc22a48a786aa1f04392877b0e423fac32d8087011647d428391d10c66229a467d1f7062d229e49984cf02660c5c45347fd8b22163c01a47c18ffa1f042a989428ffb47c44a187c186aa19b44af866f12a61f043d488cf09e61ff23e0d1f506aa19bc4a98671120a196c3e08083010e022c04486d90e564754283882b0c66248c43e895b01560d442c688e90b46115431e8311061e09548fcc4350069233e1aa866d12be3dfc46791f9070623a28fcc08701120d448fbc62f0c9547d61aa866f12a619b44af8671120a197432d80870116129428387790efa1cac3b186df0f124754415892310fa02ac8f984ad126547ce27284c50266078422b8205090615aa8f8c95b096a0d5432d8515086e248a8f7c4af0a2947b60cb91dd896a145a8edc6090cd50d5649183550efa1c9c8ee89530a5221f4330808701120d8c8ed51e586c619828efd0950725085610d821501d10d568ee895323be47944a18355124547ae09f81b4a3d30b9430c4355a3ba254c2a2866b05ca0d5421b842f0c310d568ee89530a8a19ac17287c1010614641aa861908ea15ea1aac1fb0cd60b94308866101d20d5424a91a50436) (ReplayFast.packedGroup 6 0x3dca7aac70906353c661f98f549d3b06b478c4df5a07e3a740d58df4a07f06b40d38de49ea70d641894f51895a450a79cc4370bfd359605584569a8707ac81f4d3f8f521c2418a48cd919a193269ecd3d1a8a34ec0d48d429a7b34f469f81ab1ac934f60d681a71a793c6604c914d02853c0e45c8da29dfb1c2c8434efb802a00148e24ef9807e01c474ac3cd0dd61a4a72ec3f9080a3972748cd5107da353a736c06300c24b8245cc3f9080a3d4a41bc6910e820f522f8c8370cea194445c8837201a3a4474a85f10be61f8496f8e6d073a24c245cce910be2120c0338061108217cc2114847867a433a41bc8371d223a5442392cf25a20374067822901be24c413b85f325a60bec776484781ba033c1148063004600643e492d71cea05ac77d48379d223a5406e80cf00c219b43288837045235d42f992d2906f0184011801911721f2441b88bf029e211c09e8d5491734034032806111723642748c0611d2a17c403390cf1df23a446d983ed1b5d3a461ce8e909df3037406782291d223bf406e80cf045201846ba80631ac6008c00c816925ea3552748cefd00ce018c1fc8e9102de3be277ec4870ff13bee97a8e329d2b17c4428848300ce018420f4e93860244f273bc7090e5a39ce17683949cdb17b445c848725e538d61d991b69b6f3c0c13e8f189ae70bb447848b98bda17cc45c490f84e209cc6ce48519b6e22fc48745f18be221446b94db78ff21f8445f84e30fd535ce6b9866d0ca222fc9764d738f92037c067806500c235cc6da8d9125e236da6b9c7c901be033c6b9827704f638d497882fb1e9d38d606f80cf05f63d426b9c7c901be033c0328f3725e23ce414182fb1e35214606e85f1019e08a403180610046006442892ef1cda35cc0b8817725ea35026b9ce6d00c6018401180191ae63564978816d25ea38d2736c06500c605cc0bd8e6d1ce609ec9788e7690a3019c49892f71d263bec77c92f11dfa4afc2d6827b10a13a4e031816f25ae3a4c13d92f11d294bde49880df019e01846da8d7525e24b5c6dbcdb704f20bec6ce52ef917e4bba770cd5f02da352a498c06500c601846c88e8102de3b822f8c0650cea19442f8893125e23cda97ac8bf029d4bc607080cf25e124c60118019117e053c49892ed8ff21fac27192d18be61f82498c06500c601844988d5d02f2383a498c06500c205cc0b68d488be319d432890cf06764bb42f888bf80ce018c25684dc8be322fc2f8890f0ff21fac27187e0921f243c27584e71229243e49684f1121d22fe96892ef25e6139c498825b117d4bce464825b12a14bbe42684e7108d4bb603092ed25de36d2978c5f309414bbe03180610cea038406780670046006426e84ad029e35544068f91093d4bb6867833b0cea019c031802300324bb474984dd0ca212b40a78e6702d617b496852ed81c2033c25092eb8cea47fa974c6eb07954b9e464895104b62132968c7c925a21f5a96fc0dd019e018c96f92e902e605ec9738e70a5d34b7c06e80cf00c63a340b792e71de54b7e06e80cf25be4b9e9318228a5bf4b7c031806125cb369c0b88d60a5c34b749708d4d00c60184971c1691ac14b8603192dd25bf01846b852dda5ba05bc0ba8e12a5bb38b40b58e70a07340e413052db804600640a752d984520da411152d7909a083c41f4d9f84e2367a901c36b24054b563848316a5a724543f0820f11e11e2e7f5878aa5a3096c3fd52cf8cda1942966cd6d04f235ba965c0df019e0bea40fc27b05063b6a406c80d103d4b2629286609c6b01940308e351c4e09ec6a252c7a50a421a962c06d1ae1246613b82731e1122e645c825b12314b0e37792c1802a0f7295fc06700ca4af62c585d2a5773ecc00f8266a5731a5c3a383f907aa001c03852b7a06e057a95ac2c90ddd19ee33d825ea56714940f052b187660fbc1ea52af845e4ab6168825ea5571d4c954c73d07994a9e0a781490a5e132a88fc489223e1d6a952c04d25314a8e0108027005a00cc7be84cca5433f0c1f4529f88fe0fa294ec5930c0d3bbe2e292589dc73bbc13b8ee28a1f143c80e529b86ca3e3a0c6c4ff03193f160f58fc48aa312dc1e2863c885f148c2178550a533040403e529780ae168a94ac20f2527477c32652918af648bc7c2528f843e12542c0520588f617dc1e2843e91370854902481f8f861fac09f87d0901b226c406813d103d226e09d813911354a360328269005603a2945c77503654a261b08660a50718fc3235277895a18f27e5c6771f9549be027807ea4c318b43179288a40b14ac2c051fb896a14548fa84e0a2b707d49134f778b1a453c8fd85fe923f162c70448a98b1a0a54300488b86d602ac15f4865812602448ad48399b123c7c1f98f208fb31f64931891f10ca217c1b38093011a02448a782bf05820b9c126896510ee19243d487af0e121bec842888b11523ddc41c495d92ba41d60498091229d214e2f385db10a53e5e2c58e2b87c6174a48fc0930122247c2f3914f10a9247e3ec85d90cb223b60498091250521960498091229e23b242fc86510be247c4434e098bde167a48fc6750fb21952471c4910b0921ce049808d08a921be04680290036023c0a781de88a714c4229485f90be21bc43948d19c5a38740d48dc68fdf147c3f7486f895a1c6c43748cd8f52231e38490868fb31f641a1487390b6))) (q (q (ReplayFast.packedGroup 6 0x3f4c25684d8a86f014c05654359eaa1932a19cb67116a26b2a18c13312bd50be0368180a85b0d7c16e82a0a12b083484a542b8266227aa14c521095e509e02b84cea83f507c15054258d0e1922a06c2e72819508e1e184d8a02714c48095421827a1312a0fc59127411f0618087a30f81507609e93c4a50f4a1c26446358602190c31a541b87a616ca5e2c63f17895066324864d0c7e505e2728c18a82b13a42728a9aa827144c31e5411827a25ca69fcd3f1efd503e3b486cd030150361028394a817083410489bea8130c0418a436186c24802a03c4e5280b04fc9e2540380aa02baa00c4e5278b49849e253ff849a0c529fec3bd08ee10fa7f9cff323a14fee7e781fb033934fe1808d3ea7f314b423784cb096212bc22253f788de12829e5c0d301aa4f2a9facf550c953d161768f44a7e711142378456a7e308344bf53ef9fe6141a9f6c03108894fae1b39200a7d30834243856a91e308dc47853e7a38a16929f2c0e502cd4f8e16982a6a7c3038c07293caa7bf043403e53dd830647629edc0310042053a8f9c4e523e619329ecc4e50c994f5e24980e8a7a704f418b4027804e4f4a9eac4b700694296852864aa7a7038422251f38a621ea43d887610f1a47ca9e8c6710cd54f3e2c585d69fff3ffc8a353cd88f60b7c9e5c2a700661112941c5db25054f262f28646a78f07e4093819ca78b192c9c1c7a90e121d849c153c3849a168a9e0c11109414efe69f864ca77b11ec9ddc55108894ee62f692f69e8b3d0477285611e893d567aa87a8a75b04fc9d653b7806a0c449dac4b90c794ece09f813d12e14ec60b193af897204c29d6c20d113e4eae9038394a12b0e5484a86488ef33fac3bc53a987c64d229d3c56b0947128c32653a5a3b23ffc84253a38f1a1cd42b5862707294e8611d85a2a73f477c7bf539d84aa168a9cdc1f101d14e667f5889ea72f04f409f897aa72b0b4c17d5393a50a0c6a9c8c20d03614e3e107896aa71b090416d82a6a71704fc1068e32a713034c06882a7005e066a9c3c12102a14e160f88226a70713143198316a703138c2728bf8a667139427389c4a23f03e488f529589e64a5295cc47b26653b8e07c92b8903f207c77150f781ea43da928c45f24a10c9e07c8326a6ff080c90e51bf83de46fa7ddc08d1f75468e08791a2a603046c980537d8086026a0c6c1ed031923a629188e8a6f703cc04c524b85ae492a936c66f24d945ee079917aa6f3118c3d647a580be1e929bbc039012d4da62929368a66f116c99b537583fa4c6a983c041260d35962988d64a6e70b647d353718a5221ca874c10b21d147b629291eca357049c8d5516383ee458a3cfc10b0f3d1e560768794a6df16c41aa450f83fa143a994c5bf26513f7616e8fdca6db19cc32a458383fa160a0eac05303a93e3616d8f8ca6d716c433d5369832e14629b3c5170c760d7a9b2c087011247629b1c2df01d14d862ed8648a6bf17b4328535d8472099a9adc2d504d94d6611c826aa6af464c8c75355801e0f529a9c58d0b414d4631d8338a69f40dc0385233873a48ca9a6c3b307b14d2e08380b29df711ec16f85fb0c3119ee77d867aa69312d42a984d8a68f154c8ee4df980ae05426f4cde91bf23a829a2c527099d4d0e2c585ce9633176c2f38b18a683042c17d533f86be0aa47ef450f825e143a7ddc06102023eea94cc04d08364a628d9c10123654cf60278fb0a67712bc28b53398b2e00d299bc3b508594cd62e0929ea66717ec92a4f0b825e144c80e4db79b6e09dc785512983e6040c89453318096100c1e6532f824e4202996c599086a17fa995c021254d4ca631b824305aa09a2993c401008a03cc22e83b325621d0c83586eb0eb60f2c2738488a08b021c08e81eb20894c961d9845d234e1a8483583d4a647088c7e582208ff31fe427285f110014ab62d892aca64314c40f046ed8dda1a8298fc4a709854c763c6856aa27b08bc89e43ab87560d1a98dc51103393f761a98fdca633095c2d15317863a482a6f4c1ad034e37a298ac5f112ad4c4e3378584a32b19bc8ca5311872a15ac3c687328aeb15d4330530f83ce4c3608c907aa61707bc83d5309a12a1932785c2731e154c1e0d6930581de02622bac575245d4c0e29784d0a60301040d58142a5ff1adc36952fd808203bc74e52fb8b3e4be631b84ce8ba7019c03285d2a5ef162c2cf517d8a761ca43625123a2461d1a1d5c3ab22f94bd63d9864ca5e7019c031863709c14bc683d86c50e5214fa977c63b09c14bb629a922ea01f19248078316a5c303dc13b82c9256b1d3c81e8691000601ba8a6c2330ddd415e1669056a06b09cc81a513d84e24ad281fc4ad02a524e6837889e846f08dc496c549245d08de45f8237127217c44ab83eb01c2033c030892d09d240fc6d783ed227940fe49c85f112ae24b4274823707e60fe48a64237927217c44ab83eb01c2033c0338061117e24b42748db31ede101481f4235846e08d431a52df8e8e41ac3608745001641ea49cc55b12714b5e38686fb051144f62508db4927344f41f580e1019e128449c52d18b1616826cfc63709b9364e6cf8d929273121c2f88061127236d28e2c5f5236f162c2d144ab810e12aa89ed13d07fa0fcc243914d87d6038406784a11ee144f624383eb0be244f449cc4ef09c622fc49c513d81c2033c033903f8942) (ReplayFast.packedGroup 6 0x4df62fd93cc9f77080c7dd40f181e24df288cc66d22314b8e28f92e2832b14940ca532b87864caa88ac1072229416e02d905a875b041c1d65127859a449a96fc05b25bd3a760208e9caa2f011c1fd83b32a2b13041e74fd78b623f5c9565513880a00fc03851b58dea1a5c037800504bd3b8e0b78ee307f21b040ad8013000646d2a88c0871a854eae9d59086aa1f0bcc17880e8aa1b15242be550b84123feaa84c04f00f9541e09f9086aa0b04448415503a02254067f69086a3bf477c3244ffb894e04ec2628ffb2021491616c9244a9ff0df41bd80e89b4f395c6d3816b1d1953f616182c105e20a9aa7dc6011f1a175aa1fc08f011a50faa7cc163067153dea6593b4a9eb040405854f38b1e167aa2ac17502d2357a368c6d10d255146a289454a9e3164412985a0a9df07840ee8121245553b60fa81d6a9d713cc67f52e38a86477296ed2dd1ae24b8c6a654e9a10a2daaa73c08f01220d7aa72c65d03c150fe06680d7287d52a6a659464832b0654a5454e385a60b64300537b808a4deaa67c1fb2039472601791c89c2b385463e84e91921385627294ce9ac7358c7198d5502de3852a70cb2d04b6347273ac4e513b9358ea6f8d6302ea39d2a6fc16902d635d2a6ec2dd054d534e1e1843ca7ab018c09593d4a8a3514427794d2a9b71c2c18a54d99b4e3d0c13b8f26a9af0b8413454d588fa0fa20c8c1910a2d534e61d8c3f09ca3112a68d4cb0c79365601d8070923336546be89191e01533e2778c789b470fdc2078da2a99b2e2c2728b86a9970c2ca6554c597222ec42718ba4a96312d4a584d95a98a3652a65c30d00695326239849aa98f08dc42054b585c609a2a3cd47913ee13cc673547989da13944fd52e180ba4b82a2bd4b52879513ea2b944f28f23482a62c27d04e23622a61d1c109bd53066d48f4704ee3caaa5fc4b9061a18f2a5ec52f1efa00d40a284ce88a702ac2295455a8aa31626cacf1712323652a5dc52b232d441e0919106a97303540728228a96f14c422b54a5a94a3c5c13d8d94a96b07dc0ed54b38a621152a58c5250a290f1e25b83c6a95f0c0c1808c2ca95b318c2ee8af4a95718f409484dca95312f428b54a782ca1382a52c27905063622a50cbd715aa096c5db536786d6163414c86012942065c292866926cd52862c682990c02181423d94a1087a3e843349422a9470daca4f54a186ea163414c8605012618041b580ab0a624e74445843505820b6412982fb019e043c01a819303b9527e29590fa86e714c47e6437186e20dcaa4ec36b013e0bcc15f549b937613d45f75499a93213a427689fea93333ac27a8a14a92f13748bc84d890d308dc434421b8ce61524295936d0afe086c91954958ea21d62a49c495091a03a2a48c52f099d4f96a3693e4a67318f42ca9338a91f18cc28151db8a6a476aa46c3e30839522e84c8488a9133fd491d54878aae19aa3e0c6410f81521694284c6a7a70c049e9548382d63a2aa40c20f2621481e8049207062d4f5e38486c68b6b096c2da448b89164f5aa3fc109010151f61808810a8f717cc967547989e233b2a3bc4eb17e551d62ec92cea8e7182429a943aa8e3044411480e5093d51be25b83df078d51b623c8440a8d712dc31e5469a0621d0aa33c2ed1595009e013866d25362e629ffc2ff27fd519625a863ca8c711e421f51c58b164712a21c13d101150b62e7941985c6099a98cc4ed283919e633c8739079947161f185cea25b14d426f4e2b8b1617bc7155071841e0e527a2c1db03be040c05840279732009c79fc55323d9009e5da80270a624a6c98c945927e602348e285a30b3e095c01280a106ca44b40c7838501d2122c22784270cce06ec0c18383123e176433891f31e8a3cfca0c87a90e5647445d54f45867e0bdc9e7907115ba2f847a28c08a0e3167c2ec9070a38b1644a21866725e541c62d1824d238a41c2013c531004e4d1ca2c83652859518627284e9171550b6a16945fa25a168aa2bd457289d517627284e909da27ea8e2c30118ad009e0cb8531004e47129e7c6410c7e31528e2c19728b247142cf85a50b22095a8e2c19728b2063c1b28531253617d48e2825700660c3c11c83850cca4fcc9e780a107ce48e2a2dc531014e115aa2cc5310042029c9f9545789ce13ac67c545598ca138c622545386021904190542d8c721644a165381a7022fe460e84e3181d4e06a29938109de2fbaa29cbf309d23022a28cc5309d230faa27ca251402138c50b526b811a024c06680db24d51f8611b87e081c304448094027819e038401384a1089d4c6601980210b1e4c62a26c48717d9512e220944988f211eca1d54478bca179c56c54458ce219828c6c0cd01ae08a48c6544386ca510401a8193285951061878311006950fe11481dca7cb3f4c22093e509c150f60ed81df020608a29f9d3f308a9050e0a19033042150e62f2864ca83f16442c592a0a3e714bc83251d39f82095a7efc4a723e53cfea1c8f3f175e474c5d18bb5280e293279fd43906ca3cfc29281970a2e18dc31d8fdf0b453cfe5d7837523a62e8c5da8b8109ca4f140a08f3f088a0f142cf85a30bb209349df830107062d9a79fc0e708de11eca0f838316ce3dfc3d486870e120bb4175861b0c4e50248798f3ea87350e48fec52123f9474e9dc91d2a87719b433551d38cda19ac1c291d2a873)) (q (ReplayFast.packedGroup 6 0x4b346bb444d820e1134a64498b93162c34107820b14612c3658682091471262e4ca898b041a259a6bdc12d033535e66c28d871dfe35e46c28d871dfe35eaaf8c4c107de27da6c3cd8504fe0a0413a8d869af309e46bc55ef82160202710c20d2021214e710891f10a5388671095ef0bce210aaf7c5e51c413fc6253813b0989214e4298e209c473dfc7f88f7a9bd337a471155eda0ea2152af5c52d10e557a618188109fef3fdc283529d8126024494e4eff84f60a0c1408efea8eb41aca994e21a0ea51d44b24df59bea3882af3d35d25a143460d482108f4b1e94868818c9f23164c7c855e5896a147296bd2d70631578e0198031062557862c59368abbf14b4a8d55dd806212ec8e395230a29576e05183630586044c22b41998b1a00c414c831123c6453c7e7847b033210f2aecc2c12baf041405755d58b22094c2d153f99aca4fe49e655d38aa619aaae8c2ad0d09573e82183aeab9b26c44e6813f12d9572e08c815cab93135c20f55c7a5d21a4a3cbc64120de5022346c68d0f2d5716ab880709d3b03bc08c8e9cab871d043b555c1a1a654caadfc449020e11bc24e55bd843a15faaddc2c904bd56e634f9306ab6f1d0439c55b588ba3e94a9955b381f2544aad8c64123bd56be68e84f31425288627284ed144156b6557813d14c956ae4c08aaf09ce2aeaa93c0492a4d56a62c98600ab4f14b490045b58c8616d2ad2c5930c1e1802ad1c12126e9466e1b5919aa6d30b6c2eb4f918c1e173a787c6090c5526ae2c589ab0b3d27be0848222935717642f785ed132a2894787864d0f521d844d59369140d26ae50395a3094a17b451285d90bde3c3c32687a90ec226ac3388f91137e12b45089397098926ae4f795a30bda28942ec85ef1e1e19343d987350f521c244df84ad142226ac181830113c20e0c4e855a38bda28942ec858b0bde3c3c31e82ff137e53de9e193be93570e544d58317040a04cc9019396a6d30bb44d589ef0ce23f347ca852d0a4625ec5088a19094e131409f89be9e1f27eca2e8f0f14221c6c5035245a9ee00d278ec48124893c3e27484ad14213c1e21b93688ba3183c2e84d93896a534a6c2cf071b263612783cf0704ee09cc7874f079e0e09f478e55a180b203dc16390e2ab3f55cc13e82eeab3b148433041438232079c0a1559b8a3e14ac0ce55958cbe0afa955c3b5255610a2a7ac04d29e9504ea09835e9be319043f446edab2a1bb46f855998de21a7c07855978242049428b550581220b7ca825595835a37c2ac9c1ad034e37729b5c46b26d53a5601f83b51d2a56460768072ab1f0b7c15352678c863c2612d88e48d1f1a3c7bd4e9b9d363c447a382711e553a6e74d827f04ea3c5a74dcf0904f23c026f9c57b022215fa6f1cde30356069c6f94de39bc606b474d4e219c42372a46fd26711bd5636010807c9c47374471181a91c65562e70f81a91c5d388671881a91c413a666e48dc11b9611ac11783b307de3f5a6f8cdf1034e3782376c1ab1d31010e02186ed01e155ce01e9572ab130a0c03b52e5807a01c2746c2771d0139ee972817b02de3a326afcd5f02f605bc7454d5fab12357a6adcd5b02f639eaac4c1711b39356e6c181711ab5561e13b91b4ab0b090c1345583a20e0522ac0d25b053d46960fd835b234955fe12085c304d155f629d81172af713f40ce5579a4b63f9aabbc20524d955d62df863caae709f403755718d2e1cec27b556f807201c2ab6c3070699548e0fe819aa8ab548ca2a8d4aaad702240438ddeaad31cfc352556786d652eaab2c10903e608a2ab1c6730b0944ee07e913aaac3162c2f685a085b7090416d8266a02f047c80b8166a12f042c84b543da87a07cc0ed4fd1809e3f42aafc10904511bbe00780150ddd557625684daa6534ca492e85a2a2af0fd48ab555b886e471aaacc2e304d9555e2909346aaab11e421e55538c76136aaa7d54f135613944d35551974a2ec427389aeaa9f13cc2768b9eaa9b10ec28a554b897213728fbc44923ed55263398650aa8f154ca5855459fee140aaa1c5b10b563d6aaa0d1c108e21362149c29b0526009a82ec1f1011e044482e41cf83a2073a00bc3b50096005aa9fc1c103391aae02c86aaaa7b00ec08d81a701ea062c3688070aa7707bc986553988d24ac2a9bc45d25614366086806104064362a9ac09105b603a2a99c46307720f52a98c11b03ca062a82ac40920a954be151829f049217fa87bc55f03d243daa96c12726e91ad601d86b4aa570e841cc8660aa5307bc0b0552787660fbca8a5525820e11bc22480af004210f2a91c17502de3842a90c58d0c014b9e973872ca677148499d4e7b82de39eaa8fc0f700e5547634b8070aa33164c8f1542b9fda06c298ac5fb087d4b9e38f8e6ca57f04fc44f44cda8561332736c303069925461a18e6c922b019c03184b50aa61382480c06500c6232631c8338909b2324426468b8d16191a472c307064123264648237122a17bc95f88c9a62a25442ee88e50c12019c030863f046e1fa448a87af0d12232448082ed0c56255e241841e91cb4c544ab95191193254431f87e90f4e1c4c1bc88c925ce0c84183837511c9546e97c85a2aa3308dc48a806500ce17bc2ea495780ca019c4ab85d700ce018c6cf495792020bb44a885f112ae18fc34387e8a9671734a5a530f82d24c3a9e6c0ab2965) (q (ReplayFast.packedGroup 6 0x58ee7da801f1f5a438482292d104d545968b2963a9f37105cac68f9aac77591c6eb8fad1baa598482296472c76375ab23d0452c8e52cab30c4712c8b18746e7563b9f5a37544298109218a4dce30f8dc4a2cb411408480e32c8e09a41f18080a1af1be43a5934ca08b37047d68dd5021241146eb90d71b8a410c0408dbf04ea374430e8e99082e373a86bcfad2c3941166e08fad1baa04248228dc521ae372c0408417226718a46e750d79f5a375413c8dd11b920ecc1fd85ad059243846df822f2265411616c81092c760bea7d6d6671b9645946eb93731ba24114234845d1ba6373c20d8faca08b3724b228dc122ca375cabf92b1208a1d246dc902f21ae0c7487096611b7d599e20c947eaccb464c1f4440b88163722b30c22f04ba09c49b9cdc726e63712b09c2e5266a11fc01680e8a073002c0069038ac03375c069846108d611b42338dcf1b96374c6e695a907c63f4c2a18faaab3f079cb2c43278b86375406a80d101a603341938d3b021a596c3dbd6391b9d0c9e2e68dcb0b863754075803d07fe0a0403986910dfa0c9c9088dc4864f044c6e7832708ba11846e585cd1bad0c9e0898dcf007a169c3db83271b951ede0878dbd01d6016404485cd1bae0b3c3db874f1b7207a4b0952e5821634ec0878dbd0226373c069959f1b824b94b008268a16b40dc85a52e5821634ec0898dcf021e36f4acf8dc101a659846e592e504d159860878dbd021634ec0898dcf01d63b8a972c0eb021634ec0898dcf021e36f4acf8dc1006605bc0f380d507d20facafd8dd125ca374c2b186910efe14fab00c45d08be372cafd8dd2ab3f022416682730f6e4f2e22f8461271358146e951b182de45d60b38db8a20b0b1cacf9105051d40d60f781ed03d236e46dd91b11b791bd63a096271f123de46e585a70b860f6c1ff8dd486670d6c2878067040611f491380eb05ba1bd46e2810b248234ec6df816f0666370481a831d22ea371a199c2db24be0ccc957c5cb0c7941466e390511b7d3f5e0868dcf0216371420c96568deb0d6c287847d0406489c37a8dcd0a224f2c80e85fd1ff11bd637a835b0a1e11f410192271ba203ac02d845b0116438c373835b012205c42b186a7042606941c7924d2712482c00e80310b26534237ac05b23ea53546e680311ba249340b881a50d4d093e168810d1fae59846e58471049e4abc2d385ab1f3658046ea424f80c21bc437a86ff0d061b0483d8003023a486c87281fb244e36fc1278dc2a55f4abc8728dbeacc30b442d896612bff57fc6e456618e8e1d24360902f20f60046008825e9faf0fac20b8dcb1b920ecc23595ff1fae1d1c0089108acbb0184b2e96610836105c6ea84df04f2598e86d8dc4acc3043403e80511b7e09c4af78dc4acbf10642e2920d07d1597600d8093019a214c6e68dd500fa106c6e7841928ea372ab2dc061021603a2866c2c9059a37148668dc2acb3371c1988db8acaf18a46ea5475ac6251d2b2acdd32ca71884b02547581fa116c6e8915728ea1d6aabfc2c5058e0b241658dc31b8255fc6eb56518c423712b27c109238634ecb18827d007a58da84bc2410472425cb26c3670581592e1cd8dc6a12f090411c9097057959262308dd6ac8f08e46df9647003e01f420c82450b41591e1228241049a0354084810d0216371415e964708321682b23cdd11b9e36f42b1803307d257ec2e2857d1baa09fc56650d988d243646e95045ac8a3704164810900be37446e483b31b8e43847da80811b7e00dc20d822f04e2373c22e80ff2a6e41143a187491b761bfc341902f04ba0c74127839d2416370ab22d1651bae0b8c2e18269003e3ed28b2d1652c8a37128b2cdc707524592b22c1090102106cb21c6211b9d59066e7963f88360202b1ed09b2c770ea46e356398c523712b1bc0f900e558d630e8dd6ac67176408483d309061074040563187ea3742b17c3311b8d58b623583daac574d746df562985b6589e1968dc6a29b02248a65625863a588e6e1920b1b755886044808b1b8637342379226ac3f4184b0ec61f1ba9586e13c827104ee37546df8d3b0c4241846e756198b6211ac83586f307ae0054956561781fe0b4413b83f926d54366231845d1b9a373c04990d8ac2b14447e9560f83ce583ab09c4d71ba558469978dc6ac1f135c6dc532186ca4c82b06d2331b8d581e13e8dbeac070ff46e85233ac0e36f40ec81272c0636ec6e281ed1ba648ccb05c669238658263108dd6ac0f07948d58dbaac0b19a46eb5603a35636ec0f28dbd021e48cab00c0211f5d57fe2d883b308d60f72127c231049e0a3ca3cc9231cd93dc61b5809f03c136bea3c8daf07f23dc2a3cc3ed07e636d2a27d44f28bb51e4a2e95fd89ea13bc50848d192ee25ec27289808ddb1bb446855fb89a6090a738cef31ae205cc7384e0b82e605e40bd8e0aabf313945f284e5027e2a32aa8ccc7152604fc5f5554faa9e5542afbd5f72bf2291c09e8a40abf304e409d8b4cabef269c4b4813f133906462928190abeb14c422755f380420fa2a64c1e702bd49a60769268a983014c0a854a58eb24b363a884289f9f26144c8813f12cd3c4623687b69dff11249fe4d87a07a4b7c6c2c01307a935f66be8f111e5609cc6d44d7d9b0a09ec13a8d7c9b0b3c041408d889aef07ec7e74b0d92fa2aac09e8a6094635294a60481f903e) (ReplayFast.packedGroup 6 0x11ac2338dcf1b963734049879aac534944038551f84ee547ab09c56103d2372c22e91231ba1583e049806b08f2255cb02c2d72cb555f63a58dc92a5254dc6e5552987d6158c1ed95291ba6117c2445529acae58241f58563040a0f6c241806705ce106469d81151b9205eca89869b0ebe5324a88c09322b953261ed8dcd08b61222923c47f00d60b64b2d801b10a61e7c6ea46a788fe09946de806100d60b943538dc50216596cb0988531ba91a9e0b8805d011607a422f856307b601ac16486a70d62350c81e81a50e5255f46dd50ad821642b2889c41b02260202841c2d921053e9e13882791b7e41846ea479381ea05ec03843a984ca34ec089806b1b821e4c1398dc71b7e491c1d482b322251e4e6e085a71b8e3e9c16987931b854d3e1678290a663371496fcdd5243b187c6eb490ba5be0f52199c10d0101093e1278021066637547d7840380421e7c6e2957f04ca36f407d83bd1b9a022c6e48dcf08a2116c6e885630802122448587572c1e1d3a199c24f077a37346e483b10666373c22d8dcf08060f6c1328dbd1ba2158c244875b0e7a4cc46df8fa92c710cce127810d2b19093ea6a824f1b8217342e28dd71baa18746e7810d21ca4b42127c47d09ae36e426994d500d6093c6e794c907b60ccc6ea85c10f76375c1689511243a36ea199d4c9049e373c23e82651b7a01ac429934f06660b14164965b1b890ccea6a85a709ae36e40f383db229a54446e183331b7553261278dcf26bb1184b02534f84ea09e46df8fa91b89093e26b960504ca36f46dc81e72cba093a928c40d1ba1486ea898dc880d701ac6e781e303ea36f40ff81fb040636e490d8dd32992374483d86c50e5249421edc0f901fa0f6a9a6c2651b7946862b0853ea1d30fb48aa43a38ebe1222035d0e91a7609946de8dd100d61b140ff8db902e20e8a035c74b269e46846ea90e91a7601ac6e083eb082e372c6e485ad26994d3e8748d3b01a243948d085a4a5ef11a49ae8dcaa34343a469d841b01a20202874c1f503fe07ec6de8db9243643a4360815aa1d343a46ea82031ba6591c0ff8db903f6486c0fa8dbd01ea4d3c8d08dcb26ba36ec043806b1b8201740f1869720c636fc97b90e2a6bb11b42328dd726ba373297bc06b1b82038c16682c925ed46860fd8dbb010e07d46de80f50406374c0ff8db92436591c0358dc103c6038c234930b25c2350c3608dc5059a1a5c6e19063234236fa9a7c3eb1b9200fc9a7930aa6bb0ef499a52f79b8637148d0c2a9234143a697b80f521d14bdeb238dd100d6370413d841100ee1a4435d83a2a17b496c1534f1181f603dc1edcdbd04ca34ea1d1c1e303fe07ec1ed8db880d707fc0354165807e3722035c06b1b7205946eb83a31e2242f21d1d6270745494e2e28268a17b36e403581e301c634ecb2390e901ea374492986c10d2e01dc037841107fa00f46ea8dcb1dde36fa0b2cdb9217a05949728d3b02de43a2972cdb925770994a648dbca17b034400f8fb321d234ec6dc816f217943a60fa8dbc87b7486c83d43a381a2038c95d406b81a2038c1ed806b25760e8cb2c43db874636e406880e32c8e34ec7d9801f2c5e099a1d1c3a325ca34ecb23806a874703440718267003e0e8c7d996471a750e8e07182670066007c13680d100d601f41d1965f0b9a105c6ea96451bad0e8e0718267003e0344035807d07d608e46df826d0b4e078c6e592f70b86375413f8dc71b8a0e8c6e7845d07b61d1c360907b03f6486a1d1c0e304ce0b6c11c918721d20e8c16052f79b96038c133801f01a201ac03e82db1b860224122826d03c6375c23582cf0b9e0fac1328dbd0836373c07e8d86a5cb4b942d392f70b8617146eb935d1b9553260b88dd0a6bb03446e4831d2c8211ac1d983ed07ae1d1c0fd82030d82486ca948dd2a5cb034407192e504d10fee2358dd680d7038c03582f9ac4e09b2035c3fb1baa34ec2d385c30b8a375c6e5846b00d636e40f98dbd01ea38d20afc2f91b8901ae1fd8dd50b86375c2e28dcb08d634ec0358d3b01a2038c13382391b7e09f46e282fb1a76371c13e839b1b8901ae6e58dd70b4e078c18e815f0d8a1d2c1ed83dd00d6003c009905b059e58a21fdcd3b01c60a046df8dc7065a4d720b2d4b31b96038c13485c31baa37441fd8267063a169c0b28dd3040207dc6dc8dbd29921b143a5916fa69a37220b2d4b31b96038c13384692c9a05946dc50bd9a76078c11c8dbf007a45bc0fa81ff03f636f46dc921b01ea42f28b7cdbf050209f46ea916f1b8959360f180e304d2099ca5985a70b860c746e58dd502be0fec362874b07b5448e8919538ac8f374491b817b03e636f2788c31d01a2038c13382db0472370c6df8089059e3c449728d3aa2df034407185c322de0bec92f964c9c6b38d46e4563b85520be2b1ac06710a603a416b93729e2307d41018dbd1e22374a972c01f1f650c9e1678dd7058e371419392e4ac5358a46e1441d84820b6cb17841cac670b6c6e1441d85aa09a46dc9633021602046e78dd5083a1734b1a56339b92169c1328dbd0216375418e8dd1080e05c404084171b9653247e3934ca987043c873516588b643ae1da8428a08b10646ea4fad88ba1d6c83592b084cb45946e590451f5a375442980612c66373c6e38fb5003e0074875963b04ca09a4a5a82d526e6375a132c2652985))))) (q (q (q (ReplayFast.packedGroup 6 0xcc4089879b21064324b004005806205841f485a7031a36e406283db0bf2374c6e887ad1a761b540ae9237081a371436186c1048a40bc34b8dc100e2001413047ad84ca093c0b88dbc8dab06340ae86c1246e1a5c3d645f987b600c40b083e90b4e12e40c68db9018a045c0f7845f20b2021c81c8dbb1b8204b49574161831a058436086970daa34ec2fc8dc1048a371478886f71b9e48dc3d6cf1124351bde20a92371baa1bdc6e44245805e01ac19882d5048917e636a8d3b02c21b0434b86c3205e0fac062840f0bf2371405e83308dab0584362875f04ca105c6de8dcf1ba255f46e28331248e59222fcc3eb031a03141a9827b1baa105491b921b1b9d0d4e1a98072881f09dca8f8353800a09720b0c18d1b7205840f38dbd04ca34ec0aec18d1b72045c91b815c82c306346dc811702c10cc616b818d1b72031408b8031004600a403580e90f36596c075810f1b9e34ec6de816f03ce056482d86c1010e000434b8dbb00e204b409783eb081e1eec6ea4245ac82375c2e68268831b09140c682d185ca375a0c6c245031a0b5c6e2418d825604a401782d11b8206346e592af02c609aa0c6c2d11b823c441a98d3b005e04a409585f91b8e049c6dd8129025603140178331031a09aa2fcc2831baa371c198957504d50d4e12280d322e50b46b0d8f1105a2091407381271b76021c01883531ba611b42fc8d3b0da2372c36a85a70b5641141f446d58da2372c78880d3227a36fc30f904521c91b4678885b1227a36fc310961f1b9d17e6168805d024e36ec04380c50e8a41ac357902f0bf2372c2d892c1255917e616881271b76021c062824501ce04ac0948031075214761f587bb0817102c6ea43a982ca1aaa1a9c3531e2200741d48d3b0c3e18846ea8faf1b9d0ea6168805d024e36ec04380c50e8a135c6e596032c310b4612280e701a6049c6dd80c5004600a405c81ed03ca374c6de915d04ca492c1708dd71a7637146e0827709ae372cb01936a848b00a4011806b075203a41228dbd238617e46eb94c32ca109162fc8dd706a6049c6dd81e5048a17e46eb8029004601ac1d480e901d60b446e0805d010e03142dd42458a3a372c2fc8dd707520b446e081271b76021c09480c50062169c2d583e91baa3f6c20a84191ba2374c6e48dcf048a34ea28ec5f91bae1474014802300d60ea407480eb05a237040938dbb010e03142d8846b0da236f40f291cf25851b460758265238658c49b58d3a8bf300a4011806b075203a407582d11b8201740938dbb010e04ac09480c5006219a431e8dd303da1b446e6846509fe4954871451d8052008c03583a901d203ac1688dc100ba049c6dd8087025604a406280310daa375428e8dcb0f760fac20a84191b92373c69d8dd1007e09dc6e2924b1b7a07943c982450d22374c9ae874e8a3b00a4011806b075203a407582d11b8201740938dbb010e031428e8dd70b62586c2358dc5249636f40f285bb8d5e1e0c306451d8062049c094812b075200a4011806b01d20b446e086d51baa16ec2fc80eb00ba36ec04380c50c7a19a46e981ed21c61dc428e8dcd0da317dc368451d83da13fc2a043a98f5a0b446e081271b7604ac1ed853d1b9e375c238847308de372c6e9851d1b9a16c427f90cd222634ec07b80f51b8a36f46e883fd075233c424791a2a22736ec1ed8dcf08de37342398dd309fe11c46eb82651b7a03ec6e29191222617528c8cdc107b6373c2388dcb0b622cd2866d61b1b8a418e8c88dc68f5b1eb49118dc68f5b116406a82d11b8201740938dbb010e031435787450d6240bc83587550f5a375c831847708de372c6e785b1219a0054956961b1b8a592c17d50cd88b258c41eb5063824e36ec1688dc11b9a116404380c500ba1ac43aa906309fe374c23e8dcb077210a2831c45908551eb622c847f090211ec6e58dd31b9a13fc3d646d580d609e413d8dc52cb634ea368c445087e148c28b45f98bf2374c2328dcd246618f22fcc4d71b9617e42318dcc8bf318642dfc5f70c7914f6011802900d603ac1ed80e908ea373a1a9c129024e11b42358dd31fb6372a168d62f05a106360c68dd708d6169c043863d0b7e37541ff960d0d0103160629627018a0b14168c02f04cd06362e4863c818b02ec162811700620074011802900d6370416882c9059a375c6e28dc3219a373c062924b2cb636f469d853d069251041ad83531b7617e499f8dbf0cd2186401e82731ba6158436a812b097a36e4222816f1b9a418c368818c8dab03248ce8dcb07f2447a2fccdc1059a370c29e80310052008c00e82d11bae00bc2fc93b68a7b37041648dc500d600a416280c5004603a41668dc305a2375c01782a71fce17e417994bf071903166e082d11bae11ec6e6847f1b960ee42408dd3004643346e782cd1b860b246e280c9018a030c06082c5022e00bc30882a1054e0aa41a4835b1b7e36ec11784ff031a1b4c36a867f0e5200f429e8d3b0ac24d32866c2d11bae01ac23a90cca94b17e431e52558ee21502919c47b0bee4952911c32f24650e8e1d1869a8c0f07bc0f68db92c2236ea122c0590aba117c1ed874f0eae1ed2121d5fb1ba609146e8855d1bae0904019801f0c0e0fa41f58dc9294a488c25a8242a94b11846e694c9076a5292303c0d508ee0f84303964700fa34eab23c55d081a430c67b564188c2) (ReplayFast.packedGroup 6 0x16ee2048dc88a8301ac172839d224d14f61328d3b022211d4035809105be54148738067046e372c91b807721a654cc6e68efb0b4e45ba28ec06b00ca170ca9a92591b8648446df440b893a14a4250416185aa0582127d01d1b75091620a8dd510a601ac3cd9372831b11a46e5841525ed05763348dd31b7a34ec0b78dd10abe2652062c113210500ae002802b003600b404988531b9a37542318dcb0b8210549504005806200146e5815d1b7604b409780c508b211ac23484631bae374c6e685110b7e1112062c0c51bae091416840c5848a374c28e840b02ba36ec0028dcb031a36e400e8023018a37148768dcf049e36f47718fd91a75093e28e80c52c7a3712062c0051b96093c6e085b1048a374c28e840b031a36e406280230052586c12f81e71b7a09948e08d3b2c2e373a28ec24f1b8200146e582e51bae16c416b82dd1b8a370cb0d90570df21d2caff440b804600a403580eb07b603a42398dce87bb4f4490543318bf6563a13dc5b12c36097e8e786ef07b905760ae825f1bae06346dc8087000a372c0628023005201ac16c853d04f603a4b2d810f022634ec6de8dcf02de11746a1427b84be375c0c68db903d6021c0028dcb00b6031422c847b08ea1ac46e68dcf0e9609ea0aec25f1bae06346dc81eb010e00146e5805b018a371478883310d621d2c0ae847b08ea37346e7827b877258c41ea415d9b8a3c440c68db903d60314043805b06621ac439486a90dfe05746e3831d04f6097c6eb86691ba6102c6e1824f1b8208cc0c68db904be375c0f580c5006201ac33285410a7e13f427f8dcd087a0a3c1a4838d073a0e5c6de86610ac2111c6e7440b831a36e412f8dd71b8a19a46e98f1103d60314043805b06621ac439480310a8213f427f8dcd0bf61112198c25f1bae00146e5846905a319a46e9415d9b8a09ec1278dc1000a372c0c68db9004600a4035815d08b2117486c80e9238634ec3cc8dbc82bb3714788815c84f70b4412fc24f1b8206346dc81eb010e00146e580c50b6211ac12f827b1b8a1b442fc8d3a84f70b5c12fc0051b96093c6e085b1022e008c014806b04be09ec07583db1e2203a46e78dc508e611bc6e38dd31b9a0e6c89287a484f706346dc824f1b8200146e5846b03d60314043805b0d5e1e0c2d8860c84bf00146e5846b049e37042d8818d1b7207ac04380c5022e0c7482c80051b9606346dc8117004600a403580eb07b603a46e7847308de374c8df8dcc849f00bc1708161ac4e099a0aec18d1b72021c0f58117018a4162002c24f1a7605742d38005063a06346dc80c50062008c01483311b82371c0b080b903de079c0f581571ba636f46dd847d073a04b4097920b2496370c6e2823304ee097c82686910a3a01da0b0c18d1b7200141988dc11b8e093c69d816102ba169c18e805b018a00c400e8023005201ac2fc840b1b8a1e6c1cd8dcf071a0f6ca2086c304f637542de85c10c7a375c0978dbb010e16ea361c0310052008c00e818d000a03140ae85a702c2093c69d85f9063a01ac6e3840b1b8a0e6c1c694410f36373c1ed914d1b86482c9d7440b831a36e46e3824f1a7605742d380c5022e3c4413b840b073a36f40b791092369102e0ae86c30b8e03140b085a7049e34ec00285f9063a00c400e8023005200bc035840a8d870314788816102ba169c1278d3b04ee45346e185f91bae187c6ea815d0b7a375c002831d006200740118029005e01ac3108dcf082a12e49db838d2af20a9c8618fcd0932111c8dd45f985ae0b746e28dc31e2209dc8a6433182ba001418e802f0b9a17148469330849f05741f18331031a093c25c84da82c306346dc81611a764aec0b08d3b08b20574011802900d617e4074922705ca58022fccfd7021a093c6e7845f1ba50cc60c692e482c30634198923702c1102e9db838c866311640ae8005063a00a4017806b0662034c2058dd5050609ec6e290c51b81102e2e285c11b82375c13b84611b8a418c6e7433180d6099c6e0827b04ee37546e285c12c82375a0b0c161017a031c0ae85a7031a36e4062811700ee41ec36091b51b8217142054161818e06346dc8117217105760c68db9022e00c40ae83e90662373c20b8d3b246e058406380bd20f640dc37b4161806205741f483311b9e105c69d8dc9007e063491b84151baa0fac6dc8117004600a403585f91ba607bc83d81610d8203ac07b869701d2371403a82d504f637022fcc3311b9e008c0149663006205741f483311b9e105c69d84151baa06346dc8023005201ac788816103ce36f48e1915d2c6a375a198c15d031a36e40118029048a374c19881e71b7a492cb298dc4866306341988d3b246e0f6c6dc811720f61046360869724350cc6018815d1ba20fa40c68db9022e099420c92bb1b7a37540f3861d20f6375c36292470ebe54a46e242458972063429a84da82c300c40ae83e907d606346dc80c5022e058483d903d0d820004a8e4161831a48da0aec18d1b72031408b845908fa11dc2388dd31b9a373c0f7808b07b640f46dc92bb246e34ea002c18d1b72031408b800508b211f423b84711ba637346e781ef01160f6c82c4005803a05840028dcf02ba4f7c69d415d848a3714788803102c20fa42d3818d018a374491b815d0d821a5cac38dc10b8a37542089588848b00146e7803102c20fa4011802900d6)) (q (ReplayFast.packedGroup 6 0x3c44035845900e648dc9138dc302be373c01582431bae119c6e48dcd007e47d403784150d22375482685ab20ad057e0af8dd3000e372c033846108b6375ca888dcc848701ac0038dcb00ce00ac6eb84671b9a417c22c92272c0100ae0af8dd3000e372c033802b22b9057e0038dcb00ce01ac22f846d08ca373c6eb8dcd05ca417a039c0071b96019c0078d3b04ea00b46e08277000a01ac0b3831d09ae374c22f846d08ca373c6eb8dcd02ca417c16f8dc32052413434891bd1b91001e03980c7000d01ce0168dc100e6373c0af82750592003c69d82771e22580c33d4157863a0014035815722e9057e2d88242800f057c031825f08c6001c6e6425f80e6373c13a802d1b820b240078d3b04ee3c4412f827b048716b40b28dd6800f01cc6e7800f1a7601ac82f960300e6373c13a802d1b820b240078d3b04ee3c449b58dd702ca0b7c2d68dc320ae1be4826874b0d220f64003951e82bf01cc6e783d304ea00b46e082c9001e34ec13b8f110486169c1a98dd702ca1764429815f08d2374c8ae8d9f0ba50d4e13a802d1b820b247888352848709d40168dc105923c441218dd706a711ac13d424380e6373c13a802d1b820b240078d3b04ee3c440b285ad07fe1ee46e68efb1b86415c8268691246e01da039c3d304ea00b46e082c9001e34ec13b8f1100d6585c1a983f908ba375c1218dc301220b7c07480631b720f5c3df8072848700b46e0800f1a7609d413b96171bae0f4c1a982e504860f5c6dc9183011e36ec0f682d087af07bc1684243805a3704044845d001e34ec1fc8275059209dc788807380b244da016c2e100ca09d40078d3b00d6090c6e7905f1b9a00b46e5807304fa4142016c2431b9e0194035847101d200b44298dd50b8a10548c740738486373c0328275001e34ec03583d71ba611cc074885302ca375c1ed83eb00e636fc92c929d10a90f6e0078d3b2c06210a1ebc00f1a76580c231808b0486373c03282751e22003c69d83d702ca375c16585bf0d021aac2d3803d24b236fa1ebc275001e34ec035885301d211d46eb85a90596181c3dc424384ea0b9c12196391ba9090e13a82430b865822121c2431b9609d4173806b2ca209a42fc928c8487171412185c500d611fc946427584ea371213cc40b1f96128213ad64b22bd09968d88dbc82bf0ffc33d40c5a4823f741ad8357267d003e0af85a70b76003c0628dc4801f16ec0af85a7083a372c13a8dd7001e3754429806100d609946e7847501d2372417182df07e20ecc6e08dc304f244c482b4265801e595a0afc00f1baa165420e8dcb001e37540af8dc10b5a09d46eb885300c201ac0628dc50c5209e46e7847501d2372416f83f11b86435c82b40c5883a372c13a8dd7001e375442982651b7a018403580c505b21abc6e780e91b9a0f6c22e83f709020ee46e983d70ac23e922e7c75b0911057e13a8dd7001e3754429806100d60b8ca5a85bb01d211d46e790970c52057a2ddc00f1baa1656085810d0f6d10760078dd504ea375c9238dc5083a0434899441d84ea375c23f800f1baa214c030806b04ff0b940744275801e375413a85a70b52372c13f9644880701f490695f284ff04347cd4275801e37542018dd104fe370420e8dbf04ea3a6220ec5bb1b9e587c6e28dc705ae42b215ec2d32c7509fe20e83550806372c235800f1baa37241f883b307ae1d2c02f82651b7a497c6e182cf04fe567c3588f111b8a4974306427fa4be003c6ea935b26b2371415e8dbf04fe2b3a20ec403001e3754304885300c200142ea841d00a208e401a85950b9d1076304800f080617546ea860d083a4dca306c00f1baa36fc2018dcb08d637241f883b307ae1d0c37f8dc304624d3a201c40308e2373c2ddc00f0b75100e0078dd526e6003c6ea885300d65812007c6c31b9e1aa46dc86d51bae003c6e584190b824cd48fa803308063734a598dd31b821a9c6e8400f8da23714abf86c31b9e0f6c1328dbd0d5236e46e8845d03ce05c41fa860d001e361a36ac6d11b8a1b0cb21460d82e20fd430646d1821602046e486c31b9e09946de84191b96584ca3a8dd32c1e3732361c41b06651abe23d82d92cb51aa66e38005210118360f3890a878311741f6911686a7372c6e082c900be0f6c22c86211bae11ec2408dcd1ba6022c1dc9631208e001403581e903de36f46dc82651a7654cc3a4874b205e1a6c1e083528bf3375c23d8dcd0902374cb1883b90116017c1ed84590482370c16390470b7f40d40f796588b7718746ea42438486494a2a0d5fb29ad14762048dd0881f09dc1648f11000a01ac83e86f300ee103c91b83c1863a059a17cc58d0b4501ce01e82cb1e224dac0398dc10d22019437e806b059648449b58dc32a6a37020c6c3c10b45059628e810d1a76418c6e28dd51b8e059417c8dc104ee36f429e8dd102f6263420a8dcb1b9219a46e9818d03d2157c891453d8b76374217cc0d30b860be228ec4751baa01ac29e8dd11baa371c8318dc50a3a58fc69d82c900ba05946de8f1108ea01ac0bd8dc9007e0b943e480e90a82023c0f28dba8a8311d403580e92c4200ac829451d88ea01ac28e8dc104ee3e9c69d416588ea01ac13281111a76059413b853d9b82147617185c3251905966e881111e2211d429e81651b861a4437e85411b820b8c28e416584ca34ec2dd816500e5) (q (ReplayFast.packedGroup 6 0x90e09d813d14bd09061198aa70272301a119c13b027a2972115c46f089211020c3ca212b5d0596049847924850586248822a82bf07c44f7415d83fa40720adcda702b6384c0bc8d6082b705cc0b68d4c82b336bc2028db2822b1664a3540c99cf639c2039c2990c0901ae21b8604806f02b406981071fca0a82016c107015900ae172924880230484a9f400f8cb65392003c1fb29d9001607e91848007001418e802d1b821aa46dc8003000e003c3bb8dbf064e58ca007c005063a00b46e086a91b72003c69d802b1b7a05bc00180c9000e03ac6e282c70022370c6e58f790b4e38d2002c02d1b821aa46dc800f1a7600ac6de816f0006001c075800500d600dc6e2811505960b1c0088dd71b86372c0b2824107fe56240ac8691209e36ea01bc02d1b82000c3548db9000e00dc6e183271b7e08e40b04037805a370403986a91b72003c69d802b1b7a05bc00380eb000a01ac12081591b76437401b803d1b7e0aa412b415986b64934904901d0a4a3dc2016cdc70d5236e40078d3b005636f40b7800701d600b46df803d00060b246e2839b059a370c039800500d60bdc155833d063a43746dd835b249a4acc80e402d80060b246e2839b059a00b46e140738006003c69d80731b820b2416682731b8a370c6df8dc7073600b2039c003019201ca015c003000e043c6e282c71b860b2c6eb82c91b8203240078d3b00561bd4348402b800e043c6e280111b96000c1648dc12c9e4142008c003058e370c1658dd705923704b138f888007001c001802b00224f2c8e1402b848637140078d3b04ee061c6e040118006003c1218007022a057c6e68dbd0466372c3548db901a634ec0ac8dc100561a4435d904d0022125c122815d1bad00468fa85a70022056a0afc46708ca4e22015c02b02bd0566015800701a658ac3548db9001e34ec0b782431b8a00ac00380eb01a601acab986910dfa093c0ac8dc2849f090c6e2802b000608cc6e58f791f12171496f418784863714001800f1a76061cb0342438006001c069806b022659046e78dd708be0b42015c003018e1aa46dc800701d6003c69d831d00563704121824f021e36f40b78dc9216a544a127c003063a00ac6e080c70d5236e400380eb001e34ec6e28277246e1a62121c6a91b72001c0078d3b1b9e470c0898dbd0f323712015c31d018e1aa46dc800701d6003c69d802b1b7e090c6e791c3022636f46e2816f256e55ca121c2331b96117c2308dd31bae17342a0402b800e034c1198dcb1dde375411c8269005637142e6921c846711ac2349388830f08e400380d3001e34ec134802b1b8a0a0c6ea8eef0b860fec6e5402b800e034c03581132c82373c6eb845d0b9a372a001c02b1b82000c039d6270d5236e400380eb01a6003c69d826d204636fc13e82811b8a3754089810f0b8a373c6de8ee31b95000e0158dc10d5236e40078d3b000605bc6e38dbd065a4442001c6a91b72000c11980030d5236e40f78dd30056370403982431b8a582c003415984624412001c02b1b8201cc3548db9000e03ac0078d3b00b2414c001803d20b636fc18e818680e71aa46dc800701d6034c0078d3b000a01ac044808b010e02fc000800b1b8637346dd806f04820d6c92686912412407435d850b02b23dc4a95914480571aa40078d3b246e01cc00380eb049e3714015838f05de01cc00380eb001e34ec037827500020992015c24f1b8a01cc12f8265000e1aa46dc81e71b7a00ac8e14275800e1aa46dc81e71b7a470c075800f1a76494403b4265849e37143548db9001e4b8469d425f8d5236e400380eb001e34ec0448087017e370c6dd93170d31093e03986a91b72001c075800f1a76043c6de81e70d32371c18e839b04860224043962284871aa46dc8007021e36f40f380eb001e34ec02c92b480e71aa46dc800701d6003c69d805904ee37146e38113021e0e6c6e78dbd02de079c039874f0d22090c001903c80e71aa46dc8007021e36f40f3800f1a7605bc04480872c4a01ca121c00701d6003cb148d3a830f08e400380d304cd057e6e4800f1a7600fc00380eb001e34ec002806b02ae01bc8e1826480e7001c0898dcf0d5236e4075800f1a76002c2088158805b0aa417b400782be01cc6e78275000e36e4015c1ef2ca9001e0398dcf0056001c6e5802d1b8209d4788800f1a76135c6e88dd3081a157420785ce82bf057c6e1809100e6373c0038dcb00ce09d4035818701d20b7cb04418784ea001c6e580731b9e11fcb04415f80e6373c0158275005a3704164800f1a7609dc788805901121d1483e8dc902af00fc202963680e701cc0038dcb00ce11c4035816510a609fa039c0071b9611c4033800f1a7609d40168dc104ee3c440358243244e370c6e4803f00e61d4c83e86f300de055c814407382be001c6e58471030e169c1f483b100e6373401584288467079c6de418780e637340038dcb08e201ac0338243244e370c0168dc1046600ac13a82c9001e34ec13b800520ae1bc437f8751051e0d2421584fd030e093a121c275005a37041648f1100e63734045800f1a7600ac13b853d0751057e6eb80071b9609d420a961c80e7375c0038dcb08e2019c0078d3b04ea00b46e0827700d6489cb1a8dc31baa10548fa85a720ae3724826803f0d221474a8f402b800e372c0338275005a37040078d3b04ee) (ReplayFast.packedGroup 6 0x6141204dc986d6197432f83671b91231e463872c9b9315242bd8dc90afd372e81f814c9b93458c0fa8dae82a300c401081509b8f53546cf4341868238726b0c185027e35826e2c185094e37126dccdb90dc93716aa2956c9b873e84a6984dc9b8304fc64a4dbf976e299c09f8c289b7b152488d4dbb882a4cd2065c08709fe11940654db98d7e4432120c241141e04fc4de4db388ce41626d8cdb11a7626ca6d8c13902762f426d7cdf3044215fa37ad1950dea49b26d6c18100da2cda467c3930e5a1cbc38487ab119d36ae96387f49b4f421c104942a9b0f361cad6813b0272303a6c3ca17130204fc4e24d6d81de026a171c4b525c6150c1714d6b950e138c5464cd18c7218322e3c36b06c6171c6684d6989da53aa3ccceb71d2e3a9473587991ad1280e6b58cff19b213c45014d6b9ad6337427389f49ad7138c2758a06981b121c42a45c7896a197c32e85532ba64d1c60683890a2a11ec8d785f70b8e1382668c36306ce197c32e855319a24d1a6b0d5010ddd353609f89709a87083c1048a809a7734ec53e813d12dd34ee09f813913b934269cc86da983712d42a98c1a8b8f171c30c4cd183f6446a611c36b273a560a60fc3470c191dde3bb8cd1157208245114c1ba3ba0b8e8d784da84df3de413782e32a41305616390f2981b12d49a3863d03f635ea567c4b50aa6574caab8acf235e13848fd860f27f9300e2ab922c91d3079447446f582221bd22e6c1e50b990fde01f83f6878b0f149194433886657725fbc0892b412fa60fb917e8da3044c36847498cee1d222b6c45d21d109962ad8264889b15b422645d18b2617425ecc0ed2add2f1e01c959096ab11bc8fb4b0d82da54ea572c1a72a61251e29489468b5719bc2d54acf8a4247ba193c1cb064d0d4e0dc835294c70214ab541a383f2068a510c3ed2649284e1b394fc93870ef4a1149a782da537a471c52911c5252e2c7941e928f19dc9474945a2fa4c324a0c5ff0c0a11fc9b1490b80ae402a474c0ef21a122b6031808f03f23e123dcc5111f7d1eb616f85fb23ad05660ac8daf07fa0fd41f78dac82b305643d68409080236c23d6cf6d081a36aa0acc1591edd113e7818f5885c314a4248844e84db0b8413647778eee082c1078a908eef4fc44f846f789e6128c80a44838aca140424184272be91bce37b8be90de61ecc39a908915c91bce3bb87ad18461bcc60d87b927b2303242ac20d26211dde3bb87ad8cda1eb460147bf8aa64d1c99791fa8f5b1eb47ca8b548f6f04ec71947ad8dee2fa43798c1b14c608343d6865115ca0bb498884870be62fda3d6c6f3183619b48ff87b717ed16262c486788def1bdc3dc8c0c8def1bdc3798c1b09ce270a37bc85518461bdc42a8c2318061efc53187ad182a2d543798c1b0ce20da4055919b1fbe30323d6c85518461efc5318c030a623cfc25a85530a2e2f641bc8183178e1eb43d4871f2ad922ae10c83ae90ab1efc5318c030f9314c41b492008f7f300c3dc8c0d0ce21bcc60d87bf0f121ea43e4853506f219ac1ba8bc717b20dec3d68c231386082c2b58ffb090e30545fb842f203218623e4c7bf0f121bcc60d901513851efe3dc8c0d0ec22d547e68523182a3fc44e147b9a2b2300a3d6c6410f591ede27889c28f5b4f249418bf7123e307a1e0c74b0781098e2c184dc8497098c12547a58a5243ea379c5490de51e0e2958fee8de719bc379468b82761a2a3bbc6f718451d2629595bc8def179c57246f3915a22ac3798df30afe15ec33586f588ea00aa379c529180505660ac8f728ddf04fc0d846d58a4610cc22a46d188ea1282358c60f23751abe2c98597054d1aae09483128d53043c114467babc6464a30bc4dd023e525a18cc3030631183619c82e12b0905be76e8e7f02de3622303c6070c2e19ec30646a78c860c8213ac2750c0119ee273867a8d33154c340c4b510f919ee2f989a28c2f181c5c385f30c1b156caa7460789c613c44d345f9808a0f2cab480988bab079c10845d382ee44ba2e6c1752a7916fe09c813d151116ee842831b027204f453e40378b1a01ac17c88e90476015415880368b63170caac45ab8a9a16a630a866a8b2b1c7c395948f0699150623390ea8a7b034c8b5451d961a147409d813f1381147650981391815125622b8523088a1142240c6772511116627b876b0ede1d0437283d5018e02f4108442b88d2157c1ea95c309ed10763a1869307aa02f403844119f42107c207c46f08790fee232855f0a750fde20490f720fe1e4a1f8c177227640cc89743db82361ad21ecc05700aa077a1ebc29903324d9c9fd43a9824206721a9c12103e20672193c10305df014c05742a580660a7c15282df26590b4616882ef1ade09cc76d42ef84fa09c46b642d19daa35ac13b8ed285570d6c28742a180a201fa144c29906c60b02141c5e70fd20bb484f42818bce1fa484e828884ff082409c93aa849f09945998265049e190462d837919920e0c64b863f1a5218bc17683911a561cb4ad4871f04eb0a341a54265a186093e12782651a5609d413dc5291a1509d633786150c2e19044a5894718be15241c58df301d10996127863f1a5d097e06a838b0a920de433792910afa14ac110424f8c7e190430786130c22251462e8d2912821524337838b01d2093c68485290af5093e31f84951a11091601880210291)))) (q (q (ReplayFast.packedGroup 6 0x223452cc4ef2871223632f90650c460c840d88a59210e1c3c36e888d0b8e0dac53e8e2114f529f61908623111a0daca0081b1210e1c443d98a97123e2aac6918a3494f7500484387090e5a40045534a598b8e0d9c1b5888d0c4606c4190865f20ca5004843870720e633045448a39830a39b2446cdc90c4606c419085c7210e1c443d9888d14720614677891f1a52348c5994a398c460c840d890870e221ecc6e4836b1536247c55b8d2314712236311832128f206c2312c70720e639b20d8c625095a0d8c6e481b10d931c6c64446258c460d8c6e481b1064232449e28e150c4a0d8c2f78c9d1606348c3d48c9f0e121ab62c693c3063518968b88c9e83631ab41b5836303620c84311862509ca29f43648c930c7e2bfc2f082ed21291b261b181b10642188c6e486ad0c4a247c70a462586d60d8c9e28a7d041a1892356c1b106c6188c1908367280231ba0d8c36306ce1ab4364417d93ae00f6105818102fa06c40db856b01f200f48818fc48d93456463646ad86c60dac356915914f51ab63118321041a1ab4312c625072a4294396862f25a91896312820d0c9a1ec43c68dd48d5b0d8c279915913b5188e52c8dc90b8e0d9c19083630c4626cc4de89bf136a061410687912721188e1b38dc906d60d8c3118bcb1a861ab439783928d5b0d8c6e4862317aa13cc1b583671796350c2e38bd306421eac36487630c9605f4404888d0c7e05545e886ad17ad188e52c8dc90b8e0d9c190862317ca304410490110f231b7439983928c47296419084f304161e442e3836717c64a4c52c86230c4a21523c8c20b09e6404436d86df0f561e4432686230ad529666e4836b14be34ec2728a5b22b2296269dc36b1b92297c1b38a550c8a089469d47c185f21bca190ca791b92171c1b583210f8219141b183671bae4e045478225048637cc6e68ea1041608344da4df38c8a0dac1b38a551a7725ac1078d3a9baf375c1b58dc9064229e4121836717c226ec10784f3252629e41908df315b9375e1b58dc9064229e4121864506ce4ccc6eb89b512d6083494989850bc238d648f89c09baf0c84322836b1b9229e4121933306ce04ec52a820f1bae4a4a121cc09048626fa709c62f0fd137ce2f0891f1815375e190836b1456178448f8a60951f07ec0cf43218266197c268836706422a3c1b58a918b7e27aa547c36706d60c8409f8a8f049a0be45484a8f86ce0dac190813f1b9257e43e090850e221ecc326864b1bae18fc48f8a8e94f304cc53c45df841a14060c2897486430c8409f865f0266177c26887c10a02093484287110e121ecc39690011b922cb448f8d1d1a4718fc2f08648982b083473945018bbe14042c4c5ef25a11406190813f0266197c26885010bb24d4c59885e11a45140632f84d11b92140417c8b308a03140439787ab0c9218fc17c8d228a0339cc10683c585f2347a190c36b0cbe04cc2ef84d10f820c8451a891f155618fc2f086490f521c24842824d05f22ab2190cdc906d6177c3e083211472179c1e287a90c9218fc48f8ab6878b37241b58709210a093417c8ab8876f1cb4804434b876e1622190c14109ca177c3e0836b06420d2c48f8a3a86970c0c31f864b0f521ecc384871f0e6a42141a58c1507210c8609e85c706d625e427287c106060c842f393be8643050409e85df07d60c842f384a709ca19343d487b10ec21cac3c6931f0a02159422d92aa86430c841b5896d0cba14d4335824d09ca19142e3836b06c60d9c1c5819f068e3b2c27f8f5f078a168a6ebc5e506d6179c51945eb8bd628e2541d14f1a3d25d697383928bbf04cc3228dc90cbe177c268944e8bbf177c4ba8a829bab189c2b54975841e37522efc36b1bae1f04181813312e625d42ef851d0b16259c2f594f68bbf177c9df824d05f225fa4bacf5112e9375e541820d1bab0d9c6e4836b044a191469dc3471de52a0e0998dc906d6197c9cb8a8309a22842541cdc906d64e5c0998139155229e632f84d08f8304cc32f84d10f81224653c813913b122361b1836b1b922f545298bcd041a121c40bc5e5274d1f061b187c106d60c846df8363112222341b590f51a762f3a3e0c36306d60c846df87c1027e205c40d8a8314f634ee2c694bf0b464e7412991f91eed1f061b1836b0cbe0d9c37f87c106c60dac53e8dc91922083457f85e7261239ca3e0c36306d604cc32f84d11b92375469d8bd0864337241b583630642375c3e08dd589ca2a0409f8bd48f83375c32f836706c60dac19086ff1b921f0409f8dd517a91f062e3836306d629fc52984a71a7e1f0412685870b45375e32f836306d60c840998dd709a229f26ebc65f06c60dac190813309a236c26eac20d273d1bfe0998a77179604fc2688c6e86430d9c1b58dc906421bfcafc85c70c82192c3d4871f1baa04fc5f181852ad937561b5836714aa2a4469f8dd38b1a4f0a37fc321060e04cc32f836709a22f8437f87a91be22c2237fc709062a093417c8cc486430c1c32086ff1efe4e7c93987a90f4e4c3c38f87130d7a0c847bd46ff860e19040998dc906d6197c2688dd30e3e3decab68dd507264014397816d221a1c5c35e832186421bfc16692249bab374c38f956d0c8a05dc0d388d09ba7190439687a9072218943244dc197b637045424dd18a9249b40fa911a9a8305c46a04dcf830a346c09f8c169b9b) (ReplayFast.packedGroup 6 0xbdc7a045bba566068a2cac089058e1d1229fc1130941140e9bc90cb2a65131e845828a84870a64a9042078e3606c631b85a282fb060c4ba403d807a0dac0d88207048600f410381b106d62a9455f858d273a165455e882f10660d8c542817d04a63ddc51f8435006a14fca5f8a7484870be455f42079b9206c42e3803d02fa090c1b182071942197c2638503026634a2281cd2d210e1c3c36e901104122892263cd2d069b06143129506840f06c42e3803d02fa090c1b1820d040e131c1a685019cee2cda263c4c7030a05f410681b1007a0d8c5828e7704860d8c2638185036200f4103813f0636093417c8ca4898f090c103817d041a1e44377434daa0e326a103c65f20ca081a157c2ed04fd081e0be820d0362171c01e824306c6346c2808c94807b05f41218dc906d60d8c1b3865f0cba4194103834d055e00f426389dd048605f4103834d0bbe0aba263c20d1ac200f4112814d23fe2764271938a807b083409c84c7044a0534716833d063a140ca2184e70ed21d8436686df0e221e2401e85ba8a0747fc63c84f11c65131e09c8dcc855f081c6e4836b0cba197c832817d04860d9c112814d098e0fac555836306d6090c0be865d0cbe16548328207069a140c6e48367044a053426386ff12fa178c4b7848705da25fc2c682f9049a0abc8428601111a1c3237fc4e3041e01b4a21813d281d140e51789672bd228d2263c4c7041e140c273813d1c65140e8ff8a96898f47fc4b9434d82fa081c2e38dc906d6197c832824306ce131c1a68503153114fe93387170e5e42221a6caa7044a05344bc820f027a0d32263c2070cbe0d8c83282430b8e131c647850319ca2cac5e98a0e898f081c0be85c71b920dac1b1824306ce04fc106865f20ca08940a68503098e138c71945038cba47fa263cc7b13f22bfca8342078b8e37241b5865f06c641940be824306ce081c64b8b3315623464a8387090e5a28641048e72840f197432f9065040e2a04648813f044a05344f0820923fe31f41a6c4eb1c65081e32e820715524e5c4bd8dab09d647fc54d4207830a081c1a6813914210d366d38a10840f0614253813f1ac2541c10387070e1e3fd436e876723a2140c8f584c708ca01146b6853f0efe1a720bec2431b92171c1b5836306ce197c0be8c7319922a340c290651986541c383870f1fea1b748e891eb084e025422a8cb882fb05f42e383670cba0d8c1b581b1199e31c4545824323fe32ac5858bd313d905f632f836706c60dac0be834d1b92171c121906518de06144f58139041608940a68a8f1c2d0d368328a8882fb37241b3836b04860d8c32e817d09c60d344c586ff23fe35aa4c5d1ff18d51bfe0c28d612a0e157ca448706869b0d9c0d88c7504860dac5498185097e55443b18e6c82fb0d9c1b582430cbe0d8c0be93b31b5505f637f87f50ed21d84366878913ae51f41a687690dbe1c449d99087063605f453b434da88635343fa42b3a50a1fd2121cdc90b8e0dac1b183670cbe41941218be117c629545f28bcb136a082c53e42438cbe0d8c1b5834d20ca37242e383670566090c5708adf15aa2b744c2898b14fb139c7fd4a7994fa29e4a3b8c0894fb26dc4df84e31375090e32f865d05da29f41218c92956f18aca39856894fb2f545e8820d23fe2f342718a7c84870bb410483950e5a1b64104824323fe2ada121cc110486404255bc209156e2fc45f784e718d9324e4d989bf137a08340c283950e5a1b6438f872b1c4204cc26889bb23a2109c379914f051a0d3a159c36b056628aa52dd17724cd0ace176836b12d60d9c6e4822514be197c159906514b50ace10784e71dda0acc3e04beb97c629540c28bca94f313c42738bee94b355b493a9266834306840cf93c7025e00c407283e909c10d361b38dc90362171c60b8c1d06d629945f5820d242e0d8c5ed836b14ca061438f872b069a0d3c319828d0a0e109c8a786f28b2b197453c85950c4714d4649866a8b2b06c452c836314f22f6c31185c7182e06141b38beb1b9230741068595242d34ee0fe819e9927183c37947638e421c943b186dd0ef61fd4377855f247529e61b381b114b229e463a86230b8e333c0c2865d1cda1c9466b860f0cd646ec29a842723c129e652c81b106c6324c6e089e7095a37246508a7915fe0c5c17f9278992729e46e481b10b8e29643118d3b19253736a808e209927324c6964dc194f237240d885c714b2188c1b18dc11942326c64a820d1b9a1cb41ca82ed160937363b087f509c6247c6414dc1a10e1c1c8398e6d030a34b469dc20d1df929e66e481b106d6171c52c862306c6197c099813f1a52083453c8dc11b9e25d2694c4d11a41324e843870f0dba404410489aa98db2fcc5f789b7041a3fea5ebd0072ad92f4e1058139210e4f5c278942e95ff1c241db4ab789e229f252cc65d26bd188e0d88dc906d6197452c891f0cba0d9c1b581b10c464ee4550898106d6083c2788a7d147d2aae4bb84f1146a2a5c4bb820f14fb0bb4243931094f704f46d54a59a6be2aea446c6891e1d188e9af8a928bd71904807432198060fa20d8c88d0c4606c418183210b8e421c38390730bd6296453d900f049e06141a64a7b8bca223252cd0870e221ecc52c45eb8c460c840d890870e221ecc4468dc906d629ec2f5864d09ea25ea53dc623064206c484387110f66)) (q (ReplayFast.packedGroup 6 0x176c5974581962a29ec57e448d891a1602571c5db15c52ce62f385db1dc62ce24cbc5db132d2c3e2ed8b0e9edb00c40108f1085ab09a416a82ba9ebf034c073849e9633179458c4f41828a524278ec58d297d3c4642985d91e1f1ff42cf4f07823e052402b8f069e13500c15f4f078bb21692781c2a10b493bf62c786cc9de7170c2104eef8a3e1982771c4e5165d3b6e25684e09db354bc3014ed5a96246bcaf24381871203a21bfc37f070203a2769c33906fe460a765c03d05813ade27684e9136d2a360b18a8c8deb19bc37a4ea1823e0ce274ccd5f145d3a361f18f909b9b12dc6e6468b89da1a2a434c53110d1050e0b481429cfb129ca4290869cf710ec2ff4e7986d639de055853103b939c694585069cdf14b47e646f58dea19aa735c64d041a1ec49d187b29c7f035407282209c73155c0744e2189fe140a70bc3690a5e51122d4c5570b5137cea04889f049a04cc6f94e11886e1ac26f9d203281a203240fc36b103d379e0078007800e446a6ebd1ab2879375648094109b9f4e4c3fa4a758c1216d200cc01914e92f4e00c8bd2951b006454644bd803212f225dc01909751bd600c86f4945f0064517490b8032242a4a0c0191281059600c81649137006444d4dcd80324ce26e4c01920bd00ae00c802a9b8f0064a6847fd80321ff26e0c019276d369e00c950e9b370064a7f4d81803255026bcc0191e3935d600c94a886e300641b84d73803252f26b7c0192925357e00c94ca891700642454d5d803251026adc01922b5352e00c9226959f006491c49578032473210ac0190429254600c915c9263006486d40e9803203a2496c0191f0900d600c8034922b00647be49078a521fc2480c13f027626da3f8c0190fe123c61048394917f17c48f148ab86d214949004869803202ac9018d65279a41740ef485187220a34173888a909b134cac048418b2653ea41fc60f04e9207e05582c0900300641be94ff2a1e22aa3fccf911f421ac23f8c6f521851fbe01e86608fd718e433486008fcb538c85147e18fc20d6caad47e1886e19a430147db90fa3c1c31b8523086e01ac8d285188faf17d42cf47d1803212ecaa6803485eb147c17a47c38be218f234ac20d13f517c600c869485eb00643f786f505e915d62a9862485f7183ca8c42f58a8a485211bc5230cc1053e307866a8297148456740dd821e4e5200cc92d0be20062067c301004b04cc8074019803208dc1a14019829e24b400c884d117e1f443f5880109ca50143e185310fc9006645f80188047363c6c082711b35006691782370a6a0bd44968025122a0374067822300321f0c3f587db0fae37143f84019804600640a58950804b0dd401242f5804a19c47f4423786f2009206fce3f1a9609cc71c40678a4e43ea031d4831ca101860bc81731c210096030802500c61fe2032c2d11abe05ec0b88d5b04e23572031c5f3068d01863f08067046e0374067806300c2019411492d310a235d46b18931103e09cc76c4065a59621a406e80cf00ca0884295836b0ae90196033806100ca1f8441f806305da357c6b7406590d21f8403387f900460bd4032816b05f6037c72890fd2ace0d1a17dc067046e35ca032c06500c63a3474542f590d2019c41f82ed0fc205cc0bd87f900c639bc420834681bf1f84033806501be05cc78682731e35037e03280631cf209cc73e4025804a006417d806700ca018406780df05ea095c6bc481f804622fc91542fb80ca018403380df019e0bec3f087f9107e018c17683471082207c47894549083037406782292ace08823f0c7e10ff217c41a347e18fc2210447bc5f32a910f5622e83d490af13f421e4841868e1fe2033c8f7046e019c42085f310ad019ea63806700c2108247bc7f90c8a0d1a2f5c3010bd520361b580ab05851fee05c80708ff3053c3fc88bf0fd51fe63fc814f0fa11fe60a790cf120e24b442684bf00ce019440087f9101a23dc29a89570c8218fc3eb87fb120219a42eb49578c961ea43d8872b0f1a24543f884a709061f9247bc8f725e61f5c9e18d3e920f433c0a78801245e50042a4884c829f018c0308023003222fc0a7815a91ef019c032806326a21382478c8bf25b520fe41f8da7120e179c97688f100ce01849178549109a22fc47b84e50c9a1ec43c689570ac9369e49685f09af7183c2eb4d6d84fa36426b5c66523c535361838303178534a629692fa997317cc4a1c6510cb6250a649c5f30b4916862c882390b4131d678492711a4531b68b491b297a7023c9cd4b05807a0b0a57fd3d107192b56adb83cc8b87170c1504aab810a022c6f34a9b8a1a11e4a694a8d89ba367c31d8a2e950b116c2449099013529f60448085011637fa514c2ed145129d67be84ce945f51ac92248498766172e97487428b93130421543cf898201241e744bd8c7a12ee25e84bb0069170e0288fb301a649642e585c30b92167a2e5c8490806172a424c0511f66034c42492588b9701447d980d324b2172c2cf4a0f819a3eca29fd18701ce14fa4ebc5f322e1262e6fc85a292f701cc23d91e292eb082c542488d8b360a5c30048498bde4d0a2e2c47b2629100e20c965f0b8a00cc20180d304d120ce04390de905f07ec1ac8d7a8dff034407284a08ddf212432346cd9b8e3ee2312c4b509b516ee2dd81d68bbf3f1c886406f807603d40ba806e8b8f) (q (ReplayFast.packedGroup 6 0x122c22b4d9f8b7a367a828c091011a033406c927ca09f41d481b5047a3ea4a7c30150459f064f1c26d4937926e13626c6cdb71b1a09c46cc503985da2e0a1eed5a50c1e0f7281bc6130c2203a217ec05505f939d62798e74a06b496ca6e503389da27827becd111a0a139c50648d191a213cc7be502f8c1e0b6cad45029851a109c8a75023886e148caad85190c6e198c79c4bd7891611422d8c20d17ad168613585b10b4140562ec9005a2e22cf27fdc37b247d103e248840e8a9f19bc30795a9029e0a542a74f978a524dc43f84f89871603a27bad1190c313d96066807c9ebb11ec33546058c0a17fc309923e95c72b8c3024de39bc6562c001454f8a9e0e3273dc6010c06166421e43e1884a0f8424f4d8b9b1627d2487c90f012217c473d803498ab121c9554a258c7e190462a49f3944a27cc1078aba952713bc5cb49f393e62894549435f83f60d7a4f4c9e913013cc69fb8454854b16641528f309e6b576415d42df8c0a0b7c2ff4cd39eea338a512c20b0412334a4f4ca25041a27ca34ac69513d13cce30894869e6310d43024f1b88f24f4278cd19309b93c3621a914e9c3f219470f4da19b42136a65ec9cb04b6282262bccbd18ad16162c2857f022611cc24e4f05a7ca00c42214e9183fa137a740d0c308ea3e2270fc5931b9934f62048d3c92fb096c4be4df39bea34f41f98de3000637cc0d48e1e9b9b4ed46e680349cbb47d494f88a69c63397472f83f31cc538be7488d529be738bc1f98e309b4b164c93b4d479a8e09c46a44da181ca1c126c8c4871645363e23f93d09b17121c50345b185b616c4a9043f987f2362238dc71b2bd624526c1cf2702e639fa6b6cd8d07de362a65eccbd1b1e10247984cbd881a10046c543f99e420fe479242df85be0a7a487c6010c06024c2f8416b82d6243c6c182771e1905ae78d8d6d1e09018e0b5827700c505ae725816b1d01318e7cf90fe98af364479984051e6d22e66c88f3307e63cd21ffc3ff18ad113e22788b91e32369262bcda91eca0fe47ad48b991720fb46d045ad9eba3cb42d68f6a986f535c19c4c1babd6318a5b3d0851855006600c951a95f304cc4ad4ab98122023493d4a73abbe575400cc255003129369528d88947b09343cb4a158a46306a4e9c5ef1f2d24de9ea84de8eef55b40d395b0819f1ddc06789d309da315c8ac8c4c819f1ddc0678937142a139451187ff0fe214a45054937819e456450540cf8eee2cf427680cf126e331455682092b6124de067877709e640fc3208b3d0c921ea43848ffb1571033e3bb84f309da033c49b8f071a3d033e3208b3d095a14bc26780cf0de527c64dd84e5137d1dde3bb8b67167a1ddc4e98af9186e19343d987350f621b2c3d4870913e229cc10488f120461bca4f8c77713a61bcc4f8931918ad27c63bb93f918991dde3bb89f113322cf432086470f4e1c4c3d48709202a1bca3bbcdf30eee2cf432086470f521c2452647779be632f401e8b3d0c82191c3d987350f521c2437988b5113e28f48488e7300ce1dda6f9cdf3197a2cf432086470f4e1c4c3d487090de62cf480a8ad09be71bcc65e8b3d0c82191c3d987350f521c246f993d31a062cf432086470f521c248024cbd967a190432387a90e121bcc9e9889f28123314099824d2bbe32f2811c139063609f40c050198b1649da80ac641281250941389452a01709349f35007901a037440f4f418bde3d02802d409113e0934099852f2a3538e616093e305852a469d98a909bab051c0a287fc97cf096c5f34683890e2e5a2acc5591c7109463418250920324046ea8a56828703f40a14fd9a8163f62526ca4d0de53fee45a86f29b03039c6c04fe581da3f9277ec58b1df931d631f8c749fbf03047ef4fdd88be3f727edc0fd1fb53fbe2f791c48f0719dc3c144338a4610ca5f4c11117d12aae0438aaa9fd300c49954d8181b636027f2c04520a90fee0f483fa87b705e41ed4fdf817e40e2002c1e900093f760f491a09fb711748ab40178116005a35ac1790d693f5e7eb94c49fb34e3c52f4a4da86629327ebd4cd28c213bc5cf4615804202a49f9451f8c2a366a13dc51f04f526ae27784f5135537463378dd0959f0e1c1c28ace9f8b0f8c256861712b53e9e87095ce9f4b155c6cd4f979f2e50648e242fd856a0bf27b7c549073a15f251dc5db0bce28ea59ecf6f0bce176c59e4f6f923e3dba4e8cae109ca2b724e6c9d109ca13cc4e64f9b891e125c6cd4f91841615aa57fc47308ea2bfa7c4d1e921853d061f194f10b1650b47cb4bc58c822f12631c6371e821ff24e8c9d109da314a605d4171815315663184e518a93e1601884b7292d3dfe02b80349efb13b45544f099e120aea7bdc13f250d3d662938fca9b47040c15f43ff9b4636941ff8f589eef041ca014f6f8bca179c58d4f078a561fc24a3c549128e366a779cfbf0cd5307e08282ee963354848a78ae38c2210f216ad25f05a90ae677992bc82c31e9415c816094f7015402b81e0932f00d43fe946a84bf097c7b7892d8bce2b8a12fc6450bb2097c256895b20ca167c29786390b163c1c60f425f9ede2c6442985d922e2265c861838b071224b412f8618932f3dbc59c85e714f650744cb4b0f8bce2c3a7b9d45904ad3dc62a9852123f52c667b78b18983f0de460f4f6f8b163b8e2ec859e965f14ac33b8fe894f7) (ReplayFast.packedGroup 6 0x60c0c28d310a8a4cec7368d248e3b1c7469c417d82fa04cc84387070e1241cc3968851228d05f629880ab06d6480c0ef820502f91c768658389184208dc66a8f87051a1c7459f50cb957a30848659125147234c2865cbb30692258468a84332195449661087211fd6421c8428d15026642e412695de9f0f2ecc1b5823712c234542c68f0d103e222c9ce85311abe273431e909b1f0d39b6a83870720e639b40c1818525c634c2891c48b1ac908de11b8375194508de8918abd17660d9c3388c211a72345411b87a522c234c469a8d251ba60c62891cf651a2906de09c88b5041606da195c6730afa4b3c867832b22460cbc26f51238ce615f4967832b2237136426f84b903b13d3e79b8f4f04ee36d288bcce517e204fc54c432ba66a195401884b709b607cc1958166a2271444aaa47bf8a461efa888c1a91c09442653d82569fff479c8f54f6586d219c47c74ef785f251623fec7fd0b453bae7ff90869dd304f427383b718cb1c243b08c649dcf19b48cd4ee58272082ca814edf849a45842644c65862e18cca104c59841a04fc9d5471d8e3a451a4eac01b1ec9273612a825300691aae4ea89cd18b2139c632423d847a1aaa03bc0f500ed3a26117959904e256ea3b1c4d30f750d46482863900e50c66181818506321d8c2138351051a453a743d3ff24ed0c6609f818506321de48e84d778fb6163414c939d1e1a35744828d771f0618f2742ce8509e613b45964e85932213944ca49d5939a2752705cd63292a4cda6c2c0d301a20e3230dcb1b219e36142fa95a50c1e3bdc70593e72482186c7724e0ba19e36142fa82fb158936168678b1d200a3bd26b1c45b0f6935661ac921888d31aec3a084691b0a4c2a6a2c03f00e256cc07a8ede9a83111c33049a185da26824d3cd631c1635044d381771ab135067058d411a8937be1768b7c9bb737bc7438e891bb64c9c7424def82e23bac6f78ee7264e3ba2882d0b324510196032816aa20738e48c082ba92fb25f44b650cd81021b0c084956283c3078486681de8d531aa4071909aa1ff154421e50fda1e241ec0404ea1848a05246af8ea08f431e8487bc65b24c943ce79084691e5143b62b982228ca717b432950ebabaa435c0a940dd8582037416150e9abaa438a7bacf75287537d66f18de907de37d2871c2f91c7109a692f82692652034c78450df8c6e163c5514ef981ee3be286ec367073e368a86dd4f1006a09542d24a13803e095405482f914252a8e6af8aa30069436612a93e6a1af18dc9ce8914a1a709149514da39b463c22868c52327d543360f886a8a19716349ce806aa19319b47ca50c5861a4ec2257c4af2852474a79cc58d1e71250623b89409fdb135420f41b79fda06da85ccd25027e2af285ac1831cd942b65d2813f149d3cc67988498a14b061460b4e31861a53e2717ce311c5d428e0a39490886b10d49e6509f8916107a84ec4311db12f5e786843505620a545eb5099821a115a84bc297103d425621a8034a04714c41b28661032e408a28cc525032a1462819c4350b3251ba809c49320253d769f6901c9ceb05947ae49f193e213b42798c08959f39d48198c9083b742bc99781da85b7569416d85d085130d8c14c82890152028c786808d1aba0d7c56790370862180a848c593211b183cad283e326d1422e33b8f33128d420e1b3907f8cee3e2a831c73722151f6e21b80730c6e1f6a2a6c66f0a990db601e836c9b1b363471c454d871640dc335854d0701153e17d854ea0a31ec4277931c9d6f3adca4d48698c7e1904538480186d621a22cbd36727f1092e2cb824a8fd70d9c40042b98bde0ae2065c1ed01951f8629695da8fa30d5c3f545198a321f423edc7e10fb51d8e09f87629b6306946d84241834a090279acd9b0aae4f42748c6711e6536de2748c489a270c041818ae89417183c861490dabc6154228cc08f01261462264d1b7099113361b592c8889f113c48644c98992418c1b58e91099a191468982f90b4641442c88a0b02c653743fe80a50581344e1c184cc9547058c3064a8581e62a12264c4cd09920be482a86f31a2618fc32487a90e122a8c4ad4d8d80a63cd2551c133210e0e0c6454a0b868e3342264c4c905f2282a264d05505f22a8a119c4c9263e08cc681c24112f12a8e68186f318922a8a6bfcdb71b1a35fa6eac6371baa5242748c3790999342e2c785a299a318dc6684a0b9a0613b45054c4da20e262a125c30b0495288e1b794dc8f833a4480e44cd899a0be462647a386ca527a183c30706a113363d184cd05f2033c2978fcd17311e8e17c8d03099a0be40678b2f0f4613942768a228f470be468190550c82191c3d487c10602168c2c387a320fe0be42538d0aa0ff418c266852505f23f34067505f86d219c49644c49827e49849c18646899b0be462682f9099a340c82a86410c921ea438487c105f24afc55144cda07e417c2668c4909e6272a266c64120aa19243d487090f82168c31b84cca0bf415417c864d0f521c2482f507b82160b0a831c2f91731417e3798aa3189a22d45054a9395262e1225dd04f114d01ae21b806b052e00d425d8ff9238d417625c94aaa0af0b348794d7b8b1a415c6bd505b8b1a49da82cc2f9019d415e2e08fa1114d3cd679a82ef01a60a9a82ac5d926a62cf24a2c1ef1289114e8c3851308a540e681c8ad2a0a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b740d38e41024653020abc079034a20bc02d407992023c942e28f2900f21ba476e816f1bf617140ab8f288dd3240479285c51e52117c02d80eb01a215840f487f71cfe14ec39486e9042205c4793416f80b603440b787f782520cd40b3416f92023c942e28f2902063b742b081011b1234540758e7f02de1754372907d1a8a3c7a3d6c11d1cfd1d5e0d687568b8b24047928f1f0fee17146c495b30d221d0435d856d1e42135c3d68e7e8d470d4c27e8511266e3c8a2e2c7f71e3e34544808f2501d6040408485c51bf63b7479084d71e4e39fc2b181e718423904027884b0d421a8c35f876f0dce443427b85d51d5212fc0d29386909724048d38f248fef1fdc0848edd0b8a3c8426b8f2702e239fa2e2cf1f020237ec02289011e4a15b43a187510d3e17123fbc05b0fee04a419a91788fef3c7c4808f251b121fdc790856d0e861a7c06a80d101a605bc4ab87951bf51fde26b8d828f5b016c886937f1d5118a62b1817b21821e4a02dc6291bf6240479281051e2e016c31086691e5918a63148d891e4e016c4808f251e3e1eb46c1932715791eb63148d891a2a49a23abca971c8118a6793805b1a2a240479280eb01a204040848dfb1dba158c78f8629034a06b40d48e411d522a5c1d486a59e4613f422d9063266d18a60808dfb12023c9478f86291e423c9c0848edd0ac6016c68a80eb26f61a8c35286e70ebe1224063913b02e2135c73f462992023c9422e81091dba3c9c02d8d151fb61d6c3ac906b0ea21a7c89a85c5820237ec0848edd260e390407580d1013217140d281a909fa173e1d48ea88b8b03ac068930701324de463343318e8215b202dc9011e4a3ca403c805a821718a479540798aba3c9a02dcf2900b63c8403c8dfb02163b740abc1091b122404792845f1a2a03ac24487590d3e1e52085c08500be2404792845f1a2a03ac08580052215042e0ab89011e4a117c68a85c51b12042c78b82c71e261fdc3ad875920d61a7c19895331e450cc607580f11e0208ec198835b122602722e2c9011e4a117c68a80eb0b9e00e468a907d1095055e7968bef1e2e042c087805f02ae2404792845f1a2a03ac30585cf1a2a41acb1641579b1200e476e808512023c9468a80050d22212a03cc05b1e423ca403c8f23077204046c489011e4a345478f803f1ac64aa43ad407992023c9422f8d1501d60e8c4808f2508be3454075848902063b7402f89011e4a117c68a875b0eae41ac03c9355000901e60828f1701aa0b2c1638f2d1e2617ec03c8551087d01e60828f17058e3c4c1658f2d0202362448081571e49016e4808f251e52117c02d80791e460ef46928dfb020204146c48f1705960b1c3fb8f2d1e261d6c2e2907d02af028c3d68f1f1232055a692cf2912023c9422f8d250d4a1d7c3fb4d259e52016c03c8f23077a03343ca8d890216042478b8edd05960b1c7968f130b8a17ec7e980f1260e148c7808e412b2e08ec7bf491383523aa203cc9011e4a117c3fb87590ea201e2425c7931e4d01e64808f2522ca3c7a02dc9011e4a3ca422f805b1bf6040408187f71b123b744808f251a2a03ac4b080788fef34544808f2501d6122203cc0590eb61d5c83e8005000201c202dc9011e4a3ca422f8d1501d6021403c8e7f00b607bc7d1407992023c94794845f1a2a03ac06a80d3019a01e476e81092986362402c80390fee3c8c1de884b10663aa488f8d890072345407580cd1232244c8504a85a2021a4a489c12709aa3c9c48581791c81212e68a89011e4a03ac88547f79b1200e44808f251a2a2a1203ccf2903d202144808f2508be34540758fa3040a345448080cd00b236240858913083201e4793857d0fee212c0bb8e9b291a0f7c26a8e411f822a8c80b49138afa244a68ac9011e4a3c9c66ac4011e3d328e78b86211e59319e7208a971e4530860d69041261d2fbe48086211e492ece3108f16967f102478f4abd89ae3c8254bc1a503523aa4090931a92c305ec79349019e4e04340838dfb02223b7478f8d89007210243c986930d3e04346c481071bf6026e01c80eb013521461ad8f12901b3b746c4816f02ea1c1472048018cda4a6a38ed3b9085d1b569d4944e8c33077c14693dc885f1a6421785531ee9165e0fa82288a7b02941614453814e115221ac24d20a90f0e0998d2901c6424a1b9c90113ee2a5c09c8bee86bb28d456e8139132104c671f853d17a6439c09842d3a09e1862071c0e324060dac73b8121011e0dcc05582d3103e222c4e690b30daa40742cb922a85a7038c901836b1cee048421a808f01560b4c4e686d5279a15441ae93e124310b4e071920306d639dc0908435011e0b4ca2c87fc85a72034169836b01c639dc9018121086a0dcc0cb84532179038e1e180e3086a16348834435886a16349ce9075139a425c01a40e3a946038c1b585310156077c1e190750b1a2144222c12f1ff10f0ea51837329724f3407184451aca0dcc298887317d2065438e40e386e64f3401880210786038411480e3254e2002428c3730e3b27348034545aa0e1c1c7fa907323a240a48ec42379766151411b8ca312c234546bb8d388a8b08dc6518bb326ce34e211bcbb30a8a08dc66a8c2102fa34522a2c23719aa1c746338c21157a151469a820d0b620e4c0c2872d1a621c24843813312be42e22a2cabd0e3a319c61091252ada) (ReplayFast.packedGroup 6 0x1b048868ea901d64e1a0abce7f1e3e07341f580eb00ee362401f822305d61a4435d910d02ad0bae6c4807700ea2f645188d7d20da37ea111cf1f007e07341f58077034a3f946fd81cb03823b7475491410f25079e04d8dfa83bf3c7c7938f25039a0fac0f38f2903be3b7422f855d1fba03f43b8875d0911077e02d81df1d5206e40f8822283bf079c7948f271e4a077c73f845f0aba073403b81ed221a091c36286c11e421ca434b853b2b6613f427f8d891e4610648b88fd283bf016c0f9807b0446077c6c441e783ce3b7485b805b039a079c76e82eb1cfe3c9403b8d892b661a4435d87370d4602720f3c1cd00b6079c73f82eb80f657220f3cf251e4e158c07e81cd07d6079c1758ea9024207f49ba86a503390bae79281cd05d63624793856307d603ac03b910d048e1b14790877308320f8c27d8b391e55079e0f38f251e4e01dc0d2913b0dc61a7c9bd8dfb038236e475442eb83ce3c94793856301fa07341f5807700b600fcad986290d360e3c3af87b5132a11841768f2d21aa3c5a123c5df0ad9077e03b81a50396077a113c69512e5077e8bd8dfa839b03ac0e6944f1e4d07360e686451e4e3c7c03b805b0caa19d47d58f250802077c6c495b30d221a5c3a086bb0e7615b427d8f210ac6135c76e8e7f03ee443411381b91d510736322805b0caa196c32e8675039a08a6a848d88839b3ca47938f1f00ee016c01f8409039a3b74114855d1e4a3cc437f81cb222908a603b8f271e3e10244fd41cd8abe48d43c94157a70e3aa2075c0eb1b1207347928f2702ae39fc66a84bf00ee3c7c8fe95b30d221aec1148563048d08a603b95712b6503ae07581df80b654220abcf27039a3c9466a8f27039a3c940ab8f2101d601dc26b8f290aba27ea0abcf27039a3c9425f83f505d6077c2b18edd02ae08a2175c4ad2035091e76e910d06a63aa20efcf27039a3c941fa80eb00ee27ea075d1f3039a077c0758f2122b20fac79284bf00b60bbc114cdfb1e3e15b4022884881d745641f58f25097e01dc20c8d891e3e47f401f95b31f421a4c79186eb01d5077e0e691591e4e3c9403b8425140e158c2ae8edd1e5207dc8f989ee83ab56cc1da95c6839b456424c81cd1e460fac78f83b5097e01dc83281d51bf601141e587390e7e1d0434d953317b23c8420b8d88839b45640b7c05b08de127a078d5c309f103ae1da83ca813b4434754409b8772118c41b8bd880ef016c03b8edd01363c940788d891e4e360c0bc81f31c8240ec04e80eb04524034a2784ad1b024f02075c0771dba026c79280f11b123c9c0bc8e411b9607347cf409d80ee3b740788d891b063c9c0bc8e412076047c0f9809b1e4a016c0b7848f013a023c0dc837f0335027604e8f1700ee3b740788d891b0607cc04d8f2502de123c02d8d4b1e260b1c2b98f290ab63c9c0bc8e4101d637ec07680591d524b8c0658f231fd2103a0b7c0771dba03c46c48f2702f2390402d8d8303e608a41bc903a81e3026c79280771dba03c42b98f291e4e3c7c03c841b082e3cac79095390e861bac85b90e11c82545c780416da16e3b72078c0771dba03c485b8e4082bf05340a48125099503c679380771dba04cc0b68e7f1f6e4c0c078865b0a623c9c6b486551ef903c609980771dba3c9c0b68e7f1f6e016c0f992d92aca03ac0ef8379235503ae03b8edd21e203aa04dc09b21e203c20abc053215503c604d80771dba03ae0758e41204a072c193805b01e207cc8949083044503c66c18d888137026c78f40eb82ae362204dc05b01360fac20280811b11026e04d809d80ee459c76e409b813636246fd809d0d421e5204ecd8920d641f45e3891902ae390402b809d0ada3c846c184d5254d0276720811f1b05026e6fd80450136006c028804f1e023904075809d1e2e3a6c07880430d420054954409d808a01dc76e809d02be1cf41e884c11e4d057e07980771dba1a843ad937b091206940d5855b02be3aa2087c3310e7103ae02d808108323c9c9938f20813b118422f8f2d1af23ca203bc05b12c2362403b8e7f02d241a4720409b80b63eca03bc0771c8205dc793407980b6020203bc9611b1201ec02dc0cd01a2026c76e809d1bf604046c4810f034a016c0ba880d1c82014c750405b813a37ec0808d8900b2041478b85c51e52026c76e81e912023c942b0807908be016c68a80eb01a2091c789816f0562246403b86910d2e1b9c6ac82131d520bac419424780b207a42b0845f17ee1654373907d04260bb403b416f80b6034c1238357053d043e04e816f1bf502762e28f2901363b744808f250ac2117c68a80eb09121d6434f809d021e390404d8edd00f203440d281a90b9d043e4808f250b8a3ca404d8edd0ac2117c68a80eb008206b4a4580988137043c35080d101a603544ab8dfb0212026c6c4410f821e390406880d301aa255c6fd81091b12345483e8bd902af05e4793410f81a2034c06a89571bf604246c4803900b618ec68a89011e4a0334091810f12160ec478f91a72ad20f32087c0d101a603544ab8dfb0212362401c810f1a2a03ac48c8a85178d01e62e2805b0c7613f403c81571d52145c32f85230dd237ec0d481ab1dba3904084810f0fee015c48c82c3158d1fde02d84fd00f2055c75486e91bf606ac72081230b8a4cec89546e98b8a016c27e815726763aa403c81a50206)) (q (ReplayFast.packedGroup 6 0x157422e81ef0131088e0f8952d1f7a3edc093959b12a503be0088e4100823c9c03b80ef03d206b42af915283cf3624076809683bf3bfcadf841522e1025e04b8f22839b1dfc3a0845f0aba3c8c03b847708f63c84796861d2c5a16bc1ea84fb0c16192429c83bb10664fba04bcf27012e3c942ae8d89081a117c03b80111c8200ec0e5c3a300e1025e7938d8900b611bc0e5849f0022390401d807700b611242238dfb1e3e102404b81a5035a06ac76e8ea92a564e120e5cd890ab63c9c0088e41007601dc78f8409098257120dcd5c100e1004e7928f1f0026100479340139e4a3c7c03b80111c823c9c9bd86a10d6e03cc260912f002617e20b7c0850022390403b805b023207bc81e930d058a1af45e9869f260e3b720b6d3c72642068a0abc0111c824c3cadc86bc82a34c3c73f4125802239040d3811b00ee3c9c8978f1e81f7016c6e480fb05ae3c5a07dc1e500b637241728f2d00ee03ec1088f271e3e0044720811b00ee0274897855f0d663ca43a084d703ce3c82091c3db1e3d02760088e7f1c82046c03b8f1f225e44fc359409982324bc2027cf1f009754e4a34912e807f56cc85d8d6280230264025803f1cfe047c0088f25207e4cf46c4816d02ad004604c8011207e00fc73f811f1e3e3c9c025933d1b1210240dc401180223c84238803f1cfe3c7c793804b0132156c03b86970e76013c04e903f267a362420484fb024640147954123809600fc73f809900223c8481f83e9023e16f44c5409d80223c840258099077e054c0a8404f80223c8402d804b013212441778dfb082a3cac42986970dce41f401f8e7f0ab601dc0278edd11d23aa426b803f1cfe026445682c5023e07e4acd804b00b6004479084151e56214c0278edd082e362424882ef1bf603b404280591e5215fc0f4874508da1994796404f88e207cc873903b0ae615dc2bc83771b5d00fe0088f211e3e012c03b804f0062048c09281211d5202740b78d89007e072c79281cd22820baa0e6c471082a1eea0e5c16f1b12013c0908ea91e3e01dc8a095b2813b0494091803100223c8478f8f2707d61004203809c809f3c7c793805b009e0fac2048228809f013c7548f270132156c03b805b221a1b1436087730d2e13dc25f82230373012c03b8bd902af53046fd404f8096013c1a991fd0299013e0ab8f2700223c8478f804b0132156c03b805b1dba15f40278d89008a1a5c39d84f7097e0532027c04f22d9055e02580990b06054c0a64045807e1e4a008c099207e012c0228dfb0022103c73f401182aa016c02580451bf650dc1e98f1f013201dc26f85430a9600f400885711d52091c792404587a6012c04c855b00ee06e479280451cfe137c2a1854b0ae60ea476e81cd1d5101160228099012a14a40ab8454808b072c791846300b6012c1778dfb1e3e01141d98f2707de2b548aa41cb80b6012c1778dfb03723c941e980990ab601dc0ab8e7f039643cc2b98edd039a568c75441cd9b7223a20abc1b91e4a3c9c78f83ef0096026403b933d1b122f6434887412a723ca42b982011dba1d5c0ab41cb80963c9c78f83ef0132156c03b91550e8e1b0439d910d09f63aa426481211bf106e67938f1f07de02642ad845d01e63eb4244416f80b641a20b6c0771e4e1034934409d9e4a3cac23887ba8097026404e8dfb0096072c295931280973c7c04e8dfb03963b740e08ea903ca02640d2855b00ee012c6c4803f01ea0844372907d00e201ee2048f26809702746fd805300b645b404e8dfb00a6026402d8f2123323c7c1d98f2700be02746fd81cb1dba070475481e5010e074c02981a50132016c058816d056a493c2b88f011e263ca402582312a721d0c33e807b0f5905b62ad80771e2e03ec10886e520d654e42b88f28817b0ff4793409d9e3e027407680ef02da362204ecf27034a016c04e8e7f017a055e02280770812025a075cfa109b102f603d8d88813b01140d29189034a02642ad80770d821b9c88685d51d5206e476e409980ee016c0e683eb03be3c7c0758157034a05bc2248dfb008a025c6c4841b082e01ec7958f211cfe0ecc04e80990d421a7483586bf08d2483c8868f291e5a3aa40e186631a8102760e681df00ee0fac0ab81a502de03ac2248dfb1e3e011404b8d89082e3c84793805b00f639fc05e80ef25623b743a381b90d8202720b7c1df02de03aa0abc0eb03be016c0ab844905dd055e02d8157044741a46c441e788d64ac20abc1cd07d6088c6fd40eb9e4e0dfc6fd80eb02ae103c0f3805b02ae01ec0e6842106fe37ec6c48f1f034a072c76e83f709ae3ca2207c11f29810dfe02d815700f607346c483eb044701dc93441e780b6055c03d8d891e46077c0e683eb00ee105479081e71e4607340ef84151e42118c78f805b02ae01ec6c4803f00b2022c1f5808d044606940e581c11dba3aa407a879307ee07943488f290e9e11cc1008331858a03a2111c05301d63ec40abcf231e3e077c0e683eb00ee39fc0ab841508363c9c7908d89007e026ca998dfb0e8e1d2c360869b221a1e4c2818ea91dba13f40f8801082af3c8c78f81cd07d63c9c0ab8053009e015c6fd8d891afa3a520abce7f1e463c7c0ef81cd07d601dc0ab84171e4254cc3a187470d3e1b048868ea9044606940dc81c11dba37ec0229304844701dc0e683eb03be105c79095330e8e) (q (ReplayFast.packedGroup 6 0x166793805b07d62cfc6c48f1f080e3cacac69334809f549c78f404580b2102407a90270089002679380051e4600447208f1f009213041da80091b121024ae38044801300447208f271e3e1304794807700b600247968fbb12a237ec04792fd02363aa2004c0111c823c7c0248f290406016c00484731a963c4c10282cf009e24c4047808d1d52075c3768dfb0f7a12aa027c0051e463c4c78f8f17009e418478092110e061d542a0404f9e2e187c7954009809a37ec7938f251e520044720804f1e423c7c0049526809f016c04689511e5a080c23e80e905ae2eca026c0111c8206b40094041a6161b143a59154800b3c7c02681a5009e0ef423b8097000a3aa404e8f2903da0044720811b008237ec7938077225e1acc35d86cf161a062c73f84fd087a112479283f1016d01360208dfb012e013404e8f29000a3aa479380111c8201dc02d80af08923c9478f84010aba130427b80111c82046c03b876d0ed640c435d912f161a069c05c404f808237ec04b804d1e4e0044720805b1e42013c05784491e4a02d478f404f813a3ca47938f21002239040028ea9023601dc0d2804e812f027479480411bf63c9c2138d89012e03ec07b8f251e2e11240ef82fd1e420ff40088e4100ee132478f84c101e254e204ec0111c820014754811b008237ec793805b013a11242258f251e3e02c405580b31b1203e435a81a71dba07dc99140b3813a01046fd8f1f08923c9479380111c8202cc05a8f20817339fc05bd01f1db902ce04e80411bf602c40548449077a02cc79285a508321e7c99a8ca2816702740208dfb016202ac2248f2500b641b4833810b1e2d02c60088e411e4e01046fd809d1e3e130402484491e4a10040028ea9023601dc02d80b1015a069489786b90e7e0f42058c0111c823c9c2608049080201dc0268d892b661a4c37583d0813b11e40088e41000a3aa408d80411bf63c9c03b805b1e3e027405980b129ea06940108d89225e0f6c21e86b3017213f48a5409d8022390478f804908f20014754811b010e01046fd8f2700ee016c04e8021009a015421e94631b123c0427e80590812173476e8165058a0a54789823105221c0483e867f2b660ecc79281df1e41027678f80411bf6016c05781a5013a3b740e880b6813b00447208f27000a3aa408d8077225e1adc0f283f11e4a031c100809c816f0dac3338660816b043ca934005808237ec049805b000a3ca423c81fd01d202d40d29375003a00c405687b912a222a205ac0ef1e4a3c9c0208dfb000a3ca423c85111e3e10040088e41098201240fe805b012603a403b80b51cfe046489786b30d721bf43a0873f2a6e3c84b0a83cb002a02dc69d81bb1dba158c0a140b7858a0d2414d828f1e2502d60028f290a2211e4049805b024e068c8bc83091da5002639e875b1fb500160778f25008237ec79380111c8201dc2ae80b5016e06ec76e81e901fa084437286bf161a39fc0fc8f1f01fa157403b81e904221b943b786b70dc2024c21380111c82016c20085d30012002c0e68331000902de05a80411bf6109c0778f2501f60134793855d0a6a004472091b308963c7c7a884c1155215f44a9857b0ce6088c5448aaf146a39fc17685e703de3c5c795879f1e4102d60778f251e4e157422f80111c823c7c02484c1080202d4244875b0e7a0f4205ac0ef1e4a3c9c0208dfb034a109c07d8f1f0802004472080490d0a157422f818300ee02dc05a80fd01fe3b7478b8223055a41b473f8f131e0208c44a284a91ce103ee6c480f9012d03be0208dfb084e016c22480ef1e5203ec2858123034a46cc9a58d89012e03dc07a8f171dba0e9c15b8f9f2709048e07d851300b601046fd80ef1e5211247938123032207c48d98edd1b120fdc78f412381f6142c008895f00b601046fd80ef1e5211242378f27084e39046e48123236602bc9a594031b12025c00e8f1f099203dc0cd84c1155e3c5c1b1919724ad048e07d805b008237ec0778f29089211bc7938093084e06ec0ca8edd024610fc0928d8901ea025a092c04d29ea00d4172888c8247157c0088e4100ee0ec41de8f1f1e4213041f7845881f7016c0208dfb01de3ca4224846f1e4e004472080772a4a3e8421e81bb1e3e3c841d88edd09820fbc21540ef8892024c28881fd222608ac01880210b324074058903723c5010679380111c8201dc02d809500823b740d680ef00263ca407d8ea903fa372478f84c102463a7473f41238a2254b40b681a306ca46e47af40fb80823b740778f29002239040d680131e4e027410080c70d6e0492063c6e501f50106213804103ce3ca40fb805b08f2362479380930022031c75485110246004c0d28f83033a067c09683710261048e0498fa517d1031e07680111c8206ac09140418082031c03cc41700f1031e02084770022390402d8f25002606940d58ea904462f4c73f80c71e5214441c28d3a818f03cc22f816e80833c8402080999e4e004472080771e3e256caf840419e423c9c0088e4100ee0fac04c841b1e3e3cac26080411cfe031c79495390e861d1c818873b260213e4754825f2355031e2b98be91f6e19649819005142d010679083b30022390403b80412562031c98686bd0dd60f3a020c4c10082172a0f7cb0d1f8e54e204ccf211e4e004472080771e4a004c0d281ab1d52088c73f82631e52) (ReplayFast.packedGroup 6 0x347431f86490f521c246e9908480830e0c6488c0919fe229c2139521051a16345cf892f01c63ce4996939d155234646af81850c7a47642528ff680772c5c2738b12807314a42644013808200ec71885a5002600e47b689cd04be4b3c5694039809600ec002831d00120fac6d48041007238140228f3a809700ec2d280131c6201547874039808200246d4803b0b4a001418e83eb215238148b88f5700722f1c06286910d263d1c82686eb0592097400a83cc8083010401d80091462004c2d2804b29e23f0485f84d505ae460c08984228097004c01d8e2b0b4a012c12a90df0b3d012e01d800914620de417b4041807623242cf40138076001418e8009011e0244041808d0126214c7028da91e763d8476680ed059a004c0208e8f1ed607ac08e8db2808b44845e34013801200ec715895d000a02444298f3b059a36a40468e0501da023c76680931ec241d402e92cf0082004c4b284d70ffe3d9c7b484f30195010606d80d901ae033401d8e2b05a500ee01d85a507c60ae201dc5a50472002496783eb26b2496406c8041008a0cdc0b1899700aa015c12a895b0076097c56940458b4a4d64668859e8083167c2d293590012496406c8239259e0fac86f805500ae09544ad803b04be177411b403b9c0a36a472d95f7034a4ddc0bc8f668013169400480511f6603347874017805200bc5464013aa8616b2004c5c3001238c48b88031005e38ac02892cf21e23ecc82180d301aa04348e4803d057e125415383750023033c11b80171652096c6274009a59e00248b890f120860d1c0178a23072e0afc8e44009a59e0d0a002cf1f1e4e00fc1f580111c82005c6c4803b0026002476e80051e4601dc26081d51e4a1054020869317b201d41758dfb075a28c2020c0111c823c9c26080171b12001479183b5007e00ec1f592e8807f005c6c48f1f00f601dc008895b1c823c7c79384c113ed005e79380171e4a001479180111c823c7c02483b5080213041e587390e6e459200bc0790027002476e80051e46004472080771e42118c00b803f034a004c0208f1f1e4e026498184c12562106c3a18f2b0cae40c450b912f04be045c0ec40419e42362405e80111c82004c01f80051e463c840048edd00ee026ca998dfb0e961a6c6ca80f7075a3c5a009c013008a3c82009c03f00123b740d280131bf63c9400b804b01f20102025c0051e463c84a99874b0d3600fc0048edd034a004c6fd80170022390403b8d950083407c6c4403f802e3c840048edd000a3c8c0088e4100ee0104792803f1f6e36241fc803b01f206e201fc0411e4a3c840028f230ab600fc6368dfb01e656d4022c3eb013100fe0208f25000a3c8c79084631b120fe401f4041802e002476e80410ae615dc7948045000a3c8c0088e4100ee46ac26891a91d5213fc681404580123b7402d801703e60de4110404180123b7400b80051e463c841dc80111c8201dc7db8d8900763c9c1fe841d0dd6013a01fc0111c8201dc01d80f90395005e0028f231e420ee42318017259a1af200bc0051e463c8473f803f2a660fac1dc8463002e0044720811900be002476e808b00ee016c98695cb261644340f1831d1e523aa48728f01008e10a43a9867f045a08c4789920b1ab60d6c904839f07320e842aa819f039e0b0a01fc0051e460ee423192cd0e85005e73f8f21000a3c8c0088e4100ee362401d88392a661d1c3a586c10d361fec98640099e3e010400b804d1bf600247928561000a3c8c03b803f1499010600480171e4a158407e80051e4611940088e4107d63c7c02483b509121d6c39e95151e4d005e00b80051e463c7c004846503d2022c0088e411e4e13040228d8900823aa402584fd00b2025c9e3930300d20fbc7908f991e4e3c7c0028f2300223904260800900823aa402c808b08ca07a400b80451b12025c02584fd278e068c9818069080e3cac1b28205253246e2034c07713ed01660028f2301163c7c004846503d2005c0228d890022390426083b500ee0fac20b842b1e41012e79380051e46002478f8465076a0fec3c087510859010608d81a709fe174c97f8ae4802f02ec00b8d890082362478f80090022390403b8f270abe130420489fb10f627da020c0111c823c7c024800900ee0fac03886970e763c9c2af921e802f00147918f1f076a00240088e4100ee005c1f584171e4217247934017808239fc0048535000a0044720801702363aa40fc809d034652c48d74017808239fc02c8f171f523c0406180bb1e3e00240f480051e460044720807700b6012c78982cf04623cb400b90f90da21b9c047808d0ab6564c108404b808239fc02c8f17058a3c7c00480111c8201dc04881ff0f363c84034804b1e4d01a60088e41034a06b4ae88dfa80b3016c16382cb1e263cb404890f880833c7c0088e4100124c3c02c8d8902ae37ec95280111c8204640028f2308ca01dc1f5841700823c8202cc6c10d2e1afc37280bb058a00447208f1f009200240f4807700b601a4038806f10720fac23884a10ab60164109409d811e016c16280e908ea3cb4167885080b30e3c17491871e2d00260028f23002239047948f270012118c2338f211e5a016404e8d8900761e4c34886bb09ae054204ecf29000a3c8c00484631e42116c79284171e3e135c04bc0111c823c9c26080771cfe046495292fd1bf5)))) (q (q (ReplayFast.packedGroup 6 0x501c54f41259722038c67141239b6e010208dc1170de6046c39181231832164c1bc83750249048e0918c1d28f6048c60e811716a2005408d876506ce2ffc86887c92b4e304452f804114f23fc2091c11b0f5e18fc9b0411b95c2046c0938c1902462f0c379825b0b420d0c00241278de630740918bc316a22b846f887a90e3e0bec2c6812580ee353441f412386f2045a08dc1170de62d445ff87c914be434460893eb0f0e0de45e1858d27720dd44eb8a1315c230642d08077151e2fcc2ee864304b6061475982f9049a3aac08d8eaf1f5e111c6b385ff07e618242dc411b8bba1e1c37d83ed080a16e43108286822f2ffc089c6f317ca046c60c8b5115c20bb40718a5f0b164e74452860f2b4a1ac408b8e1105f64ee4446828d084e00d46088077183a441c0c2868f01e22f0c0208ff30225047617f863c8237046c08e8bf30b4e1bcc07dc58d01f504765a88bff01c6297c08e807702362f94452866d0e3a1bcc608858d018a010400a8a792a1504765ff8b51114a038c6bb86f2823751ec60e8be515c2348c08cc2ed0d0d01761ba805c822f183c996411384be193448f89ab17e5043e2c68021273a2c6417c923f0c0a039c21e406b886601aa085c18328f103feaf1811481fb01bc17c40fb87d61f5a07cc9a1130503dea7990da81e74a9484c808081db131c842407780ee03b4a3d8ca081db03640768bd481b301dc4738b73193e3224aea858d1e3a40cc9ce803480ef03640208c7d00ee328470a85e517aa312407c8a8081db03b4581407796e64ee40798c7317aa327458189e106f201da079cb0301f603cc63e82ed13c201b414586fb0e6223c407b8a8081f731f42f48b0281e703cc07ccb7301ef038c64440f58cda4b22079cbd501b2010463e80f309d62782079ca81049a03cc65080f518fa558464e85e3160503d606c8041150204fc63e80f501ee27845818f0300da355a07bc24d150203cc65080d9008204fc07a8b0316e6322472b864f007a19842918c970fea1da439a8711257e30b419d89e118e6350c73940f581b2327c2c68c4c81e703640208e1520aa31245ea40f18a5a29ca076c64501da3274616858b0bce03be51e85a281db32842f08c2d193e03ae51e82f880ef30b412d85a701d60d0c64f85a100ed03ae61685dd04b652bca3d8c7d00da0364020813d25ae093417c8c9e81b312b436440d7a7fa4bba065c347186d031e6b7889a818740dc45f40b588fa363a038d29702bd005605b89b9002a14b4061401580e20054a3d89c480e301c44dc87d5120e29e2038c071277226e4038891f136e02dc33889c528721ec43c6899d1f9a14a44df84870c461592038c0b7137201c429180c280e327044dc8071138a4a0c3d48761002a26ec4de87f5133a17d48b883c280e301c417389c1016e26e47b2896b130a26747e690d106ce14a44de89bf018e26cc54781850196195c1bc90f70be626c4136837d18c626dc12d84871d5d01c64dd8071016a02dc03889b901ae43444ce40d7816e26e47b2896b00e2031c4d989bd030a2a3c4e08985133a3f3429489bf0196195c1bc85f3136209b44db825b1d6a121c75386d11d5d032e4c289c1016e0cec4d8826d04b63ac2063c375016d02d605b89b91eca25ac304943b06f21bcc29a837513623ce44d98dc5137901c64e089c525061ebc34489c5002a26dc4e080b5016e1bcc2c680c7137e121c315860906f218047bc8070818f02dc4dc852901873f344ce40b7818627144dc8015136e02dca1c87b30e6a26d48448984818751ec33689b513721f544db86f3133a1634864898512d60bb406280c30f4a26fc53c8c0c818b45842968c2314e500fe19e826d04b600fa038c98500e226c2061c03d133902f629491e48177538c87740b98b1a0be49ce825305323c346e040b7a2b23ada00ac9b9002a038c4ce4015937202dc48f89c10de60be4126858d130a0fac01b9159137a02d431f864712d626743d787870df61ea439587610f4e1f4c3e789bb0466129c3fa8049026a0d2c00a867907660ed42d991d10c1206148f18db0802b005411a82811df20a1205bc7d522b2241c4f840b58bca176c71a89b68167433c2a480b1210204ac018933509b102c626f95530b824d5a04eca1f1a3613ac679409b91be206a04ccecd22223bd204bc0972042463a04bc18d231d023e29487ee80f706142a24079843e085c1bd85ab01d101d609d8139177d0176338860f06f601740a740718686017a037c58d00e6094c12a8199087600d2034c053024207040a4405f84b6001202ed5a5109a210202dc53106d602ac30c881e8097364c0754041981201040258c9100b6330c3368a11173e2cb4176827f15523e5467f404b8706012a02dc3790097012c604404f854243f2025cd1f0082012c33a91ff009e33fa02cc2a105f1013e020804b165a314c02794e10b422844673806d0b1a2e7c3e4939d1552053403f81391a91013e020804b009b19d49af404b98a62cb466182ed181201047498301049a0e44ab0872f1a3a538438b86a6808b09544cb40419a4201046298641173e30240228c9119fe038c55490150f2e24e4324824d0f521c7c3bb8cc306ce3f342918d19030a476414682c108962a0a022cc090082314c6908b9f078a09343cb8b2d167a178417d8d1c8083347c6048d2104be0e0c64880410c1e) (ReplayFast.packedGroup 6 0x84401f8df512f908460f4827102e3389471e81711c190256032900d03e6084404a41f3848a05341f494d5095a368204ac1f30129084e06880d520f2059a0f9d26309aa19d4328839b01be42040ecc129229102569318095073a269a04ad00d00ca05cc4be8375012905ee6f18d3d1bd102568fa817b012a19ec8c78451197905ee00a8071210e1c3c36e867b29aa18940da81851436096c4e7417380ca40340ec821303f200fc0f68d491c96085c0bd81731c4e383c0f9911b022243b20f6c1ed0299085e931900d1c8635247258e491c8a05ec9938e2700060e9488d81031f39084e952926f0666084a0ecc1d90423020403f80d52be507668fa8211007e07648c783e929aa039410b814d0e0a557210bce431a92392c7248e471c9a05cc2ae8e0f1c1646ac27f8e1883b300c41228d491c9605ec0b98e2703b2383a108cc57231e09147218d490812392a0f1ce491c96100472141db837633d42738ce880cb0134032410782524ed2032c0650f92076c68792eb23e6076c3e48499020e282468084e7027a337c036848703c5076e9758142820f19d41b4804d1f1e3002032d2eb0422041c032417786d252ea083d2630736169c80695d506d2230c0bb81070b1a4d9c31e95e306263974094954a82ef12dc25c89cd0a7a00d2083c5a70cea19447c9900d01c657541358369009e559c08381db09b607fc3828167025218f42ce82c302d6037c0e8817705a1076e1b488c32baa155c1ba94dd293a366a083c499020e096c4e5410798ae00fa032c67506d201947c789a480cb085c2d380650cea47cc1b48f8f17250196036900d24c619d432891f306d213ac09e8f8f043614ac10e87490f06151c866858503b6127408394ef04da019210dc4990d06078a10bd00d0cea19448f985d9007e2e1c5ad825b04361c1c38782170ece18c45978b8b09ce508210dc03f027a19d48438b6b25362e1210bc3010c861c4c3c28635064a16dc25281552035084e72480031c8a288472142118cea169c8068369040e086c08d947b1f1e47cc24c8a79289a3cdc12d8bbc840f403413641f9917235b420483fd1e5d064625984b1139a06420f8cf550fd1018e843807680c301847708d9c80c3018403141ef8d8604444d340df81be351c13e82771c6d07b6256861683d707d4aaf41e99bb63bb474581691ca1079e601966483cb49bc4ad41e39b6a49bc73341dfa10a01da0eac193253617c4332860080e301c403b87df120e276a038c9e5004a4b3c01289db0be600fc2c681d505f200dc4ef807113ba138c0ef40718a5a01c47a841df849a07544b789dd002a36c46e741d5933e00943368f9513b5073631781cb84be19220afc64102bd00964f38015039607340ea8077138e0c04320802513ba2b3ca038d3f12de09347b29058804b00947a841d58fbe241a0e6c1cb138e00544f384c9049a1e5c59e858d167a17942ed803f211a278a0e5c9db13ce00540e5896f133e00f44f287a51e3a163403b939d280e05247a889dc8397038c4cf415f9fd61eaca0484350c9100fe00a803f140227fc3f189f5134602e44ec80e312e627fc2c6815f13ee501c03d81cb13f5057e9ce80e301e214b40af41cb926627e20e0cfeb0f56384c18a403f807e00544ff89a327d60d9c1ba89d9038209344fa87a51eca434429689fb12e627e418c89f683830be44ff403f83824ee44fe831d007e06820e0c9a313920054336838313b207044fa86610f4a038c2919161044e25cc4fc8d6113ed07064ff838313b2163433680150fc60dac4b989f5018a00dc4fb807b13f106ee27884eb008106e61ae813b027a28aa0d6c0c9123206820d3c52b1f25068606e898f130600f43d240dd8342264406e899528f600ec27192cf0bda069c4b3898f133210bc4c980151f9e063403d8987070626220d3c98f01c6260a06ec0dd034345644c7419d849a04cc0cad5df0991064610384c881bb263c4cd8e851322265400a940712ce3d94071834705ee03e47a1400f81ba003a0c6c2b3113d050e0a1936c81fb41d407e4017803a005a0c5c53108a505e60968f5281cf039407340f1abd603c20b7c1fb1ab105b6439905282cb12dc78c41578ce21faa0a8cd3b034104d66bd85d0821704bca6740e781ce2bfa00cd5d5003100ee4c68135162e04ac56c81310076042c589852f095a133c8068133160e481c181838315f9042e01d8ad9026a2c5c098813d02a22c5429285530215054656c812b28861da4806873520122c1a085cad9026247b48ee810b15f900ee01d813102a22c4c29784ad099e443c26d415195b22bb41808135162e04f42739207160e2b64098812b1156055a01dcad915da0c0409a8b1702a22c4c01d813d240e2c1c2a9815786ea16020a8d1f3026328cc095813115b2433c9dc8150826304d4583898d16222c5c098820716263ba456c4135825602ceaa48549218602cc19541319466210c1268ad9026204d458b89071621050eaa490c301663dba09ac13515da0c0409593b902862c1c0a8cb1b16220dd48ac87bf15fa2c4c03d8b1482870834a6d413582560cec4c68b0702720824385831a8263433c095cb11163a04ac56c8ac506ce038c519907f162e501c7378b12825704ac58b87a5007a2b12012d015004904ae2ad8b17160e2634107812b044a0d1c30d412b81c62b12093ccf719d6)) (q (ReplayFast.packedGroup 6 0x34438281ad043a010c1a181ac843b48c41a24211867e08dc594805f189d076601981638b360a5c0f94153870640d20a8c52d0c29004e0a98013042e4f9a009c21124ee054c009858f095a49e410b803d068e07640b1895f02a227341cd88c282a30dbc0a890c483b314bc6ea83ab1185058e0a9821124ee40b477e4153895a054c06b4013842249dc2c884ad24f2085c0fc803d02c645644ad815323e618340098fd10b3a09a46c6837503b1058e10892770b1e16442569279042e18340b1821d0a4e14b411090d91545088600d80cd01b627544a5849b089d087625684cf007a0844256927924ee16442c7821721b208745518fcb1571087610884ad24f218340b192770b22163c10b803d21b23f340f1421b8cda198210bc211095a41948f9895b0cb6195432892770b3a434c93c8c93215e1b32108c639061a4e7410841a983522afa109c03d095a02a48a180571c7107e60fc905b061a08464ad8207895a4a9a049c093212907e682d895b0c724a5a0f9cae30c0107be186830902ba529c80e407da54a41ec03e41ed862a046a0f1c035231a052205bc11b016e3f641058a5483b3132411283470336001476b8d7104e62ca20e8c03d095a539c4828299024201a44858eca8363361c716419b93e627a20a1d4cf2a8e066a06bc02d06f2249c83a88730cbe2ae4441402d86f200b2065c16b15a100b601682f928f60e0c06b95d529ba032a06bc5a50bb22ed44d68baf252a2e02065c03d220500b61c180cb005e007c11f80331aea533c1bc95d51f8206c4a3d838b0712035c84084d52456074411281430dda43c4016841e8287050c46895f71cad07460e8841f21e23ed40eb41d1891651c48f881d682f72c645cc40d786f2032ca3d830b04720d1c19c40cb81ae05ec2c681d9123e0e2492c8f1d03620e2c1c1837928f60d1c0e8836d26a2032c33486672a421984abc853317ae27320bdc58d03b20e2c1c48383066a454451784d500a2427c0bd40cb86f2554c06541d181ae0e2c1c4838303a201540bd848b296d074606b8f1d132e00d431d833503c505ee0108255053e2c6206bd47b03620de41c5838902f6035c0ec81d122463dca0ecc4b50aa6454426d40d7a8f606c41bc838302f652fc1c5819b03da076425a855328ca57948a880d683db0e2c1c4837928f6247c24581ed0c7a28bc06580511fd907b61c58389091618ec19a95530aae07b40108055092907b674c81e387be13720ecd47b03620de40bd81d1a97e07444cb8e990c760cd41ef83c728da13820e8c255173106c61bc947b12b647cc25680571f82247c7ea92a702c6032a0bdc58d02f61bcc5da818d97464c644d6417b8b16164412a834721bd05de303811a82e7196c32e83d88287361cad58e5681e7014420f40ad9a2e038c5da40979d22366a040c1d121ed01960a6922b1f2a4722026c4f101e5010e02681a10cea4034328804300ca02040568f51037217cc01d8097146a2bc444f870f0f1a050c02081bb01e7121c7c840978cea19442f9803b0bda0684040900d015a3d440dc84eb02e6025c294852309d603cc0c68dab06ea2ba2079caf31666227c243870f0f1a3e4204bc1a1007613ac80693eb01e60d846aa8d131ef610141f98e67012e39920b9ca2d031a10bc51b40ada2b20532040c0810ab619d432881a1201a17cc2f6803b093213c424380ad02e3256c081c1f303d902b60d0814d0372399a040c081164640fc58f408181022c8a04acf9b1edd02060d0813d0cea194480685f3007613ac577818d16422c9c56380fd05c5019602680650f9205dc5914065809a01943e491f3163d019602680430f92403457781a106d219d4964947d1641010e0268adb009a1f2433a86510be619d4328900d008607b42f681f2808700ec02186750ca20684806895b15ba06e42758d551cc210141f98e671cca17b4238809704f2084c0f740438cea194480692eb0d8643c40d0803b2bde0204937807f05420794a3f80d301a2007c00e8add0372099c0b384eb000605c40f18e51045e010a026c04d25d60192046d5591ef21802032c065201a02340998207012a0a844ad851d06e601d412d8c5703f2463c1ba867a80eb573403a8a6d027a294204ad263073604cc4ad80ad040e0254878816b201a14741b981032b9a13ac03a8a6c8207055433a865124c643c42ec825b0c86420418f84b902521c6431e87870b0e16dc1e981f8812b498c1cd8094815b3bf42d14095960a04cc4ad95f6811b403413686750ca201948068173012a07b4108817b011a02b4a4b81d909b902b602a900d24c607b425c8103074a0d9c056802d01a238bc0b389a7007d040e93192012102403493181ed09be1134717803f134e040c10e408d82f640340f6821101be02340d89496811b0414046801d097202b426c82f10ab105ee931839b201a07b410886750ca2037c10b822102f6137c26c863b043505ee80681ed04464724a4b91790b0605ea111c6750ca216748068f85007a230c82e89cc8443498c806821d223505ee4d3803f02f625f210ec3a51f39086e33a865124c6452425c9080842f07b406f80d1042e059c25c81d8842f034400184dd096a3e0c10d803f042e25f210dc06103de09dc6a78d511aaa4c9c6a942179c5e04446f94211abde4a94040807f05420ccc0688109003a525c0b384b51f06) (q (ReplayFast.packedGroup 6 0x8ec75182491f1a3ab4336902b014a19a476881cf0fca3a7c76382711d9e157c42740c38cda02ae0e381c90cc10296042808b011237fc5558fe703f600bc0a140318116021404480a50156030c07a80311bfe2aaca1d9119299e05bc017812f294a0a9a018d44901ea030c05580a502a205741b58a6302c6048444590b3006104860b38a628063407401881212136480c21e416385b20afa0aec0f52875054607a80c301564df4a1d40f58156029407a80e503fa07dc1008aab1cf2370a07ac0ab018602940438085219203d4a3695550062154407f815d0652378207ac08b010a02246ff8aab203a4864287802f0c7a1634a6e40c3900202ac05280c32892512c87f829906b2298a061c0a5010a030c0018aab06d6022c042866d0cc206fc6fb87e70116021470340c38186029455581c506d6086a061c0ab018611e49b3816281874d9c22040ab86d603d2052c36b0cda4b240528151013e02acaea80c302f20ac417c4179abaa030c2c68083229e07cc30085512892184c7c495e28187021c04580892896537475f40a582a2027c05280ab010624944828311070e030a0b8c8d726ca224a0a8c66d02a1059e0d18fa125de138487f80e51e15058e4e1844282a307247c9414b81063c1a03ec04300f904ee043808523d606d409d801480fb01f4442412da3a21dd48f5407d825a01f433b83671eb224ec7778831010e022c042894d23a21df436f8147a3d622ba096cb2f00fb010c03e8802820f4d94457407d820e01f4021894d115e0514096893a828b04f4273882a825b01f40838043129a22bc0428e17106206dc77288d506de23ba094c92326c9041e0438085008622bc1ba88ef26ca1c9436e905f106247ac49d85211f9a2212054c86d1002218a03ec04312b101a62918fcc80c7018c08d401d8022004c01e903f0152003c07f801d0a5e385c03e8107235601a40f080ab055a4be4ad28f7103e501a6083803d003a40fc29780a91c2e50fc009800f01fe12b40a3814500d2078c48582971d95041e01e801d207e14bc0548e17287e004c00780ff095a428caab8107028a078c485909702c5041e297903f025101f601e801d207e14bc0548e17287e004c00780ff095a01f408390a32aae076401a81450253375ca2b955c820f02a400e8e170026003c07f903f007a12b4a488147028a01a406481e280fb038c00ec0a9020e369400e8013001e03fc01e807d1186183c4468035025a555c09491bb22b23e82094d5a50c1e5782083c013002205c203ec013002205c4173801d021e004c054800f01fe043481f8011007a183cad2929d1b4a164c446828d05520ab401a8107025a441c1a2822500fa4b74376807112e21a3c4b6401d8152004c007801f003a0c4c82d41158b1a18f2087c0a9001e00f433891612b3a043c00980a9001e03fc01e86712b3a458458c80a9007a41d433891612b3a0764748843d006a229c2568669294a04a4aae400f86ea02a414c82fb207e0044009803d095a003c29691610d320a247868fc1284e411c9358d730cce054476d400f8152052c8cd800f120a18e46b5400f8152052c79f81d9002605e40a58193015200f481f852f287e466c25681150f8607440529427001d05469e3890506220e1c0b3414b895a052c29084ca829702a425681490cb6132a0a4c2991e6639ec1c38669208a012c1a8410da19e010c009833c8153004c0298043108d014e0088013007a014c067867122c202a40868375029504360298013019e00f43389161124e004c256803d00a6033c338916101523c142648b3d207e004412a807f06860dd4547903506fa0dec86e8499075e0bcc6d38f350a3e156423f85f51ed23d6c7b083ff1c423b32054c01300a602a40674053815a014a054c52f1f99014e81f8011007a02a433891610932004c01e80a90ce2458400881490296043400e94cf207e014c1a18cd31d92395455f821d144d014e00f803d00ae014c871414986ea02a2086c013068600f4054867122c240fc00884ad06ea40d40a58a8f0292334c24c83af2bae3b2408681a91c01052601e81f5218e368a054d03f0022004c1a28225033604340098345207e08940cd8151015206b40a48f50835b04847a840a9a07e0044256801f021a14b410980a908ae509c3f08f3082a340fc0cd822500260d14aab81510359087609c821082a340fc0088151021908468528bda835b40fc0098011033608941a2821119f601fc9628b40821b12646698ef0819342c41614011843a06b400980c912b647cc7ea8011084a167493b40119f8a4d644ad90650cb648c41a291f31faa456482d8010819347cc0d6895b095a015c953811f043a004c832865b24620d1481f822504420844064810d223908864ad91f3035a3f5482d421d808608748f9895b035a3f54832865b002612b401e834321ee3e9c3d081112292109210ec95b035a47cc7ea84ad207e4564821821d05e64524110422386361bca10ed1f312b647f40d682a92086015c832865b002612b481f9159044a48c41a28245254e104408f80c9229e08460678a26835b419432d8013043a48c40098fc522b2256c8f981ad183e3b2c7bc821d0992084210ec1ad23e645644ad803d05e60bbc10e422187c2108210ed5d506ea438a0d6c03d20ca47cc8ac895b0cb6004c7e282bb05863de48d982ef064e) (ReplayFast.packedGroup 6 0x2cf40e5864d0c7e0d54054800d00020c2400580d7002f4064a2e400d8c8a47f436a4001801600c41c780cf039618fc1aa8645010e022407a80010496042c00680c1017e002c018838f002e033a060c00b167a022c0448fd324a63cf2006c00b00620e3c06781cb0c7e0c740458089001a068c00b8fd31d063f7c78a400d801600c41c780cf063a00340608087011602140448ddf1d7e3a947e9822b04c23aec75e8ec107821be2000c00b00620e3c067800107120a9c01794ce80034e3407a800b00620e3c06781cb0c7e0d5418e810b05461abc0008fd326fa175a000c00d00020304043808b15563a8c75682ad04c23b1c378827104a1042e0058031071e0e2406740f5a096002c018838f019e072c31f8355167a020c045808901ea068c00b83e51fa63cf453e8d9f00aa042c6e340178346005c3e040f5801600c41c78645010e022405fc3471d7102a60058031071e033c0e5863f06aa020c17a838b0fe214ac1c183890b56067c01c904b017d00c600580f500621fa432485e50bb60d5448f803a8063002c018864101520de444440a980161904018811501520dd4459411581524d94392877b001619043168115010e022c28388c4822b00c400580a9022a190431f83550aa619c40a788d2822b002c07a8107a02a1922080d365113902ae395871f010e022c055810726ca0402083c72b0e3e23749b280aa8203474447040ab810e022c05540f58f5200c405480f51f9a04141ba858d0e3e021c044810111120c1c44741058e5604144a4852312490416043808b23a2007449a41018e3e4d9438488b32786502207ac88110ba16342d187a90e120934a048858815722748e888a081530de4018407d8de64d94475403190ce02a446b807d103a00c44498129027e004c47c40a9870600c203ec07d0f521c7c018838302e101f6005803104be020c3268f070026240c27288f88063224c43388b70016033c041803102be1c840b88d7711e900c6005808701124d9c07188d701521322005c00b00fa00c4433400b806221640058031010e02143e58209027206bc36e87331ce620d2005c0310016202a018c031021a02ac07a800b00fa021c045808502022284449880f02362274253820d1ce1040605580f5001601f4043808b010a02240808225029a0414495804111f21fb410681b702723b947388e2911822374252829902a50416082893d11fa3ba43f94105810e022c042812c820302ac07a800b104a20a441081450f8902ae018866d01ea020c043808b0156149c8f286f50a6a04143be8505114223840808128820b02ac018866d0a4e4794005807d010e021436f872702e204149b2880f0366082400a4105810e021440c8101036902ae018866d01ea002c0418087011602ac36d86d71fd63fd4839810523a222749b288dd120e052449a410581ea002c41288a112564d9409f88e1113e0e0c46240ab81ea002c0438085020a02ac41288a123d624aa082c00b00fa021c042881d112647ac47c40ab8016021c04280ab036604ec10487ec8157203c41087c5015604f4409812907062062080c13310f503d607a800b00fa0bd44078893022a046a07ac0f5006201f4043808502020414336810711ae0d8cace88f923d604fc68441078202041c08ad1d5041a1e42083c2f5020a04040438085020e1c3c36e91eb008250c40da410785ea227c95f94310081041607a82f5020a01dc1c188ca820b00c408680f500fa041446b88dd1dd21f72082c0310cda479429183831179040607a800b103204041c1881282030c04018866d0016154cae986510c4a18249a485d9100e05541e985c106aa190c12d83230d1a16e207ac00b01ea203c0948101104204f43e24101801603d4082880e81eb040407a82f502360416a18812881eb0404043808505ea046c07a804082030404043808923aa1b5c839834e8203002c03e8087010a207444993650e4a1b748f581b5286223e207acfff26c9030e07e88da815309349d24031910a258c01880a90dae41cc08388ef0fb624a2054c03100fa2424005883123aa0bd44ac4031801620c403e8909010e02144a6803123aa25640da8133015221ec49d40a9801620c40438085028e00c6043808b0dae3fd48e88885003a24ea005c00b115e002c442800b12c6002c018936711dd00c6005807d121205f4494400b80fa052c0058031069202a2055c087011647443bc93d2814b04f4020402b889247c2005c0310106021c04480a5289202ac005943b2232030c76280bf1b0a00ac74b8a63010e02245aa8ec10ac221e205fc38b017d030e2fd902a817f020c074831d010e02245318eb912ae0404082832f065a1e62005c0ab006202940618a632892020c101800b0aa6512c9dd8fbf01420e04af1400b814a00c405586690186298ca24866d034a002c05f80870112154c75d81cf1cf63a5c29886610892074c7608e1b07e23b0a061d449010e02147c6902b0bfa17ec10195791a962a6c0508ddd1bd6134c2eb936f1bc902ae0528031015640ac2fd943b055655e2055c0a50186512401880ab0a2207f42879219022a3d72055d4490cda0214044943b223207ec1c68f0b1bfa4cbc1948dd90c7a17dc7ae92c9038606f40018ded02d21f2a052c66d006202940558031010e022c0448ebf20560b7476c808b010e022475f80311fce))))) (q (q (q (ReplayFast.packedGroup 6 0x4b62ad92cf13d604b42f98ca8825b01045448be10b7e06ec105814d044a38ca094cbe71771041e5a58f6515822d1c08c803d020e04a480a86490c822d0a083c03d16ba19040834129807a191400f8ef70a623d9480a824d00ae1934324879709a23744a2889d3144904761b1829912f601cc05c941321fd044e8428b6c807b00f481f825f0c9a00f406b915900262a4a01ec25f0c9a047401e8a0b04be193448f9498807b097c32681cb0c7e061c090803d039618fc3d284c9049a30040e5863f06f2044c3978cbb21122c92090c1210252282c4418907173104a612f864d0c8a04a2090c25f0c9a1914090812981ae3f5a090c1cb0c7e156c17a8383049e04845d08b7510fe0d347838a4a8243072c31f8b52823b035ca2e41139fd61eac0e68314821722540168bdc82030dd450a4001800219fa07ec5bb25b902c6aea82f929b9028e33681e680cf4db42a490c32a920cbc058832a80b71ea43848084803303d408080a300b6006466d84c9049a40543cb80d7188d006600c836301fa2ae405c81148033016c07e80f500ce038c00c8cef1532501c00e8ce480cf03d407e805b19b6132412680670216047438887b30fd2192c0898b32823b50245b3410b839602ae3d48709210a321a033c641021617bc3fc81288033019c32d812905f2093480a80190f2e0482033c0670c820482033c0670c921ea438487ef0cbe2ae4094858d05f2093412980ab062a435c08e412981ae033a00cc6490f521c2417c9075049a02ac18d81330031019e2ec8b3d0bce176c7468b3480b7030c07e80f504ca19bc033805b034e04a41268265025a41d487580ab025f17648b840ab8c921ea4384908514fe02ac647412d967a19243d48709210a3262094c66f05f2168c26486390b1e0b849de8ef280b731ec09583030bce1fa480787a902661c2438f8315049a1324aef805b222d019e1328067022b0e0c06740678cde479401c8255049a0d8ca4f80670f4a0e0c1eb819905fe3c44807879700e9044e272801d165503f6089837501ea03f403b8115280e0074647411594fe038c64340fd81ea044c1ba8367022a03f41268671210a1c443d9812916422ccc8b08f651656501c51b41298fd237c4090c91f021503f6338836720aa0be42c485a3099218dc2c88f65206a0b5415d83790736001407e8d2f04b6317a08ac0f50ce2044c1b380c319de04ac08a824d099245847b28ce5222e500208ac5e701ea1e5c1bc8c3c82270dd407a81131eb209941b38b2f20fe0be41268115160229fc64785e701550456842871110462c82089c27b1f99028e08080f5018633cc0898d3305f20dd464d83030b1a253c12690850e0e41cc6868275012e484c24980a326fa1142089c0c319e6040407a811305f2094c12a81150e36343208acccf166e0be41768d1b1a1a253c05c80e302c2326c55a8c591a59044e0618d328203030c0808bac821718fc13280d718b904060808b8916fe4054060891f175218fca12410181ea030c0804105a10a1e5c6154101975a04141bc81011eca2e52082cb3d0bce176c02e8b3482032d8452487970bd604fc1268133032a2e7207ecb33146e2bcca0387971dbe2caa07ac0c317e22ff407a8c1715be03f452e80e3169d03f65f182ed01fa044c127866f0fd21ecc39a8395040a238a07ec20d1ce61cbc3d58d23123e304a07acc1717fa005456f88a3120e046c07a8c070bce13cc32687af0f0e247c7b28c1314ba18fc34586f70c6214d41bc93d114ea2f0207ac52d1f9a2d3a061d47b017f03d41c780bf067a030a05fc0f500762fc405f8ce513f204f45f883832112231c63d40f5808632aa061cc3d007619b43298cf104da017a060d46716fd02fe00e8cb9171102ae09f94070636093c83740a9890e5202045c4c91dee306c2d14089827a3192015c0550055021e1be82f320ea366c81b8f1b0c05021608d94af03d9020e5ae8797169501f657d85db15ed00365138a0d001a287c00a807d00e2020c4c089af0b1a01ec9ce958301e2285a041c0e3135d01f640280b9135d002e1a3800a801b12d42a98a0d10fa289a005c14d044a066c0d8400181060004005800d0f5201f40e5863f06aa164c704800b001a1ea403e81cb0c7e0d54042825f0c9a00040098a0b1222139448b40858002002c00687a900fa072c31f83550c1e430c005807d001a1ea412f864d039618fc4d583548107002c00687a900fa072c31f83550002183c5058fef10f221ac7c0883480fb00343d48001001601f432086490bb2176c1aa85930b3d01f641d800b001a1ea4691835500fa000417d8df110b901f600687a9001601f445986410fd220f203ec00d0f521c54000800b00fa1904472864904b217642e885db06a901f60008087011222246e993a4801b01f442c800d0e12020c126831b02660c54319807d12be21d439580870116141a041c2f9000101f600e800c80630be4126831b062a04cc17f80f101fa0f5a006c71f0002020c0068031123a040405c88dc8063022c043872b23a2003438f80010106163403e80e3273a00c203ec001113224849b280c2806302e403580aa801b21c443688590116021c39591d110ea1c7c36c8001010a4d948f588632046202a000c0010f521c7c03e80010f521b64018888106c6041487d895523aa20b407189248003002c018838f019e) (ReplayFast.packedGroup 6 0x38c04a402b806a14ac015836b0fe214ac437402b806a012c0158087012e026401c82f5169d026617a802b1739025e17a8b6080730bd400c84e90f46002413286490f521c2408287b30e6a1e9c38985eb02822dc45bf90890071021e17a85e5003100ae01a80870132216c01a804b012e026400a802d14162f14004879d0266430c172866f1e66152444d821516964a6c2c682f91bce00ac3024099806a012c04d87a90ec2025c253809909da508204dc02d1416192443b8f06813300d43e68f06812f012c0168a0b006a14ac0048145279e55dc8ef408790a63c1a025c383006a14ac02d804b11061fc2025c38b20ea1534069804a80b700f43d4870909920934089404b8a9219bc83a8f33018d00d67cb803500b62d2a01ac0870706016c264802d049a00d40978024806b0bd4004805b005a00d427480190cde021c2a48f33070e4c64822804b0c8a05341a28969027e0d0472c84ff1ca500d6264824d0069021e337805b17323ccc2a484c9049a002417a81130e221ecc0908dbd03fe012c7dc860480b73e5c02d808707060bd454781d90992002401e87b30e6a1ea4384804515b642245ef4045849a0c54842831b05fe04cc04d90c50089021e02d803d0f521c240438f97012b132412686f3210a322a043c0090229016e016858d189a405404a808700b6294204ad015001200b42a785a10c8a0cfc00282f9049a1634626879700b628ac12d8a6080b70024016854f0cde191419f82f904a641d417a805b0a52058405c91390bea2a3c7028e5b03563b32043c009005a153c17c824d01021c443d9808715ee179c3f48c4b02c20372043c6450c7e1924691807c810341d4842831b062a36fc17f811c80f30514587879714d230d4575813f0c7e07c202dc26f067e00146008bbd04b62b6a01cc8e520ae388a01acd3f16b900b600480ce80532d34012c79716bd007e2428c54802f364401d40098ce219140168fcd0012005c012856f003e16340a787d6804b00b47e680090072094c8418101004a0de49108135004a00b47e680090b1616ac00b803904aa094c01485491b9a0334205857c805300b47e68671001200e41ba802506f6412484185ab06f2094c0d38313005205440a59594804b005c00486450bea45c4740950c802f005c00f80090a920de403c8e810af9007e01686710012069c8418367043e0de41ba90c3247a007a00bc00920ea005c10f8096802f002483a8095005a3f3400480390ce20d9c1d782f3057a021a004c00920ea005c1bc802d06ce1914338809705e60424040400986ea00b400484c914260d9c94085a30c6e164481a80990575002600b837506f200b47e6825304aa170ca6e80251c56002420c87d90b3a4174189946b006900969528fa92b29005e1ba8379005a016c058825304aa009404c80290fb20c4c7a0801681330bcc1be837b1b4e156405a8936804b016c1bd802d0162423c126839f07360dd41b386450132039c09981d701fa060c01290770029039e016805b05e602c415e8087167a19343d48709049a088a04cc0e700b600b417980b1057a021c59e837b211e0e7c1cd837502022a3c07d80990dda167462640fb80b60df41bc802d0ce203ec3208869102a16a46d340fb805a0de41ba805b05e602c415e8087167a19343d4870901ce093407d40e7821e00b2058c37906ea016c016837d06ce4a046d380e7016a191420f93e680b70dd4016836700b602c415d40fb81f62cf437994090dde36fa07dcb3d0c9a1ea4384822280b719141bc8671005a0d9c02d808186860eba02dc02d04a60d9c461837d06f60dd47e68671073a016c040821902ae565473a84bb29b9016e80a8375005a094c1b388c306fa0dec02d94dd057e255c05a825504a603ea02dc15302020dd45478205005a09341b3837d06f60de47e68fc918c6016c4ab95950a6a007407f93d10a664ae42284153849a0de40168645003a1aac3cb89f081f7155c49b405b82a6016c32640f78bea03da016c15d005a4564079c18d0de503463388f8b0a52251c2a4839909190176a038c28805b034402e864502ba41d42c6908b005a1f5a068c37501a20be206ec6410c7e4f3c5e28a711b6e3102068c05d01a2190431f8b6481a3057483a810101a2422c2c6805d1dc63d94126864501f6006406e8b530c921e9c3898ac11686499c5a240dd8f2e2d8c5ac8b5f0632290a068d1ad02ba41d40af80d1122a015c7a840d18b1a05747b28c4d02be017413582a502022a3c83a86452116025c25c80d301a200d42cf805500a217d424580f309aa19141a1815b000a553c06e8e0312f9057e2c691cb0c79057608084c906ea3fec810817a82a7128c2b340798a920f8c26f927f0a923e6c03c857c82a30bcc6cd414b9eee5432089c11316950406338837906ea574c2ba85531daa04042649205047a5192080cf65020104a6a049085184d03260ef811a815f04a456b40858e1202140578a67185231245db40afa10a4004528401f9e12563c00f80af0191052627784e31a3504762c6811c8287051c5f08cc5196a2df4071838318de0c0c0a18cc7007a1ea43848dd30629050e096804111ee050a0a3ccb516fa038c0a28cc711f604b44838040828b033c17c824d18622c242f3879717c1050e47d8f0705ea33046378be1151205345488a8f030a387409dc0670679)) (q (ReplayFast.packedGroup 6 0x1246218ce101c62a7c01a804680931bcc59e87970bd63384126813301c6577c54f803519d5011e0098cea805700ac2c68047005200f43d48709000a3a1c2d14047805200e45a44045a07e0012015c02b16b600a401cc01d000900ae015803b005204646f8402b825600a4015858d0bce00e40778bdc80730024014402da0ea02e45f6402b801230ba014cbf9005204945504029805233ec0158cf905ea33cc03d903f19d900ae67d858d00520d240d2891b172200ac671939d00d500ae0158cb319f600a4679818500f616c467681f9188900a66418029172100ae5c88ce306ea320c338836717f200ac550806922c233cc1a68cec80573d946714029923633ec05c8ce2804b190c84490031ff9007e45a878b00990016012802b000a007c0148035167500a6012802b000a007c014802d006b501c379402d800a00b459e802b0012046c09180d7195900a6322802d007a1ecc39a87a90e1239cc106811b027e0c6c06b900a804b0014016803d0f661cd401580090286007c0208c151661007e00080050de62ab4002802d070600040158005005a035ca0a8645007a1ea438493c521ea402c8424005800a00ac322858d003e021c2cf40058c8a00ac004801f0002009419f82f90b4200141268029007200d4322833f000a01e4057403980ee528469f805d14cd00d60158001003e009401482f9049a191401a90851a7e0c0c38493bf0e5a28ec03e8c15295900d60158001003e009401482f9049a046c496864d0f521ecc39a808521124e7c1068a2a80530be41268a25167219243d48709019213940148035181627445df8c7517a100d63cb8080804b00e4000800920ea0c3c08e802b003e19142c6808d067e0be47718005049a01143cb8035004a312452140398b1a167c2ec8039003e09bc322802b0012163400085a3049a0cfc002804705ee011403c8035004a31245148f42808f16342d1952120ea00040158d7700de0d8c29986650cc100e600080090532007c1378645005616342d1824d0b3e176401c82f7067e429c326800500a21ea438480450f2e0c6c012813f29b228b2022cb531686096c56040398b1a168c12685d902ee00d651286490f521c243cb831b004a04fc521401f800200ac322858b003e00e401a80450b46167c12685d90f2e514403a9434808b011400f95a50b160e0c9d08fe6808b007c01c80010c1e00d42c588a7253a090c9ce888d008e00f474c8a2f05f21ea421d83e5096e07bc3848044808f007c307888d0b164e7401c803500560b6c70f85d905fe4f0c32283150f2e1c44a2892f48073183c7f740358c8a007c015811b001200042c58c4d2b4a4e0401a8039288e19343d8878d1cd62ee45ee8641090e3f8c2b58535040a0f7417c833f21521bb201cc02b0c8a4e0400f95a5051a00045288e2314a60bec5204035823656941468009007a1ea43d887b31e3a1c7c3c68735006a121c2b585650a6a053c1c1865b249a4d1c01c820d211228aa01ccbcb17d60d3a01ac11b14ae042c60a8130803f1bcc0158001005a035c093802b00720024016803d0f621e3459e8001003e00e401e87a9155a02244bf401f8246501c9f48142800f14c405080e103b90006000802b000e007c1b2802d20ea0e1401a90232536011c0c9818f0092075485387fc809314c40c58ef7014e516c53d843102da4f02023c02d20460d9402381731ded011e016858d28bd00d60008007003e1324126802d22e21764041401fa6ce00b2003c01f000200b42c68035000e10dc30282f8800f007c000802d0b1a00d42648605087200240038d931f81001e8e4878f04ae0c4c02a863d0a1a144c0b98006806b00b42c680e3273a132412985530a31007e0158001005a007c01a80e309920764133824d026a011c02490150c9901263d3871300922f3c5de8c0124ce2b6a024c7a90e1204a2023cb39144a19243d4870901921394642908517f500d60158001005a163401a80470bb2012c32493c30091012e016802b0c8a1904512909128a101263d48709019213940144047800245c40164035a02a0004016864d008e00d48b840478f521c24000802d0b1a00ac9e180c8806b19343d987350f4e1c4c0048001006a05140148b6f16be2d3432085eb1c462394844804720ad00d632687a90e120004016858d006a168c1268105169d00d63d8878d0f521cac3848001005a129c17c824d0226120c29a8001005a007c17c923f2b4a548404a858d0c0a243483a80090c8a0cfc17b85f52026460c26f8dbb1e86189c7b1401f800200b430982dd2a4100061c180350b1a168c025803501c60a9483a858d007a1ea4384824d0c0a10dc00082ff1abe0c540834001809600f43d4802b0c8a093401a858d01c6181421b80990e120324272842720ea1ec43c6872b0ec218f425291710002421408380d7145e17d411d95a48003130c262804901c606945a2886116e20c5409b801f0a0e035c182853703122dac36983c9000102662c6803d0f521c245b78b4d012f4f0c84240958c224272025c02b006a1324126803d0f521c2408990750b1a002401e824d0c8a1ebc37d825f04aa094c0258adb17be0bb41428259012a133425e85190cc60c344874095826a45c4043c0d70be9012e01e87a90e120c5417f8a2e803f159400f918a807313a4afe403581e60e0c01e87a90e12) (q (ReplayFast.packedGroup 6 0x13a00cc3eb0031003e018800f169e038c5fe403b89e200a201bc847000100c60008031071e211a018c02500020e3c0618037174e030401889a8806f000400780e31dce341c5028ee919f9009600c83eb00ce000601d8bab004a00fc0008af315be015400c4001804a00fc01b8001186637c43d48709006e00940078b7f01c64d9c264824d0091000601285e7007e003c000808b049a011c320879705062d3c12c825b01c604d46094047801e2d840718c46807f003c01f9367008d012601b8be3210a31c2023c00f01c62ff401284c9049a02ac01e403f804a00f43d987350f5e1bec3d4870904be00dc0608b7f159639cc6e98acb169e0c6c1458175135100ee01c8024806f0024012c0251a1900ce19f85c6804b003c0718bac803f00cc14e8b18801f009400f800f001a19cc4d4808f140900960128004803f006401d801f007e011c6678209006e04e4024824d0a020c6a024c01f07d64f9a023c03b006e04e427a80470412233a023c00f0ab6093c01f93f5049a168c2c68ccc806f011c01b813310f6003a01bc00f0ab6007c60b824f09ea00fc5f1864b0f621b2c01d8209006e0602023c01f008e001460b40478076090400f83eb007e0014667809d1a36082404486c71b5900ee00f8a5d156a13d40128047278a2a9a012d03f001d007e007936d007e0fac09d400f803e003c01f802517c62a2c63880190076333c024812d2a0e1c3c3c6804d13d9012601f80190076333c33688ff199a2dfc65b858d018900ee01f8be3000a13bc2f288cd16fe04cc0788cb6804b007c0128a5d041a00640378c1714ba08341c987330f1a2974a3d8029009a0052012c00f003e009400f8019146e0bb44bc803189e202a2012c20d0032121c0378025006221542b582ed0f121c245808acb210e541c0998b2b01e22c82018c48709c64b3c2ec8031041a305417687310e661a243c68ab680632cac0868aca804b326c5d68d0d007608349d582ed166d007e0078a19007e332408d8ab100ee0abc599400f801e24fc5d38d071aee34aa007c0310092009401f80190cda121c00f8be3161617a4007812d257e04fc27192610e1a1c3c3c387670f1a159426285350ca21294318943b0bda1364304941b1995003e01f801f001e2dfa00fc0250062006402e801f143a0094018805d041a485c3848dd32811017645186f317fa02e45a74031804a0e0c01f8bc11866316c5798c150e5a1c2462f803118a204fc3564049804a0e0c01f807500ba01245e08c3318b63184a038c1518a21cb4384803180622d82024c07500ba009403c807d0092046a03ecdf10f661cd401f8049182a2f8a03cc07500ba00fc0128ccf182e34b41768c15275a1cb45d68d1b0e1200c203ac03f0706033c699405d804a0e0c01f805d17c6333c6198cc9280e051c01ad0150069017600c805d18b63184106806f890e13bc40b405d8032017460b811b0c821794324820d090e414202ec019166e015600285e50069012e01a8004804b0e0c01f8a5d14de009455a80cf146e01262f380ea804b0e0c5378a3714ba00fc54593b9004a2aca023c139027a2a9a01fc379007d01164468092807f010c0048bad0086002468680430012305c55a803b210634b41b38c6106020064338848722c2346c0a48b37062e17a4386870f0f0e1d9c3c684c50aca18c429a93d10c1234cc2da814f046d00ee099813f01e2346a01bc06d15bd00b62008029805200dc0168067005100b6023802d0cb64192016c03b005a2fd49af8028807701140168029007601248068cae807700a49dc8045007600b4025403b807609340238045005a00a4ab08217171900ee01d90850e121cb402a82ed20e200fa02ac029005a4ee467a4047808e0114016804917ea33a4678803f03b604f46d5804b870631fa024d3b90051011e02280290cda011c32984b5065249e2023c0290cda011c2668045007600b467a8bf519d20de41c18a9d195e31fc09f820d05da4eaa023c0290cda00b49af8b8c808b00a401bc045108d00b6022804716f20114023802d005200dc0338cac806f0114016804700520e0c635803f17ba329c8648a871dca02fc01b8cb0808f011c39690890075011e0168709008e2e3c2c68b490b460e0c12694e8808f011c01683830092012c9ce80292192295c5e688970db219b401f80c504120dcc80886f300d603d2025c02d008e0e0c024858d0de5012601490c9007601242c68a9f19020abc01f4049805243243b0866d273a012464088d900d6006401f80c5112231e4404806701b101263848096808f00b45c2838318ee011c5f6802900761c24843803f055e04f454a8ee719b1011e014866d00762e14396803f05da23c48388a95034e3372016c029005a04340168b8f0b1a12b44ad919f0b4500b60168b5b005a00ec5a48045004a2de2016c02d01c6011c9b38ce0808f00b4071803b1872011c1768a5b18ed011e0228ca6805b00ec0228047005a2f744798143150e32c4653858d01724e74635806b069a0062016c02505da296c5e6802d0de5011e014866d177630ec5358047187e0bd400c834d184a47942948c38808f30ec5dd8a6b027e30bc17688bb182a083461c872d27561c2461280b90de62a7c62192bf19d5011602180288057513408d40298052011401540358f2e06742f5402b80562e3c015802919ee) (ReplayFast.packedGroup 6 0x14d43b38809007900760068045027a00946d590870e1e1d9ca1084a50092014c00e800a8093003c2c680c905f2013422a82b1229d011600680250082022c024804b0072011403c8ee5016901260718024806704f418d824d05f200e2013c06f004b02c402480a90b1a013c012808100e6066406380f6804b013c012809d001200cc01380a101ca003409e820f2755009e019804f015200247e68027015e0262027c0490012013c04c8055010200440334055815201241c182fb06ea02ac19f8055017e017c034404f806602a41b5949f013a002406d8081060620440064033802202b2013c049069a16341a480930c7a006c26d8379047a168a00ec00f1f99004e003801d06de004a00ec0530022017405d80950d5a0214384872d016623c4006401380ea01741ba8013002202540458087010a02cc9d640138026020c3f840138a52009a008c03300223d440274011a0ca0044009852f003a168c2c58102803b007402b811f040d007600880331dfa168c2cf801d00b617d400984ad2032441c062405b80223bf4297865f014e168c3c7802f061e3f8411d835f2af500460089159015200ce0218847002700cc65c805b0bda004c8ac81e5207e47cc8698499006e39745cc405b928600ce00991590151009e01380a9009200cc14682990102013c02d406780f602b202dc00901320334775404f803a02a2019c0490152197c027801d0065013e2c6804e806701242c680272a42184c30895a5229e002405080b10152093412a80330102019c8b882ff1aba1f441c385f5018e536c07480d7040a125c2be4033815209541268049229e163400480a10162009c32f83490066030c063863d1abe36148828f0880674214384872d0e0e41cc51c90890135009e29880a10a6214bc29581a500b602b404e8ee90019001e05c80db06ca527c01380a9253619943339521114e0a74904803301b60d94a4f8027053a0a4c0488efb0bfa19ac1c383570cb61544003885701aa0f6417c40078862001c07440d59f86441c7a2403381b60d94a4f80272b4a0a74149860f0d620dd41c195e101aa00ccaf385d081ab0ef4013859301aa21941b28531123e3704a2d82f92782442205cc0b9015e0002072c0a105da01a206dd3670071035607280d501b6250207bc9cd0b45033609f80ac809b032400782df019a013401795228003024c00d800080530fd401440f587e600a2079c3fd005103c6204802880db01b401440ef89d600a2075c4870051039e1f7802881bb101c01440d98bd200a206bc4fd0a65034e27e819e819f13f480e40018a2e0002066c51b0001032621b8000818f10ec00040c38a12000205cc197000102be2928000814f14840004093896a0002047d1930ec5023602381ea80d7011c2cb4055a05e1682022d0750171002637980450c1e02fc053805d015e02e402d81a50b1a4e7403580c30126015417c8a5904a6023c78e80091d310116053805d0de602bc05c80930b1a4e7402d8f39008a030c046877d0e4e55b4063408d814e017437980af0172016c79c88a7084e030c00091d1003a023202dc05b00ba038c05340c79e3a023a05ac699000100ce2f78499016a02cc01940c59f820c4a00dc55300010016002801a80170014005400d800a0032061c00504210306002819a817f001411b40bb800a42b205ac00519a502ce00290388163001447640af800a22c2056c0051a0902ae0028c4e815300145cd40a7800a3012050c005197d02760028d108137001451f4099800a2a9204bc005157502560028a4e812700145ed408f800a2f22046c005181d022e0028ba4810f00145d84085800a2e0a041c005110d02060028c8c80fb00145bb4079800a325203ac00516d101a60028b2880bb00145ab405b800a299202ac00515cd012e0028aae8093001468b4039800a00e466b804b000a00e466b8049021e2ed2024c0050de600d455f8d2700920014029803919ae01a468b404b86ea329201cc04b0706001402580391a6e19bc68b80bd176900e600286f3006a2afc01c8c691a4e4afc384872d182a2d02029c0051769012e0028053009634da029c005194a1bcc01a8abf041a00e4693870b2a0d00e6002803880970014652903f000a0bd400086f3006a2afc1a68d268073014c5da4035815a001602e8004803f209c6424009a0ea40cc07b40058072015401a85e70012001417c9159049a01d402581c10e5e2dec5ae8a4500b63054257801f172e1e3c43d4075800a45645a5406f8a521202033c63d12f601cca69836300e60a64a094045808a229a02ac005003a00148ac8b98806b001401a805522b24054264824d15f250d201ac03509de00a4002915900222b1a02ed1f300090156002801d158100f63408000806b00148ac800515b613241268035007a1ea4384831b02662c8c422934503222b1a01ac00900aa57b401a90eb000900d608b803515e901565618ac1006b00d4002404f857602ec160404d8a2a0002024c34d0001011e96785f3016500fe0dc8fce806f056420f8028804b0bd4000401b92ea01da00cc01b141d003e29180018002003c01b400180860002007c0010086003c01f8ccb00322f8c0148b0b0bc627b40368025199213c40238143027a121c04486c70e9a1e240bf84130aca05541e9912c808f003c00e8b7e807f4ee4000403186d6)))) (q (q (ReplayFast.packedGroup 5 0x4400584e70f6d004e00e8001065e0024021804b002a269c02680210d8643c400c80128003007419780090086012c00a89a7065201240348000803304e4001862703d1004e00e832f002a0ca41c580210012010c02589a70d8643c400c83830022013c0b2801301a64314012801b00ee3ba401a40258706291c4e690e8803704f473e8dab000600e40164015803a0cbc1c1801500e200440128013069a0142009c01b1f72004a028c01d065e0ca40b287c712d225fc78e89cd05f1012e013801127b605340048073009249bc03a803d006e014424c80231f2a0194031800f019500f600e8021009600f203ac01d24de008400893db00ea00dc0258e5c80eb004400480490932019417c4073865a0072009c01d0126004a035c00900ba0b5c02d81d6809b0b5c026403da9aa01aa019c0091599008e0118033007a3672037c03f002a06840388063004603b4019803d81ea3d32019c0e701e23662011cd971e9203cc7a5400d804600340b540239e9e35fc079802280270ca431e40038026012400e8027000649bc0198037007a012e2e0804b07ce0ca40474013804e000c9378037002611f423f804a80d74a7c0254069883200ca000c0a300010016002808d0001019e00280b680c7001407c405f80020014035405d800a1aa202dc00521dd015e0028dee80ab00144d04053800a42ca028c0050a7d013e002836c809b00149a0404ba8760002024c66d0001011e0028142808b001452a4043800a0892020c5ed000100fe00282f6807b001419e40398be6000201ac00514ed00ce32880008053001419e801c80070004a3d800280434b3c00040039cce397c0788d5300fe00040198e4f003a00a47348e671cbe03c46a992a50006039c73184031c92193c01080511c763a242d383208067397c73380f12bde354a014ce5f01ba399a013d47b000100960058976803b433c000401387d200449ed400f81de00ec020400d805235fa005c00b000251ec002800101b2050c176866d008e01041068c1501d61cc439986890f1a18ac8ed8568801700040d0803f008e0014000947b029a050c1048041044a00ec7194009808e0002003c0a5023500160218001802200240128001000a420c013837910be0342002c0010cde009400280bd002500160028001004a14a41b690fa800b00040588f06800300340228001004a038c003813d004a00d403e90870e1e1d9c05a9443010d00060068045027a00940028097001601dc031870720e60d3400790b50001002e1ba800a800b0034022813d09ce00141ba814d044a03047194005808a003427380890f1204f4012801d000a00cc2b3870f0072) (ReplayFast.packedGroup 3 0xaa007c0010016038402f400780922b6c7ca8ac080070024005805f022201740028001002a038c003800f0006009c00b400f827a2c7a003c00100160014004805d00be044400a80e3070601cc0078007027a011c00c816b076e093400f4019804e00ea007c00b000a0024025802700da003c6aa4015809601cc0108015027a000c00c80df204200e401e8036803300cc01380ea802b0074025807315920cbc02b806080170004010800b21e21b0ca5b8013173200e402c4013804e00c2005c01d00960cbc4d34001803a012c010800900860cbc00a89a721e21b0c026800103d2004c08d8067001628ac17680448017)) (q (ReplayFast.packedGroup 2 0xf403740078006002400881a1000201cc01080e3007212646c58a031e9d00160138001000a0dac071807300060684004804909320e2c582800d0576027c6018d4a800b000c0d0802100aa00e40118d0b0079000e008800b00be0444004805d000a00040398003000e003c00a802714f100560048f4f004e) (q (ReplayFast.packedGroup 1 0x52dc4d24007870600040258021009200fc02982d700b601ac7c9836b015e033c01784450b3a163471c400580060e0c01085d9000a093400390210072) (ReplayFast.packedGroup 0 0x148021008200840008003000e001487886c30026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32979 : (runProg 6 (evenMask 217) (s32979,get4 s32979 0) p32979).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h84 h90 h95 h98 h107 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32979 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4042 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R Z4847 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,(R (R Z5368 u38 38) u90 90),Z1829,Z1829⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6996 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4239 u22 22) u53 53),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z986,Z4972,Z986,Z986⟩,⟨(R u71 Z2023 71),(R Z5528 u53 53),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3322,(R Z7223 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z361 71),Z4442,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R Z5107 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5712 u38 38),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3521,(R Z7491 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z572 u28 28),(R Z4749 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u95 Z1591 95),(R (R Z5243 u22 22) u53 53),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2504,Z6801,Z2504,Z2504⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4083,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z805 u76 76),(R Z4884 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5410 u90 90),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u56 Z2888 56),Z7061,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z288,(R Z4283 u90 90),Z288,Z288⟩,⟨Z1072,Z5000,Z1072,Z1072⟩,⟨(R Z2081 u120 120),Z5570,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3375,(R Z7303 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z418 65),(R Z4523 u38 38),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5140 u38 38) u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u126 Z2380 126),Z5772,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3593,(R Z7590 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z650,(R (R Z4771 u22 22) u76 76),Z650,Z650⟩,⟨(R u95 Z1642 95),(R Z5272 u22 22),(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨(R (R u114 (R Z2610 u98 98) 114) u122 122),(R (R Z6840 u28 28) u98 98),(R (R u114 (R Z2610 u98 98) 114) u122 122),(R (R u114 (R Z2610 u98 98) 114) u122 122)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4142 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R (R Z4921 u22 22) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1921,Z5449,Z1921,Z1921⟩,⟨(R u57 Z3022 57),(R Z7097 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4331,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1127 u118 118),(R (R (R Z5057 u22 22) u84 84) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2151,Z5609,Z2151,Z2151⟩,⟨Z3427,Z7338,Z3427,Z3427⟩⟩,⟨⟨Z460,Z4630,Z460,Z460⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5188 u53 53) u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6731,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3642,(R Z7692 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z683,(R (R Z4794 u76 76) u90 90),Z683,Z683⟩,⟨(R u65 Z1701 65),(R Z5319 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,Z6888,Z2645,Z2645⟩,Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4197 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R Z4947 u90 90),Z943,Z943⟩,⟨(R u7 Z1987 7),Z5486,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R (R Z7148 u98 98) u108 108),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4391,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5081 u84 84) u90 90),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R (R u107 Z2241 107) u123 123),(R (R Z5659 u38 38) u53 53),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3469,(R Z7419 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R Z519 u43 43),Z4704,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 Z1530 126),(R Z5214 u22 22),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2463,(R Z6754 u28 28),Z2463,Z2463⟩,⟨Z3708,(R Z7757 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z704,(R Z4819 u76 76),Z704,Z704⟩,⟨(R u107 Z1796 107),(R Z5342 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2675,(R Z6922 u28 28),Z2675,Z2675⟩,(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4052 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z770,(R (R Z4854 u38 38) u76 76),Z770,Z770⟩,⟨Z1833,(R Z5375 u90 90),Z1833,Z1833⟩,⟨Z2825,Z7037,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4255 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z994 u28 28),Z4981,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z2052 u38 38),(R Z5535 u38 38),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3335,Z7243,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z365 71),Z4463,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1274 121),(R Z5117 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2326,(R Z5727 u38 38),Z2326,Z2326⟩,⟨Z3564,(R Z7512 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z620,(R (R Z4754 u76 76) u84 84),Z620,Z620⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5250 u22 22),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u57 Z2522 57),(R Z6808 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4095,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z809 u76 76),(R (R Z4904 u22 22) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1894 u38 38) u53 53),Z5421,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u56 Z2897 56),Z7070,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z292,(R Z4296 u90 90),Z292,Z292⟩,⟨Z1103,Z5014,Z1103,Z1103⟩,⟨(R u57 Z2100 57),Z5588,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3384,(R Z7322 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z427 65),(R Z4547 u38 38),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1368 95),(R (R Z5146 u38 38) u84 84),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R u126 Z2388 126),Z5818,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3613,(R Z7594 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z654,(R (R Z4776 u22 22) u76 76),Z654,Z654⟩,⟨Z1649,(R Z5287 u22 22),Z1649,Z1649⟩,⟨Z2619,(R Z6846 u28 28),Z2619,Z2619⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4152 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),(R Z4929 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1954,(R Z5457 u38 38),Z1954,Z1954⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7102,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4342,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R (R Z5063 u22 22) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5625,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3434,(R Z7357 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4635 u53 53),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1447,(R (R Z5196 u22 22) u90 90),Z1447,Z1447⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6735,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3649,(R Z7705 u98 98),Z3649,Z3649⟩⟩,⟨⟨Z687,(R Z4801 u76 76),Z687,Z687⟩,⟨Z1714,(R Z5325 u90 90),Z1714,Z1714⟩,⟨Z2652,(R Z6893 u98 98),Z2652,Z2652⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4206 u22 22),Z141,Z141⟩,⟨(R Z966 u84 84),Z4953,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),(R Z5504 u53 53),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7165,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4403,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1187,(R Z5088 u84 84),Z1187,Z1187⟩,⟨Z2256,Z5667,Z2256,Z2256⟩,⟨Z3475,Z7437,Z3475,Z3475⟩⟩,⟨⟨Z547,(R (R Z4734 u22 22) u76 76),Z547,Z547⟩,⟨(R u126 Z1542 126),(R Z5220 u22 22),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6767,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3715,(R Z7766 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z714 7),(R Z4826 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1814,(R (R Z5348 u53 53) u90 90),Z1814,Z1814⟩,⟨(R u56 Z2685 56),(R Z6928 u108 108),(R u56 Z2685 56),(R u56 Z2685 56)⟩,(R (R Z4008 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4060 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z780,(R Z4861 u76 76),Z780,Z780⟩,⟨Z1838,(R Z5390 u90 90),Z1838,Z1838⟩,⟨(R u127 Z2865 127),Z7042,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4260 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z4987 u53 53),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2067,Z5544,Z2067,Z2067⟩,⟨Z3351,(R Z7274 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z369 71),Z4475,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1280 121),(R (R Z5127 u38 38) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,(R Z5736 u38 38),Z2336,Z2336⟩,⟨Z3570,(R Z7529 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z629,(R (R Z4758 u76 76) u84 84),Z629,Z629⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5256 u22 22),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6814 u108 108),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4115,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R Z4908 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1900,Z5433,Z1900,Z1900⟩,⟨(R u57 Z2945 57),Z7075,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z296,(R Z4308 u90 90),Z296,Z296⟩,⟨Z1108,Z5029,Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R Z5594 u53 53),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3390,(R Z7328 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z436,Z4570,Z436,Z436⟩,⟨Z1375,(R (R Z5153 u53 53) u84 84),Z1375,Z1375⟩,⟨(R u126 Z2394 126),Z5830,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3617,(R Z7607 u98 98),Z3617,Z3617⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4784 u76 76) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1659,(R Z5296 u22 22),Z1659,Z1659⟩,⟨Z2632,Z6864,Z2632,Z2632⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4170 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z887 u22 22) u50 50),(R Z4937 u90 90),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R (R Z1973 u98 98) u118 118),Z5465,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u123 123),(R Z7124 u108 108),(R (R (R Z3118 u108 108) u122 122) u123 123),(R (R (R Z3118 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z320 71),Z4352,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5069 u22 22) u53 53) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2188 u98 98) u108 108) u122 122),(R Z5634 u53 53),(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R (R Z2188 u98 98) u108 108) u122 122)⟩,⟨Z3443,Z7385,Z3443,Z3443⟩⟩,⟨⟨(R Z491 u90 90),Z4654,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5201 u22 22) u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2438 107),Z6741,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3663,(R Z7728 u108 108),Z3663,Z3663⟩⟩,⟨⟨Z693,(R Z4806 u76 76),Z693,Z693⟩,⟨(R (R Z1738 u38 38) u50 50),(R Z5330 u90 90),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R Z2661 u123 123),(R Z6897 u108 108),(R Z2661 u123 123),(R Z2661 u123 123)⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨Z163,(R Z4215 u22 22),Z163,Z163⟩,⟨Z971,Z4961,Z971,Z971⟩,⟨(R u71 Z2010 71),Z5513,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7192 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4422,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,(R Z5092 u84 84),Z1210,Z1210⟩,⟨Z2260,Z5682,Z2260,Z2260⟩,⟨Z3500,(R Z7448 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z553,(R Z4738 u76 76),Z553,Z553⟩,⟨(R u95 Z1581 95),(R Z5227 u22 22),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2488,(R Z6783 u28 28),Z2488,Z2488⟩,⟨Z3729,(R (R Z7808 u98 98) u108 108),Z3729,Z3729⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4834 u53 53) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1821,(R Z5355 u90 90),Z1821,Z1821⟩,⟨Z2700,(R Z6936 u28 28),Z2700,Z2700⟩,(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4067,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z798,(R Z4876 u76 76),Z798,Z798⟩,⟨Z1854,(R Z5398 u90 90),Z1854,Z1854⟩,⟨(R Z2874 u120 120),Z7055,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4271 u38 38) u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1058,Z4994,Z1058,Z1058⟩,⟨(R Z2077 u120 120),(R Z5562 u53 53),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3357,(R Z7297 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z389 1),Z4494,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5133 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2345 u125 125),Z5761,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3577,Z7581,Z3577,Z3577⟩⟩,⟨⟨Z644,(R (R (R Z4764 u53 53) u76 76) u84 84),Z644,Z644⟩,⟨(R u95 Z1635 95),(R (R (R Z5264 u22 22) u38 38) u53 53),(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨(R u121 Z2550 121),Z6832,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4128 u84 84) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R Z4914 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1911,(R Z5443 u38 38),Z1911,Z1911⟩,⟨(R u121 Z2962 121),Z7084,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4322,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1119,(R Z5038 u53 53),Z1119,Z1119⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5601 u38 38),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3420,(R Z7333 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z452,Z4582,Z452,Z452⟩,⟨(R Z1391 u123 123),(R Z5173 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2422 u43 43) u63 63),(R Z5864 u53 53),(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3632,(R Z7628 u108 108),Z3632,Z3632⟩⟩,⟨⟨Z679,(R (R (R Z4788 u38 38) u76 76) u90 90),Z679,Z679⟩,⟨(R u1 Z1672 1),(R Z5314 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2638,Z6884,Z2638,Z2638⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4191 u22 22) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R (R Z4941 u38 38) u90 90),Z917,Z917⟩,⟨Z1977,Z5471,Z1977,Z1977⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7134 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),Z4376,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R (R Z5076 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z5653 u38 38),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3452,(R Z7407 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z514,Z4667,Z514,Z514⟩,⟨(R u95 Z1485 95),(R Z5208 u22 22),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6749,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3690,(R Z7749 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z700,(R Z4814 u76 76),Z700,Z700⟩,⟨(R Z1789 u43 43),(R (R Z5336 u53 53) u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2666,Z6905,Z2666,Z2666⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨Z180,(R Z4227 u22 22),Z180,Z180⟩,⟨Z977,Z4967,Z977,Z977⟩,⟨(R u71 Z2018 71),Z5522,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3317,Z7204,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z341 7),Z4431,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5098 u53 53) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2266 u43 43),Z5691,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3506,(R Z7470 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z561,(R Z4743 u76 76),Z561,Z561⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5235 u22 22),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2500,Z6793,Z2500,Z2500⟩,Z3737⟩,⟨⟨(R u71 Z742 71),(R Z4841 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,(R Z5361 u90 90),Z1825,Z1825⟩,⟨Z2758,(R Z6942 u108 108),Z2758,Z2758⟩,(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4043 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u95 (R u71 Z751 71) 95),(R (R Z4849 u38 38) u76 76),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1830,(R (R (R Z5369 u38 38) u53 53) u90 90),Z1830,Z1830⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z6997 u28 28) u108 108),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z194,(R (R Z4240 u22 22) u53 53),Z194,Z194⟩,⟨Z989,(R Z4975 u53 53),Z989,Z989⟩,⟨Z2030,Z5530,Z2030,Z2030⟩,⟨Z3323,Z7232,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z362 71),Z4443,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),(R Z5108 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5713 u38 38) u53 53),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3525,Z7494,Z3525,Z3525⟩⟩,⟨⟨Z599,(R (R (R Z4751 u22 22) u76 76) u84 84),Z599,Z599⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5245 u22 22),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R Z2505 u108 108),(R Z6802 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4084,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z806 u76 76),(R (R Z4885 u53 53) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1869 u108 108),(R (R Z5413 u53 53) u90 90),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z7064 u108 108),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨Z289,(R Z4284 u90 90),Z289,Z289⟩,⟨Z1073,(R (R Z5008 u38 38) u53 53),Z1073,Z1073⟩,⟨(R Z2082 u120 120),Z5579,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3376,Z7314,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z421 65),(R Z4535 u38 38),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5141 u38 38) u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u126 Z2382 126),(R Z5779 u53 53),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3594,(R Z7591 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z651,(R (R Z4772 u22 22) u76 76),Z651,Z651⟩,⟨Z1643,(R (R Z5273 u22 22) u53 53),Z1643,Z1643⟩,⟨(R (R (R u114 (R Z2611 u98 98) 114) u118 118) u122 122),(R Z6841 u28 28),(R (R (R u114 (R Z2611 u98 98) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u98 98) 114) u118 118) u122 122)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4144 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),(R Z4922 u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1922,(R Z5450 u53 53),Z1922,Z1922⟩,⟨(R u57 Z3033 57),(R Z7099 u98 98),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4332,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1128 u118 118),(R (R Z5058 u22 22) u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5610,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3428,(R Z7339 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z462,Z4631,Z462,Z462⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5193 u22 22) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2428 107),Z6732,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3644,(R (R Z7693 u28 28) u108 108),Z3644,Z3644⟩⟩,⟨⟨Z684,(R (R (R Z4795 u53 53) u76 76) u90 90),Z684,Z684⟩,⟨(R u65 Z1703 65),(R Z5320 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,Z6889,Z2646,Z2646⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4199 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,(R (R Z4948 u53 53) u90 90),Z958,Z958⟩,⟨(R u7 Z1990 7),Z5489,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z3245 127),Z7153,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4392,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R (R Z5083 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2253,(R Z5661 u38 38),Z2253,Z2253⟩,⟨Z3470,Z7421,Z3470,Z3470⟩⟩,⟨⟨(R u107 Z535 107),(R Z4715 u53 53),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 Z1535 126),(R Z5215 u22 22),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2472,(R Z6760 u108 108),Z2472,Z2472⟩,⟨Z3710,(R (R Z7759 u28 28) u108 108),Z3710,Z3710⟩⟩,⟨⟨Z705,(R Z4821 u76 76),Z705,Z705⟩,⟨(R u107 Z1799 107),(R Z5344 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2676,(R Z6924 u98 98),Z2676,Z2676⟩,(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4055 u22 22),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z771,(R (R (R Z4855 u38 38) u53 53) u76 76),Z771,Z771⟩,⟨Z1834,(R Z5377 u90 90),Z1834,Z1834⟩,⟨(R u56 Z2832 56),Z7038,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4256 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z996 u28 28),Z4983,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2057,(R (R Z5538 u38 38) u53 53),Z2057,Z2057⟩,⟨Z3337,(R Z7244 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z366 71),(R Z4469 u38 38),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R Z5119 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2330,(R (R Z5728 u38 38) u53 53),Z2330,Z2330⟩,⟨Z3566,Z7515,Z3566,Z3566⟩⟩,⟨⟨Z621,(R (R Z4755 u76 76) u84 84),Z621,Z621⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5251 u22 22),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6810 u98 98),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4103,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z810 u76 76),(R (R Z4905 u84 84) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1895 u38 38) u53 53),Z5423,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7071,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z293,(R (R Z4298 u53 53) u90 90),Z293,Z293⟩,⟨Z1104,Z5016,Z1104,Z1104⟩,⟨(R u57 Z2102 57),Z5590,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3385,(R Z7324 u98 98),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z428 65),Z4559,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1370,(R Z5149 u84 84),Z1370,Z1370⟩,⟨(R u126 Z2390 126),(R Z5819 u53 53),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3614,(R Z7595 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z657,(R (R Z4777 u22 22) u76 76),Z657,Z657⟩,⟨Z1650,(R (R Z5288 u22 22) u53 53),Z1650,Z1650⟩,⟨Z2620,(R Z6856 u98 98),Z2620,Z2620⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4161 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z859,(R Z4932 u22 22),Z859,Z859⟩,⟨Z1959,(R Z5459 u38 38),Z1959,Z1959⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7103 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4343,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R (R Z5065 u22 22) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2183 u98 98) u108 108) u122 122),Z5627,(R (R (R Z2183 u98 98) u108 108) u122 122),(R (R (R Z2183 u98 98) u108 108) u122 122)⟩,⟨Z3437,(R (R Z7358 u28 28) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R Z488 u76 76),(R Z4636 u53 53),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z5197 u22 22) u38 38) u90 90),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u107 Z2434 107),Z6737,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3651,(R (R Z7708 u98 98) u108 108),Z3651,Z3651⟩⟩,⟨⟨Z689,(R (R Z4802 u38 38) u76 76),Z689,Z689⟩,⟨(R Z1734 u38 38),(R Z5327 u90 90),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2655,Z6894,Z2655,Z2655⟩,(R (R Z3983 u22 22) u76 76)⟩⟩,⟨⟨⟨Z160,(R Z4207 u22 22),Z160,Z160⟩,⟨(R Z967 u84 84),Z4954,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1996 7),Z5509,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7176,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z334,(R Z4407 u53 53),Z334,Z334⟩,⟨(R u56 Z1191 56),(R Z5089 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2257,(R Z5668 u53 53),Z2257,Z2257⟩,⟨Z3489,Z7439,Z3489,Z3489⟩⟩,⟨⟨Z548,(R (R Z4735 u76 76) u90 90),Z548,Z548⟩,⟨(R u126 Z1546 126),(R Z5223 u22 22),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6779,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3725,(R Z7768 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R u7 Z716 7),(R Z4828 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,(R Z5350 u90 90),Z1818,Z1818⟩,⟨Z2686,Z6931,Z2686,Z2686⟩,(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4063,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z783,(R Z4863 u76 76),Z783,Z783⟩,⟨Z1843,(R Z5392 u90 90),Z1843,Z1843⟩,⟨(R u127 Z2866 127),(R Z7043 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,Z4989,Z1051,Z1051⟩,⟨Z2069,Z5546,Z2069,Z2069⟩,⟨Z3352,(R Z7283 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z370 71),Z4485,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1282 u90 90),(R Z5128 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2339,(R (R Z5743 u38 38) u53 53),Z2339,Z2339⟩,⟨Z3572,(R Z7568 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z631,(R (R Z4760 u76 76) u84 84),Z631,Z631⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5258 u22 22) u38 38),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2544 121),Z6816,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4116,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R Z4909 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,Z5435,Z1902,Z1902⟩,⟨(R u57 Z2947 57),(R Z7078 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z297,Z4315,Z297,Z297⟩,⟨Z1113,Z5031,Z1113,Z1113⟩,⟨(R u121 Z2119 121),Z5596,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3412,Z7330,Z3412,Z3412⟩⟩,⟨⟨Z440,Z4571,Z440,Z440⟩,⟨(R u95 Z1378 95),(R Z5165 u84 84),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2396,(R Z5833 u53 53),Z2396,Z2396⟩,⟨Z3618,(R (R Z7608 u98 98) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4785 u76 76) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z5305 u22 22),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,(R Z6865 u108 108),Z2634,Z2634⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4172 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u114 Z897 114),(R Z4938 u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1974 u118 118),Z5466,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z3119 u122 122) u123 123),(R Z7131 u28 28),(R (R Z3119 u122 122) u123 123),(R (R Z3119 u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4355 u53 53),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R (R Z5071 u22 22) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2226 107),Z5636,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3445,Z7398,Z3445,Z3445⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4655,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u95 Z1475 95),(R (R Z5203 u22 22) u90 90),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6743,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3665,(R (R Z7741 u28 28) u98 98),Z3665,Z3665⟩⟩,⟨⟨Z695,(R (R Z4809 u53 53) u76 76),Z695,Z695⟩,⟨Z1765,(R Z5332 u90 90),Z1765,Z1765⟩,⟨(R Z2663 u123 123),Z6898,(R Z2663 u123 123),(R Z2663 u123 123)⟩,(R (R Z3987 u76 76) u90 90)⟩⟩,⟨⟨⟨Z164,(R Z4216 u22 22),Z164,Z164⟩,⟨Z973,(R Z4962 u53 53),Z973,Z973⟩,⟨(R u71 Z2012 71),Z5514,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3302 126),Z7197,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4424,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R Z5094 u84 84),Z1222,Z1222⟩,⟨Z2261,Z5685,Z2261,Z2261⟩,⟨Z3501,(R (R Z7449 u28 28) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z555,(R Z4739 u76 76),Z555,Z555⟩,⟨(R u95 Z1582 95),(R Z5228 u22 22),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2489,Z6788,Z2489,Z2489⟩,⟨Z3732,(R Z7823 u108 108),Z3732,Z3732⟩⟩,⟨⟨(R u71 Z736 71),(R Z4836 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1822,(R Z5356 u90 90),Z1822,Z1822⟩,⟨(R u114 Z2706 114),(R Z6938 u98 98),(R u114 Z2706 114),(R u114 Z2706 114)⟩,(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4068,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z799,(R Z4878 u76 76),Z799,Z799⟩,⟨Z1863,(R (R Z5399 u53 53) u90 90),Z1863,Z1863⟩,⟨(R u56 (R u54 Z2882 54) 56),Z7056,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4274 u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1064,Z4995,Z1064,Z1064⟩,⟨Z2078,Z5564,Z2078,Z2078⟩,⟨Z3359,(R Z7299 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z392 1),Z4508,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5134 u53 53) u84 84),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2346 u125 125),Z5766,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3579,(R Z7584 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z646,(R (R Z4766 u76 76) u84 84),Z646,Z646⟩,⟨(R u95 Z1637 95),(R (R Z5266 u22 22) u38 38),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u121 Z2551 121),Z6834,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4131 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R Z4916 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1914,Z5444,Z1914,Z1914⟩,⟨(R u121 Z2963 121),Z7090,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4324,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1124 u118 118),Z5040,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2126 121),(R Z5603 u38 38),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3422,(R Z7335 u98 98),Z3422,Z3422⟩⟩,⟨⟨Z453,Z4583,Z453,Z453⟩,⟨Z1427,(R (R Z5174 u53 53) u84 84),Z1427,Z1427⟩,⟨(R Z2423 u43 43),Z6713,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3633,(R Z7650 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z680,(R (R Z4789 u76 76) u90 90),Z680,Z680⟩,⟨(R u1 Z1674 1),(R Z5315 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2640,Z6885,Z2640,Z2640⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4192 u22 22) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,(R Z4942 u90 90),Z926,Z926⟩,⟨(R u7 Z1981 7),Z5481,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3202 126),(R Z7135 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4379 u38 38),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5077 u38 38) u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z5655 u38 38),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3454,Z7412,Z3454,Z3454⟩⟩,⟨⟨(R Z515 u43 43),(R Z4695 u53 53),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u95 Z1487 95),(R Z5210 u22 22),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2454,Z6750,Z2454,Z2454⟩,⟨Z3691,(R Z7752 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z701,(R (R Z4815 u38 38) u76 76),Z701,Z701⟩,⟨(R Z1790 u43 43),(R Z5338 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2671 56),Z6906,(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4228 u22 22),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z980,(R Z4968 u38 38),Z980,Z980⟩,⟨(R u71 Z2019 71),Z5524,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,(R Z7211 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z342 7),Z4432,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5100 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2267 u43 43),(R Z5703 u53 53),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3512,(R Z7479 u108 108),Z3512,Z3512⟩⟩,⟨⟨Z564,(R Z4744 u76 76),Z564,Z564⟩,⟨(R u127 (R u95 Z1588 95) 127),(R (R Z5236 u22 22) u38 38),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R Z2501 u108 108),Z6795,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3739⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4842 u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1826,(R (R Z5363 u38 38) u90 90),Z1826,Z1826⟩,⟨Z2761,(R Z6961 u28 28),Z2761,Z2761⟩,(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4044 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,(R (R Z4851 u38 38) u76 76),Z758,Z758⟩,⟨Z1831,(R (R Z5371 u38 38) u90 90),Z1831,Z1831⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6999 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4247 u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z992 u28 28),Z4977,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u56 Z2038 56),(R Z5532 u38 38),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3326,(R Z7240 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z363 71),Z4451,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1244 57),(R Z5113 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5715 u38 38),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3547,(R Z7497 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z609,(R (R (R Z4752 u76 76) u84 84) u90 90),Z609,Z609⟩,⟨(R u127 (R u95 Z1594 95) 127),(R (R Z5247 u22 22) u38 38),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R Z2506 u108 108),Z6804,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4091,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z807 u76 76),(R Z4887 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1870 u98 98) u108 108),Z5419,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u56 (R u54 Z2891 54) 56),Z7068,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨Z290,(R Z4288 u90 90),Z290,Z290⟩,⟨Z1074,(R Z5010 u38 38),Z1074,Z1074⟩,⟨Z2083,(R Z5582 u53 53),Z2083,Z2083⟩,⟨Z3380,Z7320,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4539 u38 38) u53 53),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),(R (R Z5143 u38 38) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2384 126),Z5781,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3595,(R Z7592 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z652,(R (R (R Z4773 u22 22) u38 38) u76 76),Z652,Z652⟩,⟨Z1644,(R Z5275 u22 22),Z1644,Z1644⟩,⟨(R (R (R u114 (R Z2612 u98 98) 114) u118 118) u122 122),(R Z6843 u28 28),(R (R (R u114 (R Z2612 u98 98) 114) u118 118) u122 122),(R (R (R u114 (R Z2612 u98 98) 114) u118 118) u122 122)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4148 u38 38) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),(R (R Z4926 u22 22) u38 38),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1923,Z5452,Z1923,Z1923⟩,⟨Z3071,Z7100,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z314 7),Z4339,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R (R Z5061 u22 22) u84 84),Z1129,Z1129⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5613 u53 53),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3430,Z7340,Z3430,Z3430⟩⟩,⟨⟨Z473,Z4632,Z473,Z473⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5194 u22 22) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u127 Z2430 127),Z6733,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3645,(R Z7694 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z685,(R (R Z4797 u76 76) u90 90),Z685,Z685⟩,⟨(R u65 Z1704 65),(R Z5322 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2649,Z6890,Z2649,Z2649⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4200 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z961,(R Z4950 u90 90),Z961,Z961⟩,⟨(R u7 Z1992 7),Z5492,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u95 Z3246 95) 127),(R Z7154 u108 108),(R u127 (R u95 Z3246 95) 127),(R u127 (R u95 Z3246 95) 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4394,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R (R Z5084 u53 53) u84 84) u90 90),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2254,Z5664,Z2254,Z2254⟩,⟨Z3471,(R Z7434 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u107 Z538 107),(R Z4716 u53 53),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 Z1536 126),(R Z5217 u22 22),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6764,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3712,(R Z7761 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4822 u53 53) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 Z1805 107),(R Z5345 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2683 56),Z6925,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R (R Z4006 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4058 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z774,(R (R Z4857 u38 38) u76 76),Z774,Z774⟩,⟨Z1836,(R (R Z5378 u53 53) u90 90),Z1836,Z1836⟩,⟨(R (R Z2851 u53 53) u63 63),Z7039,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4258 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,Z4984,Z1023,Z1023⟩,⟨Z2058,(R Z5540 u38 38),Z2058,Z2058⟩,⟨Z3339,(R (R Z7253 u28 28) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z367 71),(R Z4472 u38 38),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R Z5120 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,(R Z5730 u38 38),Z2332,Z2332⟩,⟨Z3568,(R Z7518 u108 108),Z3568,Z3568⟩⟩,⟨⟨Z625,(R (R Z4756 u76 76) u84 84),Z625,Z625⟩,⟨(R u95 Z1600 95),(R Z5253 u22 22),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6811,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4107 u53 53),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R Z4906 u84 84),Z811,Z811⟩,⟨(R Z1897 u53 53),Z5424,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2940 57),(R Z7072 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z294,(R (R Z4300 u53 53) u90 90),Z294,Z294⟩,⟨Z1105,(R Z5017 u53 53),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5591,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3386,Z7326,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z430 65),Z4562,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1372 95),(R Z5150 u84 84),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u126 Z2391 126),Z5821,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3615,(R Z7596 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z663,(R (R (R Z4780 u22 22) u53 53) u76 76),Z663,Z663⟩,⟨Z1652,(R Z5290 u22 22),Z1652,Z1652⟩,⟨Z2623,(R Z6858 u98 98),Z2623,Z2623⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4162 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,(R (R Z4933 u22 22) u53 53),Z864,Z864⟩,⟨Z1965,(R (R Z5460 u38 38) u53 53),Z1965,Z1965⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7104,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4344,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R (R Z5066 u22 22) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),(R Z5628 u53 53),(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,⟨Z3439,(R Z7360 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4643,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z5198 u22 22) u90 90),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u127 Z2435 127),(R Z6738 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3653,(R Z7714 u108 108),Z3653,Z3653⟩⟩,⟨⟨Z690,(R Z4803 u76 76),Z690,Z690⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z5328 u90 90),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2658,Z6895,Z2658,Z2658⟩,(R (R Z3984 u22 22) u76 76)⟩⟩,⟨⟨⟨Z161,(R (R Z4211 u22 22) u38 38),Z161,Z161⟩,⟨(R Z968 u84 84),Z4956,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1997 7),(R Z5510 u38 38),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7189,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4408 u53 53),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 Z1200 56),(R Z5090 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2258,Z5670,Z2258,Z2258⟩,⟨Z3491,(R Z7440 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z550,(R Z4736 u76 76),Z550,Z550⟩,⟨(R Z1547 u90 90),(R (R Z5224 u22 22) u38 38),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2482,Z6780,Z2482,Z2482⟩,⟨Z3726,(R Z7798 u98 98),Z3726,Z3726⟩⟩,⟨⟨(R u7 Z720 7),(R Z4830 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,(R (R Z5352 u38 38) u90 90),Z1819,Z1819⟩,⟨(R u114 Z2694 114),Z6934,(R u114 Z2694 114),(R u114 Z2694 114)⟩,(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4064,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z788,(R (R Z4864 u53 53) u76 76),Z788,Z788⟩,⟨Z1850,(R (R Z5393 u53 53) u90 90),Z1850,Z1850⟩,⟨(R u127 Z2868 127),(R Z7049 u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z247,(R Z4264 u90 90),Z247,Z247⟩,⟨Z1053,(R Z4991 u38 38),Z1053,Z1053⟩,⟨Z2071,Z5549,Z2071,Z2071⟩,⟨Z3353,(R Z7288 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z386,Z4486,Z386,Z386⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5130 u84 84),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u125 125),(R Z5745 u38 38),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3574,Z7572,Z3574,Z3574⟩⟩,⟨⟨Z632,(R (R Z4761 u76 76) u84 84),Z632,Z632⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5260 u22 22) u38 38),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6829 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4123 u22 22) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z825 1),(R Z4911 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1903,Z5438,Z1903,Z1903⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7080,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z4316,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1114,Z5034,Z1114,Z1114⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5598 u38 38),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3413,Z7331,Z3413,Z3413⟩⟩,⟨⟨Z447,(R Z4575 u53 53),Z447,Z447⟩,⟨(R u95 Z1379 95),(R Z5167 u84 84),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2401,Z5845,Z2401,Z2401⟩,⟨Z3619,(R Z7614 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4786 u76 76) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R (R Z5308 u22 22) u53 53),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,(R Z6874 u108 108),Z2635,Z2635⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4176 u53 53) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u114 Z909 114),(R Z4939 u90 90),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5468,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u123 123),(R Z7132 u28 28),(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R (R Z3120 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z322 71),Z4363,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R (R Z5074 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2230 107),Z5645,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3449,Z7400,Z3449,Z3449⟩⟩,⟨⟨Z493,(R Z4659 u53 53),Z493,Z493⟩,⟨(R u95 Z1476 95),(R (R (R Z5204 u22 22) u53 53) u90 90),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u127 Z2441 127),(R Z6744 u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3670,(R (R Z7743 u28 28) u98 98),Z3670,Z3670⟩⟩,⟨⟨Z696,(R Z4811 u76 76),Z696,Z696⟩,⟨(R Z1787 u43 43),(R Z5333 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2664 u123 123),Z6899,(R Z2664 u123 123),(R Z2664 u123 123)⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨Z165,(R Z4223 u22 22),Z165,Z165⟩,⟨Z974,Z4964,Z974,Z974⟩,⟨(R u71 Z2013 71),Z5519,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3303 126),(R Z7198 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4427 u38 38),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),(R Z5095 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2262,Z5688,Z2262,Z2262⟩,⟨Z3503,(R Z7451 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z557,(R (R Z4740 u38 38) u76 76),Z557,Z557⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5230 u22 22),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2490,(R Z6789 u108 108),Z2490,Z2490⟩,Z3733⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4838 u38 38) u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1823,(R Z5358 u90 90),Z1823,Z1823⟩,⟨(R (R Z2717 u84 84) u120 120),Z6939,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4071,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z800,(R (R Z4879 u53 53) u76 76),Z800,Z800⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5401 u90 90),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u56 Z2884 56),(R Z7058 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4275 u90 90),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1067,Z4997,Z1067,Z1067⟩,⟨(R Z2079 u120 120),Z5567,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3372,Z7300,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z398 1),(R Z4515 u38 38),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z5136 u84 84),Z1341,Z1341⟩,⟨(R Z2347 u125 125),Z5769,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3589,Z7586,Z3589,Z3589⟩⟩,⟨⟨Z647,(R (R (R Z4768 u22 22) u76 76) u90 90),Z647,Z647⟩,⟨(R u95 Z1638 95),(R Z5269 u22 22),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u114 Z2590 114),(R Z6835 u108 108),(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4135 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R (R Z4917 u53 53) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,Z5446,Z1919,Z1919⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7091 u108 108),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4327 u38 38),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1125 u118 118),Z5049,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2128 121),(R (R Z5604 u38 38) u53 53),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3424,Z7336,Z3424,Z3424⟩⟩,⟨⟨Z456,Z4623,Z456,Z456⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5183 u53 53) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2425 u63 63),Z6715,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3635,Z7676,Z3635,Z3635⟩⟩,⟨⟨Z681,(R (R Z4791 u76 76) u90 90),Z681,Z681⟩,⟨(R u65 Z1698 65),(R (R Z5316 u38 38) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2642,Z6886,Z2642,Z2642⟩,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4195 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,(R Z4944 u90 90),Z938,Z938⟩,⟨(R u7 Z1984 7),Z5483,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3203 126),(R Z7145 u98 98),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4383,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5078 u84 84) u90 90),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z5656 u38 38),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3456,(R Z7413 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z517 u43 43),(R Z4696 u53 53),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1490,(R (R Z5211 u22 22) u38 38),Z1490,Z1490⟩,⟨Z2459,Z6751,Z2459,Z2459⟩,⟨Z3692,(R Z7753 u28 28),Z3692,Z3692⟩⟩,⟨⟨Z702,(R Z4816 u76 76),Z702,Z702⟩,⟨(R Z1791 u43 43),(R Z5340 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2673 56),Z6919,(R u56 Z2673 56),(R u56 Z2673 56)⟩,(R Z3995 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4235 u22 22),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z982,Z4969,Z982,Z982⟩,⟨(R u71 Z2021 71),Z5525,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,Z7216,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z343 7),Z4439,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5103 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2295,(R Z5709 u38 38),Z2295,Z2295⟩,⟨Z3517,(R Z7484 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R Z569 u28 28),(R Z4746 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5237 u22 22),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R Z2502 u108 108),(R Z6796 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3741⟩,⟨⟨(R u71 Z746 71),(R Z4844 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1827,(R (R Z5365 u38 38) u90 90),Z1827,Z1827⟩,⟨Z2764,(R Z6972 u28 28),Z2764,Z2764⟩,(R Z4031 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4051 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z761,(R (R Z4852 u38 38) u76 76),Z761,Z761⟩,⟨Z1832,(R Z5374 u90 90),Z1832,Z1832⟩,⟨(R Z2771 u125 125),(R Z7023 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4248 u22 22),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z993,Z4979,Z993,Z993⟩,⟨(R u56 Z2047 56),(R Z5534 u38 38),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3333,Z7241,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z364 71),Z4462,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R Z5115 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5725 u38 38),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3563,Z7499,Z3563,Z3563⟩⟩,⟨⟨Z615,(R (R Z4753 u76 76) u84 84),Z615,Z615⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5248 u22 22),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2507,Z6807,Z2507,Z2507⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4092,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z808,(R (R Z4899 u53 53) u76 76),Z808,Z808⟩,⟨Z1871,(R Z5420 u38 38),Z1871,Z1871⟩,⟨(R u56 (R u54 Z2894 54) 56),Z7069,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨Z291,(R Z4295 u90 90),Z291,Z291⟩,⟨Z1075,Z5013,Z1075,Z1075⟩,⟨(R u57 Z2089 57),(R Z5587 u38 38),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3382,Z7321,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4540 u38 38) u53 53),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R (R Z5144 u38 38) u53 53) u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u126 Z2386 126),(R Z5784 u53 53),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3596,(R (R Z7593 u28 28) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z653,(R (R Z4774 u22 22) u76 76),Z653,Z653⟩,⟨Z1646,(R Z5285 u22 22),Z1646,Z1646⟩,⟨Z2613,(R (R Z6844 u28 28) u108 108),Z2613,Z2613⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4150 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),(R Z4927 u22 22),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1952,(R Z5456 u38 38),Z1952,Z1952⟩,⟨(R (R Z3092 u58 58) u64 64),Z7101,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4340,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5062 u22 22) u38 38) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5615,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3433,Z7347,Z3433,Z3433⟩⟩,⟨⟨Z484,(R Z4634 u53 53),Z484,Z484⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5195 u22 22) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2432 107),Z6734,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3647,(R Z7695 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z686,(R Z4799 u76 76),Z686,Z686⟩,⟨(R Z1706 u98 98),(R (R Z5323 u53 53) u90 90),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2651,(R Z6891 u28 28),Z2651,Z2651⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4203 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z964 u84 84),Z4952,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1993 7),Z5501,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R u95 Z3247 95) 127),(R Z7163 u108 108),(R u127 (R u95 Z3247 95) 127),(R u127 (R u95 Z3247 95) 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4396,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R (R Z5086 u84 84) u90 90),Z1182,Z1182⟩,⟨Z2255,Z5665,Z2255,Z2255⟩,⟨Z3472,(R Z7436 u98 98),Z3472,Z3472⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4733 u76 76) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1541 126),(R (R Z5218 u22 22) u53 53),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6766,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3713,(R (R Z7764 u28 28) u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z710 7),(R Z4824 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 Z1808 107),(R Z5347 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 Z2684 56),Z6926,(R u56 Z2684 56),(R u56 Z2684 56)⟩,(R (R Z4007 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4059 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z777,(R Z4860 u76 76),Z777,Z777⟩,⟨Z1837,(R Z5380 u90 90),Z1837,Z1837⟩,⟨(R u127 Z2862 127),Z7040,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4259 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1044 u22 22),Z4986,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2061,Z5543,Z2061,Z2061⟩,⟨Z3341,(R Z7255 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z368 71),Z4474,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),(R Z5122 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,(R Z5733 u38 38),Z2334,Z2334⟩,⟨Z3569,Z7520,Z3569,Z3569⟩⟩,⟨⟨Z628,(R (R (R Z4757 u38 38) u76 76) u84 84),Z628,Z628⟩,⟨Z1606,(R (R Z5254 u22 22) u53 53),Z1606,Z1606⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6813,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4114,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R Z4907 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,Z5431,Z1899,Z1899⟩,⟨(R u57 Z2941 57),(R Z7074 u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z295,(R Z4307 u90 90),Z295,Z295⟩,⟨Z1107,Z5019,Z1107,Z1107⟩,⟨(R u121 Z2115 121),Z5593,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3388,Z7327,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z431 65),Z4564,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1373 95),(R Z5152 u84 84),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u126 Z2393 126),(R Z5828 u53 53),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3616,(R Z7605 u98 98),Z3616,Z3616⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4782 u22 22) u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1658,(R (R Z5294 u22 22) u53 53),Z1658,Z1658⟩,⟨Z2630,(R (R Z6859 u98 98) u108 108),Z2630,Z2630⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4163 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z885 u22 22),(R Z4935 u22 22),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z5462 u38 38),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z3115,Z7123,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z319 71),Z4351,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R (R Z5068 u22 22) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2187 u98 98) u122 122),Z5630,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3441,(R Z7384 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4644,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z5200 u22 22) u90 90),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u127 Z2437 127),(R Z6740 u98 98),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3661,(R Z7723 u108 108),Z3661,Z3661⟩⟩,⟨⟨Z692,(R Z4805 u76 76),Z692,Z692⟩,⟨(R Z1736 u50 50),(R (R Z5329 u38 38) u90 90),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2660 u123 123),Z6896,(R Z2660 u123 123),(R Z2660 u123 123)⟩,(R (R Z3985 u76 76) u90 90)⟩⟩,⟨⟨⟨Z162,(R (R Z4212 u22 22) u38 38),Z162,Z162⟩,⟨Z969,Z4958,Z969,Z969⟩,⟨(R u71 Z2007 71),Z5511,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7191,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4415,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u22 22),(R (R Z5091 u38 38) u84 84),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2259,Z5680,Z2259,Z2259⟩,⟨Z3498,Z7442,Z3498,Z3498⟩⟩,⟨⟨Z551,(R Z4737 u76 76),Z551,Z551⟩,⟨(R u95 Z1580 95),(R Z5225 u22 22),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2484,Z6782,Z2484,Z2484⟩,⟨Z3727,(R (R Z7799 u98 98) u108 108),Z3727,Z3727⟩⟩,⟨⟨(R u7 Z723 7),(R Z4831 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,(R Z5353 u90 90),Z1820,Z1820⟩,⟨(R u114 Z2695 114),Z6935,(R u114 Z2695 114),(R u114 Z2695 114)⟩,(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4066,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z794,(R Z4866 u76 76),Z794,Z794⟩,⟨Z1851,(R Z5395 u90 90),Z1851,Z1851⟩,⟨(R u127 Z2869 127),Z7053,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4268 u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1056,Z4992,Z1056,Z1056⟩,⟨Z2074,Z5559,Z2074,Z2074⟩,⟨Z3355,Z7295,Z3355,Z3355⟩⟩,⟨⟨Z387,Z4487,Z387,Z387⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5131 u84 84),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2344 u125 125),(R (R Z5748 u38 38) u53 53),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3575,(R Z7578 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z635,(R (R Z4763 u76 76) u84 84),Z635,Z635⟩,⟨(R u95 Z1633 95),(R (R Z5261 u22 22) u38 38),(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨(R u121 Z2548 121),(R Z6831 u98 98),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3792⟩⟩,⟨⟨⟨Z35,(R (R Z4126 u84 84) u90 90),Z35,Z35⟩,⟨(R u1 Z827 1),(R Z4913 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1905,(R Z5439 u53 53),Z1905,Z1905⟩,⟨(R u121 Z2961 121),Z7082,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4319,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1116,Z5037,Z1116,Z1116⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5600 u38 38),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3415,Z7332,Z3415,Z3415⟩⟩,⟨⟨Z450,(R Z4576 u53 53),Z450,Z450⟩,⟨Z1381,(R Z5170 u84 84),Z1381,Z1381⟩,⟨Z2405,(R Z5848 u53 53),Z2405,Z2405⟩,⟨Z3620,(R Z7623 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4787 u76 76) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1669 1),(R Z5313 u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2637,(R Z6879 u108 108),Z2637,Z2637⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4182 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4940 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z5469 u53 53),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R Z7133 u28 28) u108 108),(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z324 71),Z4371,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5075 u84 84) u90 90),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u107 Z2233 107),(R Z5648 u53 53),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3451,(R Z7401 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z499,Z4666,Z499,Z499⟩,⟨(R u95 Z1484 95),(R (R Z5206 u22 22) u90 90),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6746,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3689,(R (R Z7746 u28 28) u98 98),Z3689,Z3689⟩⟩,⟨⟨Z699,(R Z4813 u76 76),Z699,Z699⟩,⟨Z1788,(R Z5335 u90 90),Z1788,Z1788⟩,⟨(R Z2665 u123 123),Z6900,(R Z2665 u123 123),(R Z2665 u123 123)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨Z166,(R Z4224 u22 22),Z166,Z166⟩,⟨Z976,Z4966,Z976,Z976⟩,⟨(R u71 Z2016 71),(R Z5521 u38 38),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3306 126),Z7200,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4430,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5097 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2264 u43 43),(R Z5689 u53 53),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3505,(R Z7452 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z559,(R Z4741 u76 76),Z559,Z559⟩,⟨(R u95 Z1584 95),(R Z5233 u22 22),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2495,Z6791,Z2495,Z2495⟩,Z3735⟩,⟨⟨(R u71 Z740 71),(R Z4839 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1824,(R (R Z5359 u53 53) u90 90),Z1824,Z1824⟩,⟨Z2757,Z6940,Z2757,Z2757⟩,(R Z4021 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4082,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z804,(R Z4881 u76 76),Z804,Z804⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z5408 u53 53) u90 90),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u56 Z2885 56),(R Z7060 u98 98),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z287,(R Z4276 u90 90),Z287,Z287⟩,⟨Z1070,(R Z4998 u53 53),Z1070,Z1070⟩,⟨(R Z2080 u120 120),(R Z5568 u53 53),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3373,Z7301,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z415 65),(R Z4516 u38 38),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5138 u38 38) u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u126 Z2377 126),(R Z5770 u53 53),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3591,(R (R Z7589 u28 28) u98 98),Z3591,Z3591⟩⟩,⟨⟨Z649,(R (R Z4770 u22 22) u76 76),Z649,Z649⟩,⟨(R u95 Z1640 95),(R Z5270 u22 22),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R (R u114 (R Z2607 u98 98) 114) u118 118) u122 122),Z6837,(R (R (R u114 (R Z2607 u98 98) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u98 98) 114) u118 118) u122 122)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4138 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R Z4919 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1920,Z5447,Z1920,Z1920⟩,⟨(R u57 Z3020 57),Z7096,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4330,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1126 u118 118),(R Z5052 u53 53),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2136,(R Z5606 u38 38),Z2136,Z2136⟩,⟨Z3425,Z7337,Z3425,Z3425⟩⟩,⟨⟨Z459,Z4624,Z459,Z459⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5185 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6716,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3641,Z7681,Z3641,Z3641⟩⟩,⟨⟨Z682,(R (R Z4792 u76 76) u90 90),Z682,Z682⟩,⟨(R u65 Z1700 65),(R Z5317 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2643,Z6887,Z2643,Z2643⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4196 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,(R Z4945 u90 90),Z940,Z940⟩,⟨(R u7 Z1986 7),(R Z5484 u53 53),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3209 126),(R Z7147 u98 98),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4384,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z5658 u38 38),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3458,Z7418,Z3458,Z3458⟩⟩,⟨⟨(R Z518 u43 43),Z4703,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1498 u125 125),(R Z5212 u22 22),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2461,Z6753,Z2461,Z2461⟩,⟨Z3696,(R (R Z7755 u28 28) u108 108),Z3696,Z3696⟩⟩,⟨⟨Z703,(R Z4818 u76 76),Z703,Z703⟩,⟨(R u107 Z1793 107),(R (R Z5341 u38 38) u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2674,Z6920,Z2674,Z2674⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4236 u22 22),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z983,Z4971,Z983,Z983⟩,⟨(R u71 Z2022 71),Z5527,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,(R Z7217 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z344 7),Z4440,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R Z5105 u84 84),Z1235,Z1235⟩,⟨Z2310,(R Z5710 u38 38),Z2310,Z2310⟩,⟨Z3519,Z7490,Z3519,Z3519⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4747 u53 53) u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u95 Z1590 95),(R Z5239 u22 22),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R Z2503 u108 108),Z6799,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3750⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z4845 u53 53) u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1828,(R (R Z5366 u38 38) u90 90),Z1828,Z1828⟩,⟨(R (R Z2766 u118 118) u125 125),Z6976,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R Z4036 u53 53) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32979 ok32979)
