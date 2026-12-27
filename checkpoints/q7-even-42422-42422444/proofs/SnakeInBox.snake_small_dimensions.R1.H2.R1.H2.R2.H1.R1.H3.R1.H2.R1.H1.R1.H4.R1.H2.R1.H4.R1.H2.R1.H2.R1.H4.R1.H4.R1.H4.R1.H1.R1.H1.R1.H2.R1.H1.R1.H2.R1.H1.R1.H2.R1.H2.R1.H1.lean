import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s26869 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125353386082328) (lf 155653) (lf 155653)) (node (lf 1035927981531652230) (lf 117661166649416) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886822541) (lf 999883787524096026) (lf 130305886822541) (lf 130305886822541)) (lf 129757540335786)) (node (node (lf 81000834017446539126980612) (lf 109960491827272) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 900814490990870572) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 108861046964236) (lf 14698569923) (lf 14698569923)) (lf 16712130775)) (node (node (lf 1237015) (lf 1026930672914726936) (lf 1237015) (lf 1237015)) (node (lf 17248542905) (lf 8265042167208377647162) (lf 17248542905) (lf 17248542905)) (node (lf 1826911) (lf 6272640667264605274138) (lf 1826911) (lf 1826911)) (lf 3522841)) (node (node (lf 4228128799) (lf 7822338307344378200092) (lf 4228128799) (lf 4228128799)) (node (lf 127008023060679) (lf 1026930673720262728) (lf 127008023060679) (lf 127008023060679)) (node (lf 125909316706469) (lf 936859785516154954) (lf 125909316706469) (lf 125909316706469)) (lf 3277151))) (node (node (node (lf 1335443) (lf 12483387450) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 119860995244116) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 96766150443016) (lf 7449862223) (lf 7449862223)) (lf 7584211047)) (node (node (lf 1187975) (lf 10469212184) (lf 1187975) (lf 1187975)) (node (lf 11437260579116744491030) (lf 9150548925446248644652) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232641372183) (lf 10737680404) (lf 52232641372183) (lf 52232641372183)) (lf 892989)) (node (node (lf 18143619768341) (lf 125351842578456) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624713411) (lf 8486457139288823463994) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099727) (lf 12349341728) (lf 122610245099727) (lf 122610245099727)) (lf 3309863)) (node (node (lf 14966841503) (lf 8265105201110486532124) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 8486484170782192386124) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214755541699262988326) (lf 114362363281476) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457383))) (node (node (node (lf 13221798021) (lf 15033171979) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 136354072559706) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192781) (lf 8560226073697495678984) (lf 62128917192781) (lf 62128917192781)) (lf 13577312605488510992464)) (node (node (lf 3288473613) (lf 14227767320) (lf 3288473613) (lf 3288473613)) (node (lf 2039993) (lf 7896107283534492270646) (lf 2039993) (lf 2039993)) (node (lf 12765570287955624935450) (lf 6272586621870053474326) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3195139)) (node (node (lf 120409073885339) (lf 7822194192156302082076) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042021381) (lf 9150611983537613340730) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025113761) (lf 107763280150566) (lf 123710025113761) (lf 123710025113761)) (lf 3359035)) (node (node (lf 1008894837821505680) (lf 112161729380396) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1663051) (lf 981901274516242516) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 127558247841886) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473785))) (node (node (node (lf 900799099506311300) (lf 981879282806915083) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040468655) (lf 8264961094718503436332) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322158224) (lf 84671790792716) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1728691)) (node (node (lf 14027071633) (lf 1116987273641295896) (lf 14027071633) (lf 14027071633)) (node (lf 4094124061) (lf 954863184077553718) (lf 4094124061) (lf 4094124061)) (node (lf 6510321749) (lf 7674737329858134196246) (lf 6510321749) (lf 6510321749)) (lf 3293453)) (node (node (lf 33537319477269) (lf 7822257242551085383708) (lf 33537319477269) (lf 33537319477269)) (node (lf 125908377182341) (lf 9150539933640156676168) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876195) (lf 107763951239216) (lf 1876195) (lf 1876195)) (lf 3490125)) (node (node (lf 1315075282931302404) (lf 125356540198966) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 100344827939109294114947084) (lf 8412724223781565628506) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 128108608659657) (lf 3506559)))) (node (node (node (node (lf 548899) (lf 10470088732) (lf 548899) (lf 548899)) (node (lf 10994466657705893576714) (lf 126457259802696) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898132620) (lf 1044909887320129544) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584194637)) (node (node (lf 112711552868493) (lf 112157702848523) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466515) (lf 8265060173910305767468) (lf 1466515) (lf 1466515)) (node (lf 46734814781461) (lf 130851279847436) (lf 46734814781461) (lf 46734814781461)) (lf 16577650871)) (node (node (lf 47832446984211) (lf 963882476215304216) (lf 47832446984211) (lf 47832446984211)) (node (lf 17248493745) (lf 7822338323837052616762) (lf 17248493745) (lf 17248493745)) (node (lf 6510338127) (lf 891813891624452122) (lf 6510338127) (lf 6510338127)) (lf 3277083)) (node (node (lf 4228112407) (lf 8412634117704157593628) (lf 4228112407) (lf 4228112407)) (node (lf 8486430125394151096454) (lf 1117002666804641864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497435301) (lf 15570763880) (lf 130307497435301) (lf 130307497435301)) (lf 3440993))) (node (node (node (lf 872488965) (lf 13690830859) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 14227996756) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 12349145096) (lf 16040730831) (lf 16040730831)) (lf 7449927727)) (node (node (lf 1302667) (lf 954848888546885656) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503480342) (lf 9150593961442522431532) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122609976631447) (lf 1507348) (lf 122609976631447) (lf 122609976631447)) (lf 2105565)) (node (node (lf 1261025489527685140) (lf 102265050841116) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 14161600707) (lf 8265105217603160948794) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926708973726) (lf 108862389141536) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3260715)) (node (node (lf 53328528777241) (lf 8486484144393913319452) (lf 53328528777241) (lf 53328528777241)) (node (lf 128106595147973) (lf 8486511192379956658252) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805726957799) (lf 111063962566726) (lf 135805726957799) (lf 135805726957799)) (lf 3441009))) (node (node (node (lf 188423) (lf 15301959780) (lf 188423) (lf 188423)) (node (lf 1062946280693858444) (lf 136354475212896) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192721) (lf 765688905285664780) (lf 62128917192721) (lf 62128917192721)) (lf 958547)) (node (node (lf 5435957257) (lf 15301640216) (lf 5435957257) (lf 5435957257)) (node (lf 11584834534455804051498) (lf 900819988549009462) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 121510733373595) (lf 87970996813846) (lf 121510733373595) (lf 121510733373595)) (lf 3449251)) (node (node (lf 120409073868947) (lf 9150359765465805717532) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111747289283) (lf 8043699260418551283784) (lf 117111747289283) (lf 117111747289283)) (node (lf 1013431976714698912) (lf 122056931524646) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3277117)) (node (node (lf 3422871587) (lf 123156845821996) (lf 3422871587) (lf 3422871587)) (node (lf 13758980291) (lf 1008922872280514644) (lf 13758980291) (lf 13758980291)) (lf 1908841) (lf 3219847))) (node (node (node (lf 106507) (lf 900819985864507403) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 7822257251347178405932) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 7305631306099873546252) (lf 6107603027) (lf 6107603027)) (lf 958549)) (node (node (lf 1812111379) (lf 918836583665713176) (lf 1812111379) (lf 1812111379)) (node (lf 4228341815) (lf 9150548930943806783542) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 8191291199919214952470) (lf 6241820701) (lf 6241820701)) (lf 3293455)) (node (node (lf 85837127663781805736280076) (lf 8412553052910864777244) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8412670170696942895236) (lf 963880278936961096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 122057602613296) (lf 15504007363) (lf 15504007363)) (lf 3424597)) (node (node (lf 11611185285) (lf 109963645616186) (lf 11611185285) (lf 11611185285)) (node (lf 121510062301387) (lf 8486529214475047567450) (lf 121510062301387) (lf 121510062301387)) (lf 136355080093924) (lf 123154362793995)))) (node (node (node (node (lf 1204357) (lf 85769423388683) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 117661435084876) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 82472499068936) (lf 5436465227) (lf 5436465227)) (lf 7315497005)) (node (node (lf 112711552966797) (lf 116555749425163) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416606373) (lf 9150503889449974857772) (lf 12416606373) (lf 12416606373)) (node (lf 102762974726246480931749908) (lf 1044917583901540372) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1693419988264583272)) (node (node (lf 84023517546408279848181766) (lf 1117009263874179096) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 140750240546992) (lf 8412634134196832010298) (lf 140750240546992) (lf 140750240546992)) (node (lf 6376054863) (lf 7305793443383040573466) (lf 6376054863) (lf 6376054863)) (lf 3178785)) (node (node (lf 10805829783) (lf 7896161312436369653788) (lf 10805829783) (lf 10805829783)) (node (lf 1646665) (lf 954875278705459276) (lf 1646665) (lf 1646665)) (node (lf 1062975421309026468) (lf 108864402407486) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3195235))) (node (node (node (lf 1409392645) (lf 14362402902) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238057828838834188) (lf 125358687682646) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966972615) (lf 7674728314962298044424) (lf 14966972615) (lf 14966972615)) (lf 62129856946281)) (node (node (lf 1433735) (lf 1026906483658555416) (lf 1433735) (lf 1433735)) (node (lf 7010591510958326464662) (lf 7379535399074901999670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 13153894420) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 210014640652382)) (node (node (lf 50031738724379) (lf 117658213859356) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 8412697184591615311930) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 130852622024736) (lf 1843297) (lf 1843297)) (lf 3506477)) (node (node (lf 10625756950164884652048) (lf 8486511165991677591580) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 128106595131529) (lf 9150611993433217990732) (lf 128106595131529) (lf 128106595131529)) (node (lf 135805324288167) (lf 122059079008326) (lf 135805324288167) (lf 135805324288167)) (lf 3391859))) (node (node (node (lf 1237127) (lf 16643981319) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 15435956326) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573321) (lf 82472767504396) (lf 123709085573321) (lf 123709085573321)) (lf 811091)) (node (node (lf 9731940489) (lf 900814488306286616) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276699) (lf 8265060179407863906358) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867162) (lf 91269531746326) (lf 999920078253867162) (lf 999920078253867162)) (lf 3383707)) (node (node (lf 8043618171440365453450) (lf 8043600157037493141532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907840344261) (lf 918844282663174216) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214430625952) (lf 12349423658) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3350935)) (node (node (lf 12013838499) (lf 136350985551916) (lf 12013838499) (lf 12013838499)) (node (lf 14698504387) (lf 8412697199984778100822) (lf 14698504387) (lf 14698504387)) (lf 66528037642343) (lf 3441021))) (node (node (node (lf 1155211) (lf 100064618741814) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 8412553061706957799468) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 93467883945996) (lf 6107586579) (lf 6107586579)) (lf 8121147479)) (node (node (lf 14161207443) (lf 1008908577555300376) (lf 14161207443) (lf 14161207443)) (node (lf 12819325111) (lf 1008906379606097974) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 6125039693076896153626) (lf 14832853197) (lf 14832853197)) (lf 3227925)) (node (node (lf 121506840682637) (lf 7527172387765978988572) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630151028807) (lf 8486484168583169130568) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 999903583229689918) (lf 1876069) (lf 1876069)) (lf 3359063)) (node (node (lf 1026915284114751620) (lf 119859250413626) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871749) (lf 1026943867859796064) (lf 130305886871749) (lf 130305886871749)) (lf 136355080077512) (lf 196615)))) (node (node (node (node (lf 1597575) (lf 12214919222) (lf 1597575) (lf 1597575)) (node (lf 12550758563) (lf 126457528238156) (lf 12550758563) (lf 12550758563)) (node (lf 5302214727) (lf 87970057289736) (lf 5302214727) (lf 5302214727)) (lf 15906676941)) (node (node (lf 7527046286980976582794) (lf 119854284357643) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1507492) (lf 8043744281021662281772) (lf 1507492) (lf 1507492)) (node (lf 14295908548) (lf 10334978068) (lf 14295908548) (lf 14295908548)) (lf 140754200477880)) (node (node (lf 963857191810515078) (lf 1008926169741606936) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1597507) (lf 7896161328929044070458) (lf 1597507) (lf 1597507)) (node (lf 123710025195727) (lf 108861986488346) (lf 123710025195727) (lf 123710025195727)) (lf 3195173)) (node (node (lf 12819095707) (lf 8486457122796149047324) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874311) (lf 963882477960216652) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808136231) (lf 7674737355146901635140) (lf 61029808136231) (lf 61029808136231)) (lf 3457381))) (node (node (node (lf 11074084997) (lf 14630469643) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 123159932829786) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 108860778528776) (lf 53331750412365) (lf 53331750412365)) (lf 62129856716849)) (node (node (lf 1695919) (lf 12214255640) (lf 1695919) (lf 1695919)) (node (lf 9076653868811560468630) (lf 8412553067204515938358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52233044189211) (lf 1044949469739221012) (lf 52233044189211) (lf 52233044189211)) (lf 17249018081)) (node (node (lf 102815008792731) (lf 126454307012636) (lf 102815008792731) (lf 102815008792731)) (node (lf 55530505183301) (lf 8486511182484352008250) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600452128) (lf 114360215797796) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3359031)) (node (node (lf 15100813471) (lf 9150611967044938924060) (lf 15100813471) (lf 15100813471)) (node (lf 8560226109437932765320) (lf 9150548947436481200212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 135805726941351) (lf 8560289160376162697290) (lf 135805726941351) (lf 135805726941351)) (lf 3375481))) (node (node (node (lf 9740205138888510980100) (lf 819749693805658123) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 7527091331768779194412) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322191048) (lf 6272586616372495335436) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2023635)) (node (node (lf 10805715081) (lf 1008900880973791256) (lf 10805715081) (lf 10805715081)) (node (lf 104466155454618) (lf 9150503894947532996662) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510321755) (lf 999900282413105174) (lf 6510321755) (lf 6510321755)) (lf 3293449)) (node (node (lf 18143888236557) (lf 819740901605031964) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571875973) (lf 8265096218100487585864) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778806307) (lf 127554758180906) (lf 6778806307) (lf 6778806307)) (lf 3293511)) (node (node (lf 15235080355) (lf 116560447045686) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 8486511197877514797142) (lf 44535388921869) (lf 44535388921869)) (lf 62129454227529) (lf 3359103))) (node (node (node (lf 1155085) (lf 1008908577555300363) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 7527172396562072010796) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 936849886958714892) (lf 14295916691) (lf 14295916691)) (lf 974903)) (node (node (lf 46730922074131) (lf 1116994970222805016) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819292319) (lf 7527172404258653405242) (lf 12819292319) (lf 12819292319)) (node (lf 15101304989) (lf 87971265249306) (lf 15101304989) (lf 15101304989)) (lf 3227927)) (node (node (lf 120956816408716) (lf 8412616103305648078876) (lf 120956816408716) (lf 120956816408716)) (node (lf 118210990497987) (lf 8486511190180933402696) (lf 118210990497987) (lf 118210990497987)) (node (lf 107598678058756990325784612) (lf 1044942878038360132) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3391835)) (node (node (lf 10847144907794593103878) (lf 12483166266) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724033677) (lf 1035953266137808996) (lf 114912724033677) (lf 114912724033677)) (lf 16040681643) (lf 112159246352408))))) (node (node (node (node (node (lf 286725) (lf 126452897726488) (lf 286725) (lf 286725)) (node (lf 8486322024707295297670) (lf 119860189937736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898132676) (lf 14899126366) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130857051963562)) (node (node (lf 112709673787525) (lf 981896878281670732) (lf 112709673787525) (lf 112709673787525)) (node (lf 1499315) (lf 9150485875051465343020) (lf 1499315) (lf 1499315)) (node (lf 14698569875) (lf 111060070252556) (lf 14698569875) (lf 14698569875)) (lf 16712130743)) (node (node (lf 30238247673875) (lf 1035937872303685656) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819243169) (lf 8412616119798322495546) (lf 12819243169) (lf 12819243169)) (node (lf 53332690034775) (lf 7305658335394219212826) (lf 53332690034775) (lf 53332690034775)) (lf 3162395)) (node (node (lf 6375612447) (lf 7896125283639350624284) (lf 6375612447) (lf 6375612447)) (node (lf 127008023044291) (lf 9150611991234194735176) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307766132933) (lf 13960151120) (lf 130307766132933) (lf 130307766132933)) (lf 3318163))) (node (node (node (lf 1597587) (lf 13422878792) (lf 1597587) (lf 1597587)) (node (lf 33538124898341) (lf 123159530176596) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448523) (lf 882806691161735176) (lf 14027448523) (lf 14027448523)) (lf 7584211023)) (node (node (lf 1302673) (lf 819740897712504856) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 8265123224305089069100) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12618104422856248672278) (lf 1044923081459761172) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 761917)) (node (node (lf 13745439023113) (lf 1117018059967332376) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161584323) (lf 954865383100809274) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099679) (lf 1044936279357980704) (lf 122610245099679) (lf 122610245099679)) (lf 3162411)) (node (node (lf 8191210140627843104918) (lf 8412679153700431380508) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 981896876469731404) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118569510) (lf 8560226106682844512324) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3285391))) (node (node (node (lf 882795696314450053) (lf 15033524320) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1062946280693907620) (lf 125359358771296) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843418129) (lf 122054918258696) (lf 62127843418129) (lf 62127843418129)) (lf 13577312605488510992432)) (node (node (lf 5435957261) (lf 14362001432) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 8043681236124437119030) (lf 1531963) (lf 1531963)) (node (lf 12765561280206010400794) (lf 7305604289999667413014) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3260675)) (node (node (lf 102815008776339) (lf 8043555121041219354652) (lf 102815008776339) (lf 102815008776339)) (node (lf 112713432342723) (lf 1116994970223247418) (lf 112713432342723) (lf 112713432342723)) (node (lf 123709890896033) (lf 7674737338654227218470) (lf 123709890896033) (lf 123709890896033)) (lf 3391803)) (node (node (lf 2617548835) (lf 116559775957036) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 9150566961834990714964) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076843046387410583718) (lf 130857453863016) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506553))) (node (node (node (lf 109960357789828) (lf 1008900880973791243) (lf 109960357789828) (lf 109960357789828)) (node (lf 11745452199) (lf 819749697698054188) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229187940496) (lf 8191048000041778364428) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 135255098540210)) (node (node (lf 14027202705) (lf 100063074762776) (lf 14027202705) (lf 14027202705)) (node (lf 4094009373) (lf 9150539923744552026166) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 108861718052886) (lf 6510321741) (lf 6510321741)) (lf 3162383)) (node (node (lf 51129505521685) (lf 7896044218846057807900) (lf 51129505521685) (lf 51129505521685)) (node (lf 8412670172896167502018) (lf 8043744296414825070664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789635) (lf 7674737344151785357360) (lf 15369789635) (lf 15369789635)) (lf 3178833)) (node (node (lf 1315106069256880132) (lf 126456051843126) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100344827939107644646129676) (lf 8486511200076538052698) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 136904835915977) (lf 3539327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469212171) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994520702000933650442) (lf 13422690376) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8707854107422429315212) (lf 5682272789415183171592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584194605)) (node (node (lf 95118293049477) (lf 981901276328181844) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550856883) (lf 8412634126500250615852) (lf 12550856883) (lf 12550856883)) (node (lf 12544308438262509879364) (lf 8560289126291302236172) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1117028512710705334)) (node (node (lf 47832447049751) (lf 1008918473160097816) (lf 47832447049751) (lf 47832447049751)) (node (lf 17248493729) (lf 7896125300132025040954) (lf 17248493729) (lf 17248493729)) (node (lf 6510338079) (lf 12349292570) (lf 6510338079) (lf 6510338079)) (lf 3293467)) (node (node (lf 6375596055) (lf 8486421093999130017820) (lf 6375596055) (lf 6375596055)) (node (lf 8486466154191170060422) (lf 8043735291414593568844) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1062977070778040516) (lf 107764890763326) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3490145))) (node (node (node (lf 1409359877) (lf 14227767303) (lf 1409359877) (lf 1409359877)) (node (lf 33538393350157) (lf 136353669906516) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893198023) (lf 1044936277747367944) (lf 13893198023) (lf 13893198023)) (lf 16040911055)) (node (node (lf 1433739) (lf 963856087935844376) (lf 1433739) (lf 1433739)) (node (lf 101717107957927) (lf 1026915280557473836) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951430) (lf 936853181466918932) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1941725)) (node (node (lf 1261021641035644936) (lf 109961632350236) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 15235342531) (lf 963872582355566650) (lf 15235342531) (lf 15235342531)) (node (lf 1008928926708908190) (lf 114359947362336) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309867)) (node (node (lf 53328528744465) (lf 981870488190664732) (lf 53328528744465) (lf 53328528744465)) (node (lf 128107132035271) (lf 1008918474234003532) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777095) (lf 8191264204709729747014) (lf 131407277777095) (lf 131407277777095)) (lf 3457393))) (node (node (node (lf 319495) (lf 15436144742) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 126459138850916) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 855760899175251980) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 974947)) (node (node (lf 3288604689) (lf 15435874328) (lf 3288604689) (lf 3288604689)) (node (lf 11584834534455804051482) (lf 9150485880549023481910) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122610245066907) (lf 8191075027137100775446) (lf 122610245066907) (lf 122610245066907)) (lf 3482023)) (node (node (lf 6862900449933387776138) (lf 7379517370382741323804) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907840311491) (lf 8265060189303468556360) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214564941984) (lf 127554489745446) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3309885)) (node (node (lf 6644097059) (lf 125355869110316) (lf 6644097059) (lf 6644097059)) (node (lf 14698520779) (lf 9150593983432754987092) (lf 14698520779) (lf 14698520779)) (lf 62129454243941) (lf 3375485))) (node (node (node (lf 221195) (lf 900819990360948790) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 7896044227642150830124) (lf 16040452263) (lf 16040452263)) (node (lf 5704933443) (lf 87970325725196) (lf 5704933443) (lf 5704933443)) (lf 2023543)) (node (node (lf 1812127763) (lf 954865381221548056) (lf 1812127763) (lf 1812127763)) (node (lf 4228309039) (lf 981884781841825846) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 122055857782806) (lf 6241755165) (lf 6241755165)) (lf 3326223)) (node (node (lf 85837127663780156267462668) (lf 8486340029205837201436) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412670172895966150788) (lf 9150548940839411433544) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 127555160834096) (lf 15504007331) (lf 15504007331)) (lf 3473749)) (node (node (lf 15369347237) (lf 112162668904506) (lf 15369347237) (lf 15369347237)) (node (lf 130306155323595) (lf 1026940569324912730) (lf 130306155323595) (lf 130306155323595)) (lf 128108541542600) (lf 9060614155)))) (node (node (node (node (lf 1335429) (lf 11543085063) (lf 1335429) (lf 1335429)) (node (lf 12550774955) (lf 119860458373196) (lf 12550774955) (lf 12550774955)) (node (lf 5436465223) (lf 8559964864919107715080) (lf 5436465223) (lf 5436465223)) (lf 1941733)) (node (node (lf 6346382602072256233604) (lf 981902375571374166) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12349489316) (lf 8043735273822407524396) (lf 12349489316) (lf 12349489316)) (node (lf 12544308438262509764628) (lf 747682203089190932) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 206716307161204)) (node (node (lf 84023517546408279781031942) (lf 981902372551442456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140750240546976) (lf 8486421110491804434490) (lf 140750240546976) (lf 140750240546976)) (node (lf 6376054815) (lf 107762474844186) (lf 6376054815) (lf 6376054815)) (lf 3211553)) (node (node (lf 12819112095) (lf 8043735265026314502172) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453701) (lf 9150539935839179931724) (lf 44535120453701) (lf 44535120453701)) (node (lf 1062977070777794724) (lf 114361960628286) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3375461))) (node (node (node (lf 2483134469) (lf 14362435670) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307602444) (lf 126458199326806) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040714439) (lf 107761266884616) (lf 16040714439) (lf 16040714439)) (lf 62129856946257)) (node (node (lf 1695879) (lf 85769423388696) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925142) (lf 7527109351664846848054) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 936857579513495572) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 210014640652350)) (node (node (lf 85231410240267290920763402) (lf 119857237147676) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412128323) (lf 8486484160886587736122) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332689952801) (lf 93469494558756) (lf 53332689952801) (lf 53332689952801)) (lf 3178801)) (node (node (lf 10625756950164884619280) (lf 1008892085954936860) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 128107132035209) (lf 1117004865827897420) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407143526599) (lf 127556637229126) (lf 131407143526599) (lf 131407143526599)) (lf 3424627))) (node (node (node (lf 1368199) (lf 16644104312) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 136354877866086) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556937) (lf 8191029985643268849676) (lf 123709085556937) (lf 123709085556937)) (lf 679987)) (node (node (lf 10805715085) (lf 918828887084204056) (lf 10805715085) (lf 10805715085)) (node (lf 105015911211163) (lf 8412634131997808754742) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253801626) (lf 8560036930209727168534) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178761)) (node (node (lf 8043618172539877081226) (lf 8264961085922410414108) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 112713432342661) (lf 9150503904843137646664) (lf 112713432342661) (lf 112713432342661)) (node (lf 1859683) (lf 7453376411968333201450) (lf 1859683) (lf 1859683)) (lf 3547567)) (node (node (lf 15235063971) (lf 102266795671606) (lf 15235063971) (lf 15235063971)) (node (lf 8043708269824413548682) (lf 8486484176279750525014) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129454243913) (lf 3473789))) (node (node (node (lf 1269899) (lf 100063074762763) (lf 1269899) (lf 1269899)) (node (lf 62125695672337) (lf 8486340038001930223660) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430150867) (lf 96766418878476) (lf 14430150867) (lf 14430150867)) (lf 8121147447)) (node (node (lf 12013756563) (lf 1026922976333217816) (lf 12013756563) (lf 12013756563)) (node (lf 12819325103) (lf 9150593966940080570422) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 6272613645666841002010) (lf 14832853149) (lf 14832853149)) (lf 3277077)) (node (node (lf 87971467575436) (lf 7822320292945868685340) (lf 87971467575436) (lf 87971467575436)) (node (lf 98530627489893313900199942) (lf 981894677446475848) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930162520133) (lf 909834889216999492) (lf 59930162520133) (lf 59930162520133)) (lf 3424599)) (node (node (lf 1368103) (lf 123157785346106) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 9150612004428334268512) (lf 112713566560397) (lf 112713566560397)) (lf 16040960227) (lf 1105944)))) (node (node (node (node (lf 1204363) (lf 12214951990) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 13691125836) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 8560009900915381501960) (lf 6375989323) (lf 6375989323)) (lf 15906676909)) (node (node (lf 7527046286980775231620) (lf 123152819290123) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499191) (lf 8265105209906579554348) (lf 1499191) (lf 1499191)) (node (lf 120960574963908) (lf 765699900402040852) (lf 120960574963908) (lf 120960574963908)) (lf 136905708339384)) (node (node (lf 963870385950048390) (lf 1117012562409111576) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4765294659) (lf 8043735281518988918842) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195679) (lf 114359544709146) (lf 123710025195679) (lf 123710025195679)) (lf 3162407)) (node (node (lf 14966579355) (lf 954848890426392604) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 9150548943038434689100) (lf 44535120453641) (lf 44535120453641)) (node (lf 65427854647335) (lf 108864805060676) (lf 65427854647335) (lf 65427854647335)) (lf 3506533))) (node (node (node (lf 13221568645) (lf 14630871130) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 125358956118106) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412361) (lf 8560181037701221892104) (lf 53331750412361) (lf 53331750412361)) (lf 62129722695761)) (node (node (lf 7600842271574581133446) (lf 12482723864) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1515703) (lf 9150422830154240180278) (lf 1515703) (lf 1515703)) (node (lf 52232909905947) (lf 14898937876) (lf 52232909905947) (lf 52232909905947)) (lf 2105593)) (node (node (lf 120407194837147) (lf 10469900316) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042054213) (lf 1008908578629353530) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401323032608) (lf 122056797306916) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3408183)) (node (node (lf 10805813393) (lf 100067101294636) (lf 10805813393) (lf 10805813393)) (node (lf 1044945627757707400) (lf 8265123246295321624660) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 135805189808295) (lf 122059750096976) (lf 135805189808295) (lf 135805189808295)) (lf 3408249))) (node (node (node (lf 110510650499205) (lf 918828887084204039) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879702699) (lf 7822239236948668891180) (lf 11879702699) (lf 11879702699)) (node (lf 8265082710607389065360) (lf 6493947545257412608012) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2023603)) (node (node (lf 11879456905) (lf 1026915279751708696) (lf 11879456905) (lf 11879456905)) (node (lf 104466155389082) (lf 8043735279319965663286) (lf 104466155389082) (lf 104466155389082)) (node (lf 6241869909) (lf 7674701301061115166742) (lf 6241869909) (lf 6241869909)) (lf 3178765)) (node (node (lf 33537319477275) (lf 9150404801462079504412) (lf 33537319477275) (lf 33537319477275)) (node (lf 125908377247941) (lf 8412670170690432434248) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024067) (lf 12349472816) (lf 6913024067) (lf 6913024067)) (lf 3342663)) (node (node (lf 12013887651) (lf 117659958689846) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 9150593984532266614870) (lf 42336231399437) (lf 42336231399437)) (lf 66527500738633) (lf 3383707))) (node (node (node (lf 42334217805837) (lf 102262098051083) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686289) (lf 7822320301741961707564) (lf 11879686289) (lf 11879686289)) (node (lf 14698602707) (lf 12349177868) (lf 14698602707) (lf 14698602707)) (lf 7986798679)) (node (node (lf 46731190542357) (lf 954873077803057176) (lf 46731190542357) (lf 46731190542357)) (node (lf 860289795624386718) (lf 7822320309438543102010) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832804045) (lf 8191075029336124031002) (lf 14832804045) (lf 14832804045)) (lf 3277079)) (node (node (lf 120957017759884) (lf 8486403079600620503068) (lf 120957017759884) (lf 120957017759884)) (node (lf 127007083520195) (lf 1008916275210747976) (lf 127007083520195) (lf 127007083520195)) (node (lf 107598678076771388835266596) (lf 936857586492899398) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440987)) (node (node (lf 819750800901554310) (lf 136351925076026) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510062301325) (lf 9150621013826612281444) (lf 121510062301325) (lf 121510062301325)) (lf 130857723248842) (lf 116557292929048))))) (node (node (node (node (node (lf 548869) (lf 9060614168) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 123158724870216) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 76974940848136) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1941613)) (node (node (lf 95118293082253) (lf 1008918476045942860) (lf 95118293082253) (lf 95118293082253)) (node (lf 1532083) (lf 7822338316140471222316) (lf 1532083) (lf 1532083)) (node (lf 8043744303020015894674) (lf 122055186694156) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577781975)) (node (node (lf 30238650343447) (lf 109958679560216) (lf 30238650343447) (lf 30238650343447)) (node (lf 17248542881) (lf 900822187572265018) (lf 17248542881) (lf 17248542881)) (node (lf 6510338139) (lf 7010528444612839030810) (lf 6510338139) (lf 6510338139)) (lf 3195163)) (node (node (lf 2080595991) (lf 8043699236229295472668) (lf 2080595991) (lf 2080595991)) (node (lf 127008023109831) (lf 1035937872975020104) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132901) (lf 1044949475108126800) (lf 130307766132901) (lf 130307766132901)) (lf 3375457))) (node (node (node (lf 1597603) (lf 13690830855) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 125358553464916) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 891813890416492552) (lf 14027448519) (lf 14027448519)) (lf 7584210991)) (node (node (lf 1433745) (lf 900805692213133336) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578646) (lf 8486484153190006341676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12618104419007622332438) (lf 11140382740) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1711431637323710524)) (node (node (lf 18143619768329) (lf 94568469331996) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235326147) (lf 9150539925943575281722) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708973774) (lf 104464342564896) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3195179)) (node (node (lf 1318945) (lf 9150548916650155622428) (lf 1318945) (lf 1318945)) (node (lf 57729796874249) (lf 9150566957436944203852) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407277777123) (lf 127556503011396) (lf 131407277777123) (lf 131407277777123)) (lf 3375473))) (node (node (node (lf 1105927) (lf 15301927012) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907596) (lf 126458870415456) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192777) (lf 127552476479496) (lf 62128917192777) (lf 62128917192777)) (lf 13577312604388730732592)) (node (node (lf 2214731785) (lf 14630469656) (lf 2214731785) (lf 2214731785)) (node (lf 34638710399003) (lf 8265042165009354391606) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610379350219) (lf 7305631311597431685142) (lf 122610379350219) (lf 122610379350219)) (lf 3318163)) (node (node (lf 120407194820755) (lf 8486276978811053899804) (lf 120407194820755) (lf 120407194820755)) (node (lf 117111478853827) (lf 7822338331533634011208) (lf 117111478853827) (lf 117111478853827)) (node (lf 141302345375905) (lf 108862791794726) (lf 141302345375905) (lf 141302345375905)) (lf 3506491)) (node (node (lf 2885984291) (lf 117659287601196) (lf 2885984291) (lf 2885984291)) (node (lf 13893214411) (lf 8412724220483030745172) (lf 13893214411) (lf 13893214411)) (lf 9076870068535266164902) (lf 3539321))) (node (node (node (lf 109960827576454) (lf 1026915279751708683) (lf 109960827576454) (lf 109960827576454)) (node (lf 12819226795) (lf 9150404810258172526636) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 6272613637970259607564) (lf 1728595) (lf 1728595)) (lf 991349)) (node (node (lf 7674638256168252833928) (lf 1116992771199516696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1423171021246398492) (lf 8265105215404137693238) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 6510321693) (lf 8191246163922941165590) (lf 6510321693) (lf 6510321693)) (lf 3244303)) (node (node (lf 33537050976269) (lf 8043618171436002656284) (lf 33537050976269) (lf 33537050976269)) (node (lf 7822338331541218279556) (lf 8265105225299742343240) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789603) (lf 108863462883376) (lf 15369789603) (lf 15369789603)) (lf 3375445)) (node (node (lf 11611185315) (lf 12214730806) (lf 11611185315) (lf 11611185315)) (node (lf 100344827939109294114897932) (lf 1008926170815397978) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 136904835899593) (lf 9059893259)))) (node (node (node (node (lf 1106053) (lf 10470121500) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 136352864600136) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898083468) (lf 5903633718300100444168) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7315693645)) (node (node (lf 112710479093893) (lf 1008922874092453972) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550824099) (lf 8486421102795223040044) (lf 12550824099) (lf 12550824099)) (node (lf 12544308438262509879316) (lf 693636807732150292) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2039929)) (node (node (lf 84022336846697872777953286) (lf 112157702848536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 17248428193) (lf 8043699252721969889338) (lf 17248428193) (lf 17248428193)) (node (lf 6376087639) (lf 999900282681540634) (lf 6376087639) (lf 6376087639)) (lf 3391773)) (node (node (lf 6375858207) (lf 918820093407363100) (lf 6375858207) (lf 6375858207)) (node (lf 8486466157489772093574) (lf 8265096220299510841420) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1062977070778040484) (lf 7453376422963449479230) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 14228185172) (lf 2483101701) (lf 2483101701)) (node (lf 33538124849165) (lf 119861129461846) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966972619) (lf 104462731952136) (lf 14966972619) (lf 14966972619)) (lf 16040911023)) (node (node (lf 1695883) (lf 981870486713761816) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 9150611975841031946284) (lf 105015777091735) (lf 105015777091735)) (node (lf 999917328870719638) (lf 12751192084) (lf 999917328870719638) (lf 999917328870719638)) (lf 17181802716)) (node (node (lf 1261025489527668744) (lf 112160655638556) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 14161633475) (lf 9150548933142830039098) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926440472734) (lf 122056528871456) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391789)) (node (node (lf 10625473221738958618640) (lf 9150566931048665137180) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 128107132035269) (lf 9150593979034708475980) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407277777063) (lf 114362497499206) (lf 131407277777063) (lf 131407277777063)) (lf 3482023))) (node (node (node (lf 581639) (lf 1106032) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 15301738596) (lf 3288719399) (lf 3288719399)) (node (lf 101553901283135817486237712) (lf 9395404812) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 974931)) (node (node (lf 5436088337) (lf 917528) (lf 5436088337) (lf 5436088337)) (node (lf 11584825526706189451290) (lf 7822338321638029361206) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122610245001371) (lf 8560009908611962896406) (lf 122610245001371) (lf 122610245001371)) (lf 3514795)) (node (node (lf 8043492070650799079562) (lf 7527091322972686172188) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182403) (lf 8412634141893413404744) (lf 125908377182403) (lf 125908377182403)) (node (lf 9445746397716005126304) (lf 7305703380186586021930) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211583)) (node (node (lf 11208532131) (lf 126455380754476) (lf 11208532131) (lf 11208532131)) (node (lf 13893198019) (lf 9150611997831264501844) (lf 13893198019) (lf 13893198019)) (lf 66527500755045) (lf 3391869))) (node (node (node (lf 352267) (lf 918834388870463542) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 8043618180232095678508) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 8191075021639542636556) (lf 6107619411) (lf 6107619411)) (lf 991351)) (node (node (lf 10403111059) (lf 963872580610506776) (lf 10403111059) (lf 10403111059)) (node (lf 4228309023) (lf 9150566945342316298294) (lf 4228309023) (lf 4228309023)) (node (lf 15101305051) (lf 127553416003606) (lf 15101305051) (lf 15101305051)) (lf 3178773)) (node (node (lf 85837127663781805736230924) (lf 837755300114546716) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8412670172896167501956) (lf 8265123239698251857992) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859779) (lf 130853695766576) (lf 1859779) (lf 1859779)) (lf 3490133)) (node (node (lf 125905692565637) (lf 116560715481146) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082829) (lf 9150612001129799385178) (lf 114912724082829) (lf 114912724082829)) (lf 1117020816129425608) (lf 85770966892568)))) (node (node (node (node (lf 1597573) (lf 11543830572) (lf 1597573) (lf 1597573)) (node (lf 11745452195) (lf 123158993305676) (lf 11745452195) (lf 11745452195)) (node (lf 6376005711) (lf 5903651732698609958920) (lf 6376005711) (lf 6376005711)) (lf 1941709)) (node (node (lf 7526974222789667537028) (lf 1008923973335646294) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1507506) (lf 8265096202707324796972) (lf 1507506) (lf 1507506)) (node (lf 120960574963908) (lf 765696601867108372) (lf 120960574963908) (lf 120960574963908)) (lf 140754200477928)) (node (node (lf 118208171532435) (lf 1008923970718318616) (lf 118208171532435) (lf 118208171532435)) (node (lf 140750240481440) (lf 918836586081779770) (lf 140750240481440) (lf 140750240481440)) (node (lf 105784551419033653416149022) (lf 7453376403172240179226) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244321)) (node (node (lf 14966595743) (lf 8265096193911231774748) (lf 14966595743) (lf 14966595743)) (node (lf 57729259987013) (lf 8043744298613848326220) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 122058542137406) (lf 1892455) (lf 1892455)) (lf 3391845))) (node (node (node (lf 4630683653) (lf 14630469639) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 14362214486) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 8560172030501967134728) (lf 16040845519) (lf 16040845519)) (lf 62129856913489)) (node (node (lf 1433759) (lf 1116978477548142616) (lf 1433759) (lf 1433759)) (node (lf 9076626847213796245654) (lf 7822257256844736544822) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 13288128532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 210014640521278)) (node (node (lf 85232590831888008332066826) (lf 123155772080156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042021443) (lf 981886980865081402) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401457348688) (lf 96768029491236) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3211569)) (node (node (lf 10625756950164750401552) (lf 9150593952646429409308) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1044949476249747652) (lf 8043744303011894837332) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 127008828350631) (lf 8191291228506517274698) (lf 127008828350631) (lf 127008828350631)) (lf 3506547))) (node (node (node (lf 1630343) (lf 16643981323) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 16643981424) (lf 4228243495) (lf 4228243495)) (node (lf 114912724066449) (lf 6051225687487578062860) (lf 114912724066449) (lf 114912724066449)) (lf 13651122103079349665842)) (node (node (lf 11879456909) (lf 963864884028997656) (lf 11879456909) (lf 11879456909)) (node (lf 102816351084699) (lf 8486421108292781178934) (lf 102816351084699) (lf 102816351084699)) (node (lf 990912328639266970) (lf 96767089967126) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227913)) (node (node (lf 1286173) (lf 8412535038512355262492) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 7896161336625625464904) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913040483) (lf 7674737340853250474026) (lf 6913040483) (lf 6913040483)) (lf 3162439)) (node (node (lf 11476983971) (lf 109963377180726) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 9150566962934502342742) (lf 1679437) (lf 1679437)) (lf 66527500755017) (lf 3506557))) (node (node (node (lf 1400971) (lf 918836587893719098) (lf 1400971) (lf 1400971)) (node (lf 1369121227842879504) (lf 837764096207568940) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698586323) (lf 882806691430170636) (lf 14698586323) (lf 14698586323)) (lf 974951)) (node (node (lf 14161240211) (lf 1035930175722176536) (lf 14161240211) (lf 14161240211)) (node (lf 12819325087) (lf 1026920778115612726) (lf 12819325087) (lf 12819325087)) (node (lf 15101305045) (lf 7010483408616565243930) (lf 15101305045) (lf 15101305045)) (lf 3162391)) (node (node (lf 120957017759898) (lf 8043681221830785957916) (lf 120957017759898) (lf 120957017759898)) (node (lf 98531217785703672605851654) (lf 9150566955237920948296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280644) (lf 936856486981271620) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490135)) (node (node (lf 56628540203047) (lf 125356808634426) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301381) (lf 9150621011627589025888) (lf 121510062301381) (lf 121510062301381)) (lf 16040878283) (lf 196619)))) (node (node (node (node (lf 1335435) (lf 12483354682) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 136353133035596) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 91268592222216) (lf 7449731147) (lf 7449731147)) (lf 15906480301)) (node (node (lf 81605370723245044590002182) (lf 125351842578443) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307680295) (lf 8412679162496524402732) (lf 34638307680295) (lf 34638307680295)) (node (lf 14765695172) (lf 855771894291628052) (lf 14765695172) (lf 14765695172)) (lf 140754200363192)) (node (node (lf 963870386419851398) (lf 1026943867054456856) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 6644359235) (lf 8265096210403906191418) (lf 6644359235) (lf 6644359235)) (node (lf 123710025162959) (lf 122056126218266) (lf 123710025162959) (lf 123710025162959)) (lf 3211559)) (node (node (lf 12819095703) (lf 9150539909450900865052) (lf 12819095703) (lf 12819095703)) (node (lf 57729259986953) (lf 8265123241897275113548) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118798918) (lf 8191246189211708604484) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408231))) (node (node (node (lf 11074117765) (lf 15033171975) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 126458467762266) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 111059801817096) (lf 53331750395977) (lf 53331750395977)) (lf 62129722695729)) (node (node (lf 1140957193) (lf 13422362648) (lf 1140957193) (lf 1140957193)) (node (lf 16711622839) (lf 7527172402059630149686) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287955625001034) (lf 15570108436) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 2105569)) (node (node (lf 102814874558611) (lf 136349911810076) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042086981) (lf 9150593969139103825978) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212113) (lf 127554355527716) (lf 123710025212113) (lf 123710025212113)) (lf 3424567)) (node (node (lf 15100813469) (lf 102266124582956) (lf 15100813469) (lf 15100813469)) (node (lf 1044949476249747592) (lf 8412697198885266473044) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9076870068535266394310) (lf 127557308317776) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424633))) (node (node (node (lf 79174032212100) (lf 918828887084204043) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879702695) (lf 7896026213243641315372) (lf 11879702695) (lf 11879702695)) (node (lf 941365585509941392) (lf 7010456379322219577356) (lf 941365585509941392) (lf 941365585509941392)) (lf 1859795)) (node (node (lf 14026940553) (lf 1035922479140667416) (lf 14026940553) (lf 14026940553)) (node (lf 102816283967642) (lf 8265096208204882935862) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241869901) (lf 104463671476246) (lf 6241869901) (lf 6241869901)) (lf 3195149)) (node (node (lf 15944730714125) (lf 7379535384781250838556) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 8486457146985404858440) (lf 117111747289221) (lf 117111747289221)) (node (lf 13060754226330580041762) (lf 999900284157935664) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3391821)) (node (node (lf 15235113123) (lf 119858981978166) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 1026938370301657174) (lf 44535388872717) (lf 44535388872717)) (lf 66528037642313) (lf 3408255))) (node (node (node (lf 80999653353768227677749252) (lf 954873081494143048) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318457409680) (lf 8265042159511796252716) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430134467) (lf 999900281742016524) (lf 14430134467) (lf 14430134467)) (lf 7986667575)) (node (node (lf 10182728842672787832836) (lf 963880277192015896) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819308721) (lf 7896107285733515526202) (lf 12819308721) (lf 12819308721)) (node (lf 14832803997) (lf 6272631660065350516762) (lf 14832803997) (lf 14832803997)) (lf 3293463)) (node (node (lf 2214846491) (lf 900805694897848348) (lf 2214846491) (lf 2214846491)) (node (lf 118211393167559) (lf 9150593976835685220424) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678076773038304034852) (lf 13289062470) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3490139)) (node (node (lf 1035923583015338118) (lf 112163608428616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 1117018059967430756) (lf 130306155323533) (lf 130306155323533)) (lf 130857723248810) (lf 117656804573208))))) (node (node (node (node (node (lf 286739) (lf 10469212167) (lf 286739) (lf 286739)) (node (lf 90067113590792198824411146) (lf 125357748158536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707800064226900869260) (lf 9126969352) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584194661)) (node (node (lf 112710479126669) (lf 112159246647372) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466531) (lf 8043699245025388494892) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 127552744914956) (lf 1744981) (lf 1744981)) (lf 16577781943)) (node (node (lf 47832447000599) (lf 1117002666804314136) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416589985) (lf 9150485882748046737466) (lf 12416589985) (lf 12416589985)) (node (lf 6510338135) (lf 7305703371390492999706) (lf 6510338135) (lf 6510338135)) (lf 3244315)) (node (node (lf 4228112411) (lf 8265060165114212745244) (lf 4228112411) (lf 4228112411)) (node (lf 7896134315035445444742) (lf 9150620998433449492552) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108474179749) (lf 14899675230) (lf 128108474179749) (lf 128108474179749)) (lf 3408225))) (node (node (node (lf 7158066364012550996100) (lf 13691314252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 126458065109076) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966989007) (lf 936849886690279432) (lf 14966989007) (lf 14966989007)) (lf 7449927759)) (node (node (lf 1695889) (lf 918820090991050776) (lf 1695889) (lf 1695889)) (node (lf 11437512780695877238806) (lf 981879284283686956) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631495) (lf 11811553300) (lf 122609976631495) (lf 122609976631495)) (lf 2105581)) (node (node (lf 18143619751945) (lf 100066027552796) (lf 18143619751945) (lf 18143619751945)) (node (lf 13624729795) (lf 8043744288718243676218) (lf 13624729795) (lf 13624729795)) (node (lf 8265145767599913156766) (lf 107762877497376) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3244331)) (node (node (lf 53328528793629) (lf 8265123215508996046876) (lf 53328528793629) (lf 53328528793629)) (node (lf 114912455614661) (lf 8412724216084984234060) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608643271) (lf 7674755370644922777670) (lf 128108608643271) (lf 128108608643271)) (lf 3408241))) (node (node (node (lf 73735) (lf 15301640203) (lf 73735) (lf 73735)) (node (lf 1062944631225090188) (lf 15033303136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750363153) (lf 130851011411976) (lf 53331750363153) (lf 53331750363153)) (lf 974965)) (node (node (lf 3288473609) (lf 15033171992) (lf 3288473609) (lf 3288473609)) (node (lf 34638576050203) (lf 8412616117599299239990) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350171) (lf 7674566193072293806102) (lf 122610379350171) (lf 122610379350171)) (lf 3350935)) (node (node (lf 120409073901723) (lf 774704905331245084) (lf 120409073901723) (lf 120409073901723)) (node (lf 125907571876035) (lf 7896125307828606435400) (lf 125907571876035) (lf 125907571876035)) (node (lf 1153045214564942032) (lf 114360350015526) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522875)) (node (node (lf 2886000675) (lf 119858310889516) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 8486511196778003169364) (lf 120410282221763) (lf 120410282221763)) (lf 9076870067985174806694) (lf 3187075))) (node (node (node (lf 1138699) (lf 94565516541963) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 7379535393577343860780) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 7010483400919983849484) (lf 5839167571) (lf 5839167571)) (lf 958565)) (node (node (lf 1543675923) (lf 900822184887795736) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 963870383332311094) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 114359276273686) (lf 6241820749) (lf 6241820749)) (lf 3260687)) (node (node (lf 85837127663781805736280084) (lf 8264979100320919928860) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412634141899923931268) (lf 8412679177889687191624) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892579) (lf 114361021104176) (lf 1892579) (lf 1892579)) (lf 3391829)) (node (node (lf 15369281699) (lf 136351656640566) (lf 15369281699) (lf 15369281699)) (node (lf 114912724082885) (lf 9150593986731289870426) (lf 114912724082885) (lf 114912724082885)) (lf 1117020816129425608) (lf 117656804573195)))) (node (node (node (node (lf 1138821) (lf 918820095219302428) (lf 1138821) (lf 1138821)) (node (lf 102815948431523) (lf 116561923440716) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 6124994647185017716744) (lf 1695823) (lf 1695823)) (lf 7315693613)) (node (node (lf 112711552835717) (lf 116557293158484) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824083) (lf 918828889500385324) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 10066509844) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1693419988264583272)) (node (node (lf 84023517438318590189256710) (lf 1008922871206674456) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104465954111648) (lf 8265060181606887161914) (lf 104465954111648) (lf 104465954111648)) (node (lf 6376087631) (lf 8191210137324945391642) (lf 6376087631) (lf 6376087631)) (lf 3490077)) (node (node (lf 10805829787) (lf 9150503880653881835548) (lf 10805829787) (lf 10805829787)) (node (lf 8486466157489704943750) (lf 8412670172889455689804) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1044961022799544484) (lf 7674737351848366751806) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3539297))) (node (node (node (lf 4630585349) (lf 14228217940) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651620) (lf 123159664394326) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040714443) (lf 7305793433487435923464) (lf 16040714443) (lf 16040714443)) (lf 131407076245678)) (node (node (lf 1302663) (lf 1008892084880637976) (lf 1302663) (lf 1302663)) (node (lf 135802505339063) (lf 1116987273641852972) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553951382) (lf 936856480001851412) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 7449862207)) (node (node (lf 1269787) (lf 116558702215196) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 8265123232001670463546) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1004422578034032798) (lf 127554087092256) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3457325)) (node (node (lf 87046200935750735069642768) (lf 8412724189696705167388) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 114912455598217) (lf 1026932872743518284) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805324288199) (lf 8560226107782356140102) (lf 135805324288199) (lf 135805324288199)) (lf 3359091))) (node (node (node (lf 1122439) (lf 1138800) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 136354743648356) (lf 4228259887) (lf 4228259887)) (node (lf 114912858317001) (lf 5682272791614206427148) (lf 114912858317001) (lf 114912858317001)) (lf 974899)) (node (node (lf 5436219409) (lf 16643981336) (lf 5436219409) (lf 5436219409)) (node (lf 11584834533905444192282) (lf 8043699250522946633782) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 999920078253867210) (lf 90170020102166) (lf 999920078253867210) (lf 999920078253867210)) (lf 3547567)) (node (node (lf 8043618172539944263818) (lf 7822239228152575868956) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111747322053) (lf 8486421118188385828936) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564843680) (lf 96768432144426) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3309887)) (node (node (lf 11476967587) (lf 11543642156) (lf 11476967587) (lf 11476967587)) (node (lf 14698537163) (lf 1117009263874408532) (lf 14698537163) (lf 14698537163)) (lf 57731273498697) (lf 3416479))) (node (node (node (lf 614411) (lf 1008906381149601846) (lf 614411) (lf 614411)) (node (lf 8781505959783715651750) (lf 8264979109117012951084) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151123) (lf 90169349013516) (lf 5839151123) (lf 5839151123)) (lf 8121147495)) (node (node (lf 12013723795) (lf 981886979388424216) (lf 12013723795) (lf 12013723795)) (node (lf 11732412989545260630046) (lf 8412724203990356328502) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832853205) (lf 130851950936086) (lf 14832853205) (lf 14832853205)) (lf 3195157)) (node (node (lf 88521223397517) (lf 9150422815860589019164) (lf 88521223397517) (lf 88521223397517)) (node (lf 47834058006599) (lf 8412697192288196706376) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859747) (lf 12752191550) (lf 1859747) (lf 1859747)) (lf 3539285)) (node (node (lf 15369281669) (lf 117660227125306) (lf 15369281669) (lf 15369281669)) (node (lf 121509793849541) (lf 9150621008329054142554) (lf 121509793849541) (lf 121509793849541)) (lf 136355080093896) (lf 85771235328024)))) (node (node (node (node (lf 1204359) (lf 11543863340) (lf 1204359) (lf 1204359)) (node (lf 12550791339) (lf 125358016593996) (lf 12550791339) (lf 12550791339)) (node (lf 7449747535) (lf 84671522357256) (lf 7449747535) (lf 7449747535)) (lf 1941677)) (node (node (lf 7527046280383705464964) (lf 1008926172627337306) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1458340) (lf 9150539918246993887276) (lf 1458340) (lf 1458340)) (node (lf 14765695186) (lf 855768595756695572) (lf 14765695186) (lf 14765695186)) (lf 1153058410315186360)) (node (node (lf 819742003734659206) (lf 1117010363385823256) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140749837828256) (lf 9150503897146556252218) (lf 140749837828256) (lf 140749837828256)) (node (lf 123710025195735) (lf 7674737332057157451802) (lf 123710025195735) (lf 123710025195735)) (lf 3277089)) (node (node (lf 10671579287) (lf 8412670146501176623132) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 8265105227498765598796) (lf 40136939708425) (lf 40136939708425)) (node (lf 56631493189671) (lf 127556100358206) (lf 56631493189671) (lf 56631493189671)) (lf 3424613))) (node (node (node (lf 9463472261) (lf 14630838362) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 136353804124246) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 7674737322161552801800) (lf 1712209) (lf 1712209)) (lf 62129856913457)) (node (node (lf 1695903) (lf 11543085080) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651826838) (lf 8264979114614571089974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 13959299092) (lf 1794139) (lf 1794139)) (lf 210014103650366)) (node (node (lf 87421711769747) (lf 125354795368476) (lf 87421711769747) (lf 87421711769747)) (node (lf 46734412161093) (lf 8412724206189379584058) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348640) (lf 7674737337554715590692) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3244337)) (node (node (lf 10805829789) (lf 1026906484464451612) (lf 10805829789) (lf 10805829789)) (node (lf 936859236700815496) (lf 8265105231896812109908) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 135805726941383) (lf 127556905664586) (lf 135805726941383) (lf 135805726941383)) (lf 3252619))) (node (node (node (lf 9739988966106397196292) (lf 16644137080) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449468967) (lf 7379517379178834346028) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 6125012663782550487052) (lf 123709085524113) (lf 123709085524113)) (lf 2023651)) (node (node (lf 14026940557) (lf 981879282806915096) (lf 14026940557) (lf 14026940557)) (node (lf 104466155454634) (lf 918834387058524214) (lf 104466155454634) (lf 104466155454634)) (node (lf 1810525) (lf 12349259798) (lf 1810525) (lf 1810525)) (lf 3260681)) (node (node (lf 18143888236565) (lf 8486322014807327686684) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853765) (lf 8043735289215570313288) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778806339) (lf 122057199960106) (lf 6778806339) (lf 6778806339)) (lf 3211591)) (node (node (lf 12013854883) (lf 112162400469046) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 8412724221582542372950) (lf 44535388921925) (lf 44535388921925)) (lf 66528037642341) (lf 3539325))) (node (node (node (lf 1663115) (lf 1008908577555300359) (lf 1663115) (lf 1663115)) (node (lf 1369155862660497424) (lf 9150422824656682041388) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14295916739) (lf 909828289194442764) (lf 14295916739) (lf 14295916739)) (lf 974935)) (node (node (lf 945853788618670227) (lf 102262098051096) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12819292335) (lf 9150611981338590085174) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 7305631313796454940698) (lf 15101305037) (lf 15101305037)) (lf 3211543)) (node (node (lf 990879889489084556) (lf 8265042150715703230492) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821735768159698950) (lf 8412724213885960978504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076773038304280612) (lf 13154844740) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359067)) (node (node (lf 10846928735012479320070) (lf 126456320278586) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306155323589) (lf 1117015860944175200) (lf 130306155323589) (lf 130306155323589)) (lf 16040878251) (lf 1138712)))) (node (node (node (node (lf 1597579) (lf 12482723851) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 117661971955796) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 93467615510536) (lf 6375989319) (lf 6375989319)) (lf 1957999)) (node (node (lf 1187979) (lf 136348502524016) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 963864885774172204) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 891800691847462932) (lf 1761367) (lf 1761367)) (lf 893021)) (node (node (lf 7896026205551422750854) (lf 123152819290136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13356277955) (lf 8412670162993851039802) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162911) (lf 127553684439066) (lf 123710025162911) (lf 123710025162911)) (lf 3227943)) (node (node (lf 14966579351) (lf 8043744272225569259548) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874309) (lf 8412697194487219961932) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118798886) (lf 8560181070686570725444) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424615))) (node (node (node (lf 13221601413) (lf 15033491552) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 14630649946) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418185) (lf 114358336749576) (lf 62127843418185) (lf 62127843418185)) (lf 62129454063665)) (node (node (lf 2214731789) (lf 13690830872) (lf 2214731789) (lf 2214731789)) (node (lf 16711622839) (lf 7822320307239519846454) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287955625000986) (lf 5903651740395191353366) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3187075)) (node (node (lf 120407060603027) (lf 7379472334386467536924) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412128261) (lf 1026922977138868282) (lf 46734412128261) (lf 46734412128261)) (node (lf 141302345490641) (lf 999900283486847014) (lf 141302345490641) (lf 141302345490641)) (lf 3522871)) (node (node (lf 15100813457) (lf 109962706092076) (lf 15100813457) (lf 15100813457)) (node (lf 1044949476249731208) (lf 8486484175180238897236) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9076870068535266394278) (lf 130855843250256) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3449251))) (node (node (node (lf 900799099506311300) (lf 954857684640038923) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819243183) (lf 8043600165833586163756) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 7305604284502109274124) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1859763)) (node (node (lf 11879587985) (lf 94565516541976) (lf 11879587985) (lf 11879587985)) (node (lf 4094124077) (lf 8412670160794827784246) (lf 4094124077) (lf 4094124077)) (node (lf 6241869853) (lf 107762206408726) (lf 6241869853) (lf 6241869853)) (lf 3260685)) (node (node (lf 18143888187405) (lf 7527109337371195686940) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311429) (lf 954873079682203720) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 7305766433879904206896) (lf 15504023779) (lf 15504023779)) (lf 3457357)) (node (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947140) (lf 9150611998930776129622) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 136904835916005) (lf 3441023))) (node (node (node (lf 81000833945388945089052676) (lf 1026930675532202056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 8412616112101741101100) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 7674737324360576057356) (lf 14430134419) (lf 14430134419)) (lf 16712130791)) (node (node (lf 10182981046451145187332) (lf 1008916274136809496) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12819308705) (lf 8043681238323460374586) (lf 12819308705) (lf 12819308705)) (node (lf 14832738461) (lf 6493992588950267789338) (lf 14832738461) (lf 14832738461)) (lf 3490073)) (node (node (lf 2214846487) (lf 9150485866255372320796) (lf 2214846487) (lf 2214846487)) (node (lf 127007486189767) (lf 8486529204579442917448) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108474425509) (lf 1044943977549987910) (lf 128108474425509) (lf 128108474425509)) (lf 3211615)) (node (node (lf 1035927981061849222) (lf 116561655005256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 1117019159479058534) (lf 121509793800333) (lf 121509793800333)) (lf 130857723052202) (lf 123154362794008))))))
set_option maxRecDepth 524288 in
private def p26869 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25e038809683f7014c0fd420380a6080a0ffc05303fd07f602981fc8403014c100421b80ea086a6f8c0751be10e2602a8388822f014408b411d80a2047208fc051023d01960278064812b01c404a409380e2024a04cc0710131046e028811a8233014408c4061809e01820a6c0730299052e039814a82a301cc0a8438b80aa0e2a1c6c05507190e1e02a83869c3b0c9c70e41ad8e2a06b275bceb700ad03a603580e902ae04ca769c56d004d3a3e1fc845c8e5f1eb43974e7d818e3a3a6f3c6bd1bcd1d360288191022d1c963408694841701ac0c382c704aa071c14f820b0e4a1f243a68e7c871f01541c74ed1832a14ba767c52b0a5a3b3623d84d48e53185c12247098e521c223a7c7830e9d3b2e35483109d93141c54c47038f8e1c0a086c0e702420432763c07303361b1a373c38109610276373809c80bb00dc027805c9c6300e471846c781c6109c05d40818d8e0202379c7a30de53b163aa86d29d8701d412d80ba9d070274741810e8227061c03581129d83029c05c827c9d7f1f7435846d9853e1b62089c0eb053e044a75ec02901011c9e36a87268dcb1b9404e444d8ec61132372c6e50daa0162375c6eb01393aee0518eb9816a09f2745c34b0b211b8e371809c8f631f3c3d886548e43011c3904e7d858e0bba3d5c6d50e6d1c8601680568e0f0494062824d0db11bf605a80af0f551b6602386d90f061c840fb8007000639f236cc0470db21bf474546f98df21c1a395c7830e551d6e0c3806b1d711d463a8875a9d730bbc099874f0f061c2a363c6c70139380e04e844b1c061b8a75bce950359081e16382069d6b13642368503097d3aae0298eaa9d6701b41034ea78cca3a9a3a1c7cf0e851ca63d187288dc31cac3c186e08eb301c406a823d0eb13ac60ef829684bb09740fd46918d223abe35287bb0f9e1f32756c38109691a4e332846909b61a4a366c6cd0ed93aae12e87aa9d53118c29b4ea78cda1a423bcc7cf0ef11ef63df87bc8dd31ba404e4ea58eea1e343f047678f9e1d9a751c1bd06293a8633b85070d693a7e0cc82fa9d3b17346f74e9b85020ba41654e99885202ea74bc4350a5539e6028819d1cf11c8e3e387228e3f1edc38f4e958e2a1b563db86d49d1f012c747405d81a20172749c1250359044e024809d1d06044a3a0c7db0e813a4605b82fa9d1f00ac02b46dd8f921b726f9c6b50fb31a946f987d89d1b375c3c94e7b8caa39ec3c94759807a024a38dc7c90e491b6e0de83168d8f1b8c3e386da8d8b00dc0bc46bf8eb6027436386ea800b1c6c39086bf0d8a1b4c3ac800500b13a2e02b800102193a2603e8e8784ea1b743e487349d0b3a0c04e46fb8df6027237cc7b70df13a0e37c87b70dc91bee37386fb0219001600283749d03015c73bc09d1cee1b4a73fc7a30e111c463aa87108e0b1f2438247558f8e1d520a7c073029d39f608680570deb1bd43e386d28ddf06b407e87130f921bba73dc7db0f5d39e6156811682a701cc07681528e6709d404e87331cef1f1c3714e75939e17444e64e73814639c605282fa9cdf014c13487ab839a07ea031c04f00c51b2e36587aa9cdb19b43598dd90d1d017e01d805e9cd701cc0a94ddd8cda3772734c34f0e7f13ec24a46cf8d9e1cfa0ecc1d703b2198a349c48d0eda1a4c366c6cd0f85399e27281a90a6d059e09881668da31ee436887d91ccb19b435a4e6385060a52730c6830d760afc34c4e5f839e00f40f84e5d88e6125a72dc6790d6939662398e5789fa125a39cc7db0e71395605c852c9ca714d4728c7670f9e1e1a727c6650d25393627886ac9c97041c15247b38f6619523b4c7bf0ed11bfe36686fe8e8b1df43c687448eef1f6c3bb46c98d921cf41524e498eca1dc63ed87709c8f19f4722c1070945390e132821a9c8313ec30c835b080538fe30a84f10796100a71ec6b10c821f643ed87a49c771a3c71cc53508c71ef43df878888b3116405384629c6f162c35584949c6b19a4233848a9c670044011836483a307440e782dc9c63013c06d805c9bff0c9c6ff4e2f987e0e6461c4e2d8d721a72715c0a3014e14aa714c0a7016e0702713c05507121a141c346fb8f461bea2d3c5a70b5e198a712c2850525388e05680b3004d388635287970f7e1f4270fc1d103a6198a256c685095a015421583889c3b015421583869c3710d405d4e1989ee102270bc6570cba12ba293c1950a4d385635d869c9c2719fc34d45398a0a14e2708c0d91c1f013c02e4e0d89ee1032705c61d0d5938262a08e07884e1182702c5f10bd619fc3314e038f8e1d8a700c2610c5d37fe03b842b07a512ce2598659095915162a285430d5914fe29f853d0d5937f603b83211bf914a62128055074e0c7c1c445258a5202dc29243af884e14aa02fc04f01ba0ebc02f4dfd87ce108c1e94dfb88fa11fc33082931bf307bc0f380269bef18746fac4ff0d5937ce3ed87ca9be3075410d4def8cca1a442bb8ded8f761e563e787949bd71a9439787ad0fa537a630e8de789ee1ab26f2c4d9097d378e07a81749bc3114422b80ba9bbf199433685c30b8e172430f8ddd8d22376e3598dd98f72375e3ed87d89bab199433886929ba7197432c85c30b7a09ac0fd4dd18cca373e33986929b9b11dc23c80269b9713642818dc988da12f26e3c60909c60f7a347c6650d1d371621f84451759) (q (ReplayFast.packedGroup 6 0x3172633c6731fb9312e6258c9d02ba319a364c6c90fbd317662e8cf49fbb0a9472787c58d9e1f127edc1311db20b2a7ecc46108113b3628284be9aa301dc0398ecc9a1701d40398d0b1aa20b1c6b74fd78c3e17fa7eac6cd09193f4e00d80a9022d3dd6055809f04f93cfe79f874a992f3dd424546918cca1a4262ecc9702be3172625c15702b2312a7e8c15d18d507f613181d503f93f3e01f809683bb2894507833913fd076e0ed81dd0cc53f3629680a308bd3f2e0e181e09f930664169814a9f8f19d43594fc5832602ea7e1c42508b93f0612d82351f7f073c10d4fbd8bb6175c5c24fbb8c0e3e4a7dcc5d10baa17345c04fb78bae15f46f6868e855301441544f4788f63d1a7dac4f91cb93ece7d680bb00e60b727d8c6431d671b2c3e0464f8c2a1172154c05509650a86150864f05511b86110807d0dc23aca7d7c78b0f953eb603a826501753eae6ff8fa98c2a17f2134c26903f53a0e0248e828e4f1c9c7594fa7838e3aca7d2c041004d3e8e2b486870cc53e8613d861d01120912742c19701da047a1b6c42b06d904460bf8e8502211e2627085350f0e1e243b387bd092612341ca864d0d1d3e7e06a80969f3b0bc414582d69f370ba46e88dd90d693e6627f809102f53e5e12f82fa8d8f1b1c18b4f959bae1ac2793c2e71e4d1b1e36385509f2715542bb4f9188ce12327c7c78b0fc13e363b487de9f171aec3564f8989ea3c8a7c3c4f509293e1623d84d09f07125432e858a9f0311d47344f7f81ae117a1b6c32707110d8e1b1801506d93df606b80969ef700fc1f98f7986420d927bbc65f0b213dd63b687ca9ee714147b8c4d90a6d3dbe2778475092d3db61e58f0c9ed71d9c3ca85750ca2122a7b4c47509353d9e0f582969ecb0a1414b4f5989e219b42b083cb099e3d642fd4f6386b6126a7b0c3551ebf11cc24c4f5d86aa12727adc6bd0a8d3d6630f85010d613d5e1428f5584260b727a9c50109a13d462b085fa9e9f1af40de83129e9b0b9c16c4f4b89e20f2c2674f4989e63d1e0a084d09c6f0d5471b4f458aca009a7a1c50509813d063b687c31c9d3cfe3b4848c9e7b19b472743e1888218241f04f3b8aca158c0134f3989160cc40bd840d034a10dc29d4f3788ea133a78fc4db1e3d3cd610985fc9e67084c16b4f3184263cbe14282d69e5b01bc034844107c13cae75a8f299e4a1dea793c1a506253c963de8e4e9e471af43564f2185020ba41674f1f88d2130a74fc26505a63a7a78ec07101a602ea78dc4f109a93b1601f80948e9f0dd476280588dd3159c2fd42ef849e1ba43a782ee9e3313e40bd4f179aca0e5c6b04f15806e0252290c52108f6133a2a7c61d081515262a786a90a913c4e12f827c9e2303cc142814a9e1f065c08b4eb783023ada786c47b09da145c2674f0b83e20a1c14a4ee18c263b82784c14b029e03d42674f0784fa02e422e4ed3847a025a6dac1a10a5936ae071827c9b4f15bc76945b78b6e105420f8da68b6f36d42098daa8b6716cc2db86629e0b12dc297432b86560ca43314f03861a1ab2780c42507111f4e2398494847f08fc3e94eff86121ab277ec28305253bee0cf81169df318543004ef78c2a37d277ac5610b153bce130827c9de313ec3564eef85ea02ea363c25f03421b1a70dc1a11c353bb63178eeb8ace1802774c4731cd11c4e36e87129dcf0c941b44ee58052056475b4ee3886a1f6a70dc26d1c353b862b086009d2b3a540d74edf81ba383a76ec425070d3b6e1488662848309043564ed98e821eba75ec31f06c93a2601283669b8f387c0f8444d8dc611323edc26d0c5d1be608786f902691f5e14282dc8f931f2408b47d58072383a3e9c3fd012d1f4630b82428f9f181c3ae47cd8c2a1ab23e4c0ef05291f1e30c8df48f7f05f40ab802b1d6d1ede18f83668f6b035c1fc80968f6703840e04325864a0c8c33147ad807a090420080968067093406080330452020215bc0e108b50ac6158865b056d02060348e88809b01a40404005809a0012256c4ad095d081e036820682270954089410d82fe0432383c17f0e0d1e8e0348ebc80b3011c02c4057808e015a2bcc6670af115ee333857a826701ac09941f7809607da104c06d041104d6035813486eb01341ba407d80d201f21b9c04d06e50dde026837683f3012c0fc410f8092043a088c049022101fe034807e8f4311046e3448f8cd2123a249c669092512463348490891b19a4246448b8cd2122a2bec6670af915d633385748aef199c2bb479f8f7e1eca3cbc7bf0f3d1dce3df87728e7b1efc39e478d8f7e1e5a3aec7cf0f691d4e3e7875c8e5b1f3c396470d8f9e1c32378c7b70de11b8e3e386e28e8f1d4c3a347018ea61c023c5c78d0f151df63c6877c8eeb1e343ba476d8f1a1db23b0c78d0ec11c3e3c6870e8f331eb43d0475f8f5a1d7a3c1c7ad0f311d263ed87488d871e0c36142e58f460b923c0c7a30f011c5e3d187168abb1f242ae46c18f921b0238cc7c90e311a963eb86a48f971f5435247b58f9a1a923d7c7cb0d491e463e986a48e971f4435246558f6a19523a4c7af0ca915763c8855c85cb1d2417246c38e960b92005c6c300151b06360800a9d6f03140238eb69daf011c0be80c7024e00ac0ab8eb681d305f4074425d80a6097276ac6810d31390e03a8e429c13038470443d380ee0f4a04dc0710135) (ReplayFast.packedGroup 6 0xe6c6c141118b8a0c2408847ff9b360e8c6d947e7872e0e746d241118a020c1c2a583910dbe0bf43ff81110a020aa4028804f183230fc608853309422252088c41f0a020aa40298051008a0e6c6958d4719ce364c062812509421f9c08847ff87221b7c02a84470ffe36b2223c055088d40ae1cd839d1b79407605980a1203940a60c486d8a04f01540288ce2a04b1b44753502189ee0d9280fc04f18511cd638c8734a03b0fdc22e4cbf89b632fa80bc019001a0da430c83649f2b117430c85f09ec71a3c7ca87b899ef01540298d44998b36b41d28db28b8b015465a85c5107e072c1cd8cbb196e01442a08c8f203a32820e5c04f180d07260e581c90e9132be1c886de8b8b14c42e24c31872a30c22e2c5c5072202cc0508461195d32e62af858c9967197432b84b0995f0ddc0278c3e993f17c42f7855f0b2131a62aa857498bf095436c47898d0a407a2e2c377072202cc05087890b8a0e742308cb88b8b0ddc1c880b30142015462f45c18b8a195c2e0478986ee0e4405980a100aa1e2462fc4611965303e27d8e5c8f130ddc1c89017072e1b7c65787890be2172480b835b10a6209c75384e31c711e2680b8788913f335c0928d208f13214c3c4882c8d7f1afc67b815d18d11afe0af815718bd0dde81086bf06ee0154028889f0246338a44fc37700aa32d2447c125191d221e02a8051198a048c64f48718b023b6a437c47309f63d8a402c66d0d611fae1e585fa82230a7c12a81108d7f01541bb8447809e30e221dc61d012210321bbc43b088e111480b839907360e4c44f8ea70f761ee43e187671bae1e2c437888f09c238d4249848b0a6e19342358377024220121bbc7eb00a601440278045181e1ad4358818104aa166435f837690df21bc80b8445087a221c1c9839b0722013c619835b0be121be1cc839b009e31123a7c87110dd002600480030e9d3fb626c8df290e3111443847558da61d541b946838d060afe15f8feca047186c35647ff8ffe0154028839b19c6049469447ff8ffe40862228804a03f015402884730961405e1609016a03b04943f9501b809e310a80cc05100aa406280bd0171b0d40662598830a02f02cc057805500a214b4295868108f612c280ac4f3028205d2370c6e11c8d404e35684fd09fe0d92808c4f30d59403e3f98831020e20627bbc61b03d63ddc149500980a6014414182b48e57157c2e146e18ee21e1236fc0b301421182002c00503f1132e279817a858f00dc804420788660e220ecc32107a501f62658e6a800f07640fd4001858e088403e81330002001c370407d8e1639fc39586df040e000c03e46e184961b82806c2ff05ad402e27883c30a411be60c280eb02ae048437c500981a20182803c54705523782802c7bb0f2a15d2801c66f0d1d400634486629fff13e42a644898ca212242bd4ffd8796102a7f0c55f1fc13de62c6858b00823de27fdc7910ebe0f927fcc289052d3fde26c850509793fd630e809104893fce1a38359004d3bae03b80751dd53fc61888fef84e2190a3d4c78d0f513fb635d86969a17342c4104feb8cca13944194fe989d203ec7c84fe389ee1af43e64fe18bc2162a772c58d0cbe0a4a757c07700e613cc2694e4b82fa3b92724c0ad013e11826eec661052935467d785369a17007468580ab01520bea682c4530aa133c63328cf09a03375c3594cf58eda122a660c4e71065326e27f8408992b18bc3014c598c3e1aca625c75d105f1eec75347ef80ee01d4770401d9fa61fbc410801d102d206e35287471d35007640d8c5b015600740fd830705fa3164417880c989301c403a861b1fc120be6248c4b058e20ba62dc07100ea1ca262cc07100ea01cc0b98179060e1aac12247ef8fde208262bc07100e613f40bc4c5580e201cc72546e78d0a1b9a627c4f51cb920ee33282e91bb920be0388073189e312a3f7c82f0fdd20ce792874a905f1aac10e8cf48fdf3f4c10e87ef060e0bfc417883318b6325462a4833815600740fd807500e633046808d05053e206a417ce4918b201dc039880d10361fdc098883b1e1a13542698c57106611942808c8d105d3166054809f03811fbe7e98e4919361fbc10e80ab013e325413e8cf300ee01d405680ab18b2354430a8fdc9aa3203c098888299e702b4054807700e6354429684d2992b01dc0078075003a32523f7c21d00ee003c03a801d0fde3abc62d8c55192b3b840f847ef80ea01cc660807500e633cc6248c9502421fba62dc07100e6089410f8c5a99371af410e80ab0152027c13e8c6585f60c52624c0751fc631240ac815d193531267f1807100ea31240ab8c6498b320ec406807100ea01cc098807b18aa316c10f8c589d5f08747ba4e4b89f206f40bb4e49843a33f43558cf49b9f1d2c67fc7bd1e7933d603b800f00ea007467a4cfd80e201cc0bc4cf19d5e373a65fc4690919315e03b807309de315a649c67d1c953236274867d020e03ec2518e4909193156038807500e6315467e822119fd315e23a84d4989f315c14f8c8d197e057c62745a58b4a198a62bc07100e633c4649815f18ad3f9e3c886cb0c813f963c887830ae93f8e038807500e63164679815f19293f860f582468f8b0a943e2868e9fbf02b4055807700ea3f7677685fe8fb31f643594cf59dc218040f88c9d8cbe0a5a62ec5d7109d312e03880731896))) (q (ReplayFast.packedGroup 6 0xb72672c6ab0d4e151a670c435198b099c05d4cc3888214d2657c6cd1ba9320630b861310c931fe0de8ffe98c3050437b4c5f839a07ea155c2ab03fd31460e681fe987b181c2ba4c1f8ac2184c2c6489f913e1912002c0c70009301633082b497f7049c0158eb680130a1416c400580120012401c435034214aa3fec467094902c60588fd119f11d3e27a84968bb317643a745d38bb2174c2ee8bfa8ff70e6c32747f9941a174450447e98fd238ba3f6cc450fd340ac66247e5940e1d3e2ee8a4e8e4f0cf419d89fc8e3b172c2ec85d7170d1c665c18fb916fd01f607a807c8e2f034478a46fb839e07c237bc47509a1059e26f81668dbf15ac01346dd8cda3d8a36cc31f1db91b0630a856d079217ea0fbc2130485078e0e181f703c6171638c871c888f00fc049441980ca018c0538015070d0dde3068574822319bc2aa90050d1d01163068dee802f02cc05080510722005c02283770736339c2308045002e04441c8805106ee0e5c66f839b19ce1fa462884191992057c0938f190fd910661c8837700a20e6c673839719be40742a2437780a2013c608437189fe05ea0b7c16f01290dbe232848a8637136c234848a83671ac46ec8e4e83133ebc29d410d899a0532022c0450db20442058c15f02ae3182022c11101ce005c1c8804f06ee062460c817f008a104c1b8836f083230fc40187fd021e30f43c486f70e4e1fec36e8c33066e00d43fc807f07da3012022c377009e04440c487e51832014c60e8c5f002e02c414f8c2d02fe014c0278c1d01ce02cc057804505fa308412680cb013a3a0c38b849f0942406c2968531036502c63f2817f009e014c60e80e7072202c40508045021a1bdc22386fb019a02fc0658c3f180a30843f48c33063600d43608c1f046e09f2223c053009e3074126825518420bf4616418998be005c223804f187e044407383770826014c0278c1d008a0c1c17f8c21185a0934067829f03121f9437d444786ee005c1c880b30142118402785410552111c6214377809e317c00b81110722048460c837718660e4c1ca8c3f188a1b7c2e2854486ef013c08881211832014c60e8c5f072202bc0508019001a0ddc61f8c7f03820c2c17f8c2d053e404c1c8805300a21aac80b84970e9e196433082b898ff0e440888c5f009e048460c8377016602bc7ca830b0a8e1ab480b8f6f1cba14ba62fc111009e1fcc62f81231851317e0288cd6910f0b9c81247e98166028474746d387ce1172223c4a10ff9005e02a8d7d002e01541838d65002e0444223902702460bfc3694727803200341f38dfd1ede0d921bbd01d06ed1b6609187f28b8b0b042e246d3818e0154029805119c635146c886bf849a40a2327c64f07420e8c6d7464f9b320e946cf4377816602842a28460835f062462f4017888e005c44387f2802f015402881af002e0ddc0bf8ce286ef01546d684470222049c062802b0c9e14c41bb4017835e111c0888127018a02bc050805500a6014400b800d02aa057c0ab86bf1a86338463f8d1702fe024c0a5821d05861b4c3ac82371a6e355439081c304a61c9a369c017015e052c161805100aa33840298d431ac632bc73e86d90da6363c3918fc91f4e355235fc05500a2338c67b811102aa111c1d086bf02be01543f48c80900313c420447e9815e005c0a68447022202840068095012618743f48759053213c477f47e9998632bc050800d012a024c30e80af002e053427883a100aa0fcc2668d9d0d5a14cc20a88010d7a1fa2661ccaf015e005c0bf814b024e031402a8cc3100210446d44cc380da01bc6a982d30db23632657c055002e093412a82531abe3f246a6480182fe049c062802b008a3a0235fc15702aa049c06280550142014c0288045001a1afc6818d091986344404a817f07fe0fcc2008d151dfe01bc2088d071cfa093473b41af835e05fc0288055030633942238111024e0e44657853f0a7a407c74a817b0fd906be1c880b3014211842238111035e1c5481086d500aa014c6a28801024e0e4405980a11cfa1fb422e80b1014201547cc83f904fa3c5a810c4470222049c78c901f0fd906be29884470222049c06281af203f0444223880102be0154640480182ae05540938055015e028400b800d012a0fe480f814d1b360284006809507fa0fb41fc84f7012614fc267849d0cc21fec14b833b03d6200280fc0551a310dde299837680ff057c03f50198472024a360c06d038e1b0203fc0bf00fd3e5600c800d09ea408274ac0b301420ff422e4c8f80aa014c34285c298630e646184895853e1c1a327ce9500ad171605980a11f291676310859c88b71b3475341cb80aa014432e8657096904460888391003200340e584f709ea0d942e241cb839604441c880b30142116c1fa85c580aa013c6038cb5072e32c2088c1cb00a2323c2e2901900aa014c6a2805500a2338c08880551aca407c65783910166028402a8895024a34a43278544912b093480f80c70b8a062c44a8caf0a021b6402a8d910d7a0bfc2a5489580aa171428082a900a235f444a8cd6a03f171402a804f187201446089019894235de2809018913f3acc75341cb80aa072c65a839b196d22562508830822317140278111185222541c880b3014201542308d7d112a1404154839100a20e5c66b8d77094240742a2889f0ff9225602a901f1afa) (q (ReplayFast.packedGroup 6 0x441e27984cea20b03bc2584fcb89ba3f2a881c48309a144063048690998319946604eef85e63bba87fc13905b543f630b90fb89f23c8a87cc08504f6091287bc21303d60a14797829305fa07da87ac6850b7d3bee2588efb0955405e1de90171c1d43ce0a084d497ff10b42a3438b863e0e2a2e7c5cf17fd43c62ed85d7141539162868e44a1df041c66b50ed8cce3c52722c46d1c89438e19e90e2a1d71af4874c1bd09f21542856d0ad0f5d3a9633b8ea50d61439e33b867915d143967be8f18a1c70cec5a950e18782130a86fc6850cc61b7e2b486de8ad715ac01350dd82820b6286dc50d1535436626d846921af14344ca50d58692126a869c04106ce434601281f09d4b3a9425150cf88d226563dd87b90ef2375c4ca84be889b033422646d18cda1b426f6cded0aed43362708a2099ff3a8467f87dea19701046e350c988fa15a482650c79e520c6a862cfd51d4d340619e833b16a11e9668087a48f0302743c08514a18702341b850c18f1a34da85fc12f02e942f635d90bb85823b5285cc64d1bc9062622081889d93077c149457b866215ea5e0c5051d91244e282850712252ef627084d917811e3e27084d917791c06380878e9f5f113c7d750b7864a0d9a3b9c46d0a061dcc75a50b5867a0c6c794857ca16712bc25884310a55001e1358006a163029c2964ddb9bb6393a795c6711e551b863708534a15f02dc22f4f2588fa0de41974e65824214da15fc681057d1dee28284e10cda3c943bd87df1d9a399409782e7001142b63bb84bea15707bc14b469d8d760b0434e50a99ca60c6a853c5071e1d429684590a3807e05e2850c46d0a06391a84fc4e7175542760e685c2a1371a9c18b4ebf8eba3afa84cc3371c69425e8328eb31ec5425621b85010a69424e2af901ca12309ac0fd501d87024072847c50110092e2e81d8b8aa11b10f471cce391c9d422e0ba817901a6025a844c013004a0d925c5d08909c613645c55089971a13745dd5087968a138c5ac4ecd88d23b32842c6790d65420e342852b094e10d42e3508189c2136c5f3507f884e0f0c201507d885a14b27ecc07100ee027c0568fd8a0f7119c64b507989c2124a83bcdbd1a5e14cc6e05075a0da0b5a5e1c4d9178520ce3328832a0e713f424e507185b20b6c03a906ca0df01cc03a82da9a4b34946c985331b2941b6146828f004d41ae20580d708c12b96338867315c93ef62838fbd100941a60dd8314a0cf3ec475350658c42174432050638b8616fc830c433070d3d4630c8f5099d31104674505f8a0e1b7282ec12f09853f362368fcca0b7141c7334d51835235423b9c77b0ee6391a75bc4731d6d416608b84b497a314145e8456b8d0e15ac33150578a1a14145ed505589f602341ae840ca0a713644994bd78a1a2f5a828c65f05ad3aa67548e4ea09f138c4d84dcf8cca373a826c6850cc5412e825898f09c626d2825c4eb09ca2eb25d3cba709c613944c4504989d624d25d3cba709d626ba823c4ef08ea010424d4f4d8a0a1dec3ef8cf9132b39940978f4c9327264c26c84df1329264e5dd84e51325411671c8ea6a087183c3ae4cf599ea1e6a81fc4e9207d400e801868ea0830cec245503f89b613844d3503d867a3daa81dc4db09ce13845ce50398a0e1ac274ec5550cde3a727a2c5930b1a0d7c7a2436f86620dba64bc669192d40de33485db18951dbe083876f0e0204a281ac685070212aa819c03d013533de2798cf6a0630a2c17882d88ec337ac11843e380f61f2c3b083e2930340c4819898109c62652819c4e509d62e32818c4e709c213a44c3502f807a0252816c99d09d62e4a815c271048940a61bb8ded9bda3a9a813cf6b105d40860978f84a03f120c0a484d089131224245501d8d0a16f280dc5071aa1405e1da803b0779404e16b8199029938867108576a00b023c12250038f761de46e54ffd8d0a171a7e8c13112f13f3628684bc9f9719dc2868df29f7b3e3c29a4fbb8bae176c4be4bd18a0e2f427dcc67110653c563038f149f5f115405d4fa785ce1ad27cdc12f02f13ce627f87bb0f861d9c3c58f389f2b0cc421d4f298eda1e6a74ac66d1e523a526ccc5d11e1e36643ef4f638ba2400a7acc65d0cae12aa7a8c3511fc13d1e31085d11cd90ace1598f43832e03b40a64f2d81c2118278bc5d70c853c562eb8c4a9e1f19d431086b09d6f1a042554bb58a0a141c5da4e9588d23fda747c47f0cc51fa63f487ec97b314345ec4e838a0a4092740c259009939de07d86929c5f2cec69b8b389be309ec124446388c63a9a368c6d11c9d376628385369b53114c2a34d9f88aa36761a9840c83db0d7c0f685909b331ef47534d8f8c423f1a6c6c33b1f6d35963dd868e8003093c0004d638cf23e6a6afc6151eb10206060808082231734088459d8cea1672618c4271f991ff633887fc8ff710dc3fd416785c2059a0fbc61703ed1ffe1ce8c308fcf1f9c3ff4d5589e23ff26a9c02d1f9535362e68fbc9a87038c7e14c8d88ce323267cc4d91e8531863048f2c8f7f049c3df453989b214e2155c4f319f1075e2778c60821b075c155407f83360432018c03100fd10ee27f843a9a6f172c7dd4d1789c23e4268ac4f31e8d34460768f0e847f035c11f47a3817a1e8a684c6131ea101f60cd807c9a0f1ae476a4d0384c637c267cc14109a533de0a084d10cc2) (ReplayFast.packedGroup 6 0x342a64ac0ad015601dc03a8c948faf01d403987d69e8b18647a251ef86da3c04204457b88ca19442bd90b8a3db18642c551eb89d61d728d8c02309023c6c8d884cea0e3009c0a4907092cf138c2758966a3d3084c0fb91e7848e035404a51e585c613943ae4f178c0e3c5a8f1c26d0bf9478621787daa3bf181c34851dd83aa3ff27dbc6071f6d0fb61f680d7084611728edc1bd0a9539ee73d8574a3b30fe47624fe58aaa3f9287ac1a10a953fee3068ffa9ffb43d47fe83810be1475e33c82e905c21f628eac61723a7159c2fe51d1842608640f84fcfa20a3bea744cf6b1ac931be0098e88981b09747558735850e0a4a200c61b03d632e2155c3cb0555092e21a842d0dd1087e0cd8c6e83c311ec895418589fe13e42798b9c82e305c4200861b1f9d05f60c2817d18190716063824b038a00b410f82750e6a07828e7c505100938ee33885031c75473627684f90299034601b80d0a3970ba414082c8a39318642c950b989fa126a71ec5cb0c4219d471e438d884a0e32358c5051bae1ddc85c86b09d6713ec24e4ca18cd213a43ae4c99989a32640ac8ca08e2702fc5278a550b96294a0daceb30c8902fe05f8a4d0ba2292a05fc5cd0bae2942018c0bf02be00c438981b499af30a40928cd6a38f007c1b341db83b6086a8e2c6171e453c260cc82d31e11470e35e84f50a95470625b814ca37f076c72151bd85f6029422e51bb8d5a0fdc071845ca3730b0471646e384aa1b8a36cc3a70db146de305860714fd2b063398671158146d605180b708b946ce14082ca9d873b0c79751b18336052a0cfc19f023946be02f8550875f25dc282897484c7067c1d741d583aa098c0fd5133832205d2076c0ed2265018608e811b01460044030438f88560c9c1c751758c2645d2153c04900960a9a8d6c3cb1e3546ae31185090d6108061358200a353067408e51a78d0a0e042e34f718a063dc28d2c6b90e491a6e340869aa34713a48d0c0fb092515a62b483830b85431623390c4a33f175c303919d8cce1a443258e20a337344425a5199885a0f4a8cbc6610cb612ba382c515026a1c143bf51958c42174441d4ff18c2a3e2a7c9c6211f263a343ca82e70f4e3fc28c9cb3705d22bba8c8c3d1099d463e0c682eb2309463623f84b09d1b363c7468d36a3170aec731518985c21d72625c66505c213ac625518785763bf28c2c0cf082a1cca8c1c04118e13dfe1f68f7ea3031e1c3ee85350c6a1ac23a2c745097d459e8b38f3ca2ff014483880ed004d001612680048d9319e43648e5aa2fb3944245517b831e052a372c0470dc945e618286aca2ef035c21183ed012a00541e951758ac217f237bc4ef0ded45ce2b38f34a2e319dc3648ea0a2df138c3ae446f81ce11bc251516d878217ea388c71106e9330e2718cc2a2d7187c0d95169872e368a449c83f0a0e14144494ea989c23aa2867c505219d3ace759868e9837048c0908c1a856b014c028865f0cae0ad27eacfd50d1d459e3dd87671c69414679a821320a13cd630b8f34a2830d54203510386aa3f826d4c4f71b5116de28085b6a1e713cc8a0454f8122153a81fc4f321e531fe35e8c7e932740fc4c941ed8c3a07b26aac6151aa90eae1d58d4298c3138c6304d3589da34d27b4c4f32205101e2778f6885df06041774405880e1aac202400380ae000c0fc50438cce410a8b2c5351f1e1ad28b1c27b04f202ea8b0c4dd0e95457e338868ea133139c84c515d85120a528adc1df0af945662e89100995332a4614812319ad455e2828e5a9be302146f85155807e05ca8a9c5fd1a06171a8a8d13d04f91f9e038807708150e563f38c33072a31126d8cdc11b620e7462140d181a2025a8a7c563069a162a000c0c1000145262799148a29b06f478c514b88d212428a4d10709aa14840cd80baa10f421c27084e71695443e0c78e6a97cf415c8878be6a28f009c09e90709f4711f41974e8f83de44926a7c2831f4534d628b8f849a670d3423b849a9a4f1a147474c7380e601d416e4c7180ee349a637c1a105b1089609e8178844308846a78c73044a34d2110c221043e08a4638422198de08846995145884e14b28a1c4e10a75450609f8178a27f170487a8e1ca20704fc881513d84b609842fe513b9ef2342289cc25b043544de01d8062a26b0b9c7365133832e0462898c285052944be17f8008a25b223c4894d61833239aa693c321004d223e6648ca1111e301a087c0e7021d33266938c11024e3322693c12102463062689cd27186635846588ed71a2516de20d85b6a2570cb41e944bb8e861ec425d82ca886310c41c447079a5e31146b58ced0e0e352a09bc13702ea064407b51298cca312a800c2832001449e16f8e9a872b0e5461c4cad82761342616cc2d1959449688e8294a24718441195121863e4472612c399074a309288fcc9d0b1944761438289004d1ed601f87b4a23711ec8834017802e208a6edc66d1bb506ce33681b2a2331934245510f8a0e2f525dacbb5221d445e09f84d4a22b3fe414b8287004d444e4ee850513bd3f1e27e8dcd092d2fd628086dc97df07ac12446b78d6e3f1c5f7850517e944460488c9a985b30b466e510f976e14345dd4c2d824630b2489c9131232143448a510d8d16198a0b8c1710d59442e58c850d1635439e33690e6a21303d4331454f89fe153a3fcc7f91415)))) (q (q (ReplayFast.packedGroup 6 0x15bc915475785a601f2395c021002207c2391c03900c51c6e17088328e23185c10982468e13110432047058c12312a381c1ef1ec9163e64e858e8ddb0cf41bb45b986ba1cfa2d8c64d09d23cfa2aec4eb0c121d2a28ac3810e5514460f48f64883f13a420f44a1870212ca247c4e912e9107e07d8f3e87c72f4c2838be286eb38a4296431da4220e8461c42a18ace15842f342578c0e172c2aa86410f5215d2129ccd71a4108261a68361222907261448f66838f0b8c30883e283630b8c308807b09d61d820c2c34f1d6504ae30d85908217195c32c8e36821311b486b41038206196472b4103a46a1a1432d86592472042c83e87110cb2196c34292352472042c83e866b08ce3cf43dc8dd70ee2040c72d84a305d2071a081d2391e7a1ee43b887bb08ce196432d86870d0a48d4081810b20fa0424332866b0b2a14042888f69195a047c09582e9030a16e40d8829f053a07243fe87b1063a08241c883750aba1d5a104cb0119da177459d41b191e2041c66841858a0204ac357923505d21a140858f690d0e1964656811f2472196c83e88f1020e33ba095c10b09e61964268812f099e48e479e87b90e72196c3429235020641f40c281090cae376c30f81b1025607cc15081c7820e23c2095d13f1ea22c3c273812a8363376c30f8f3d0f761d0c14082cf040a45d20c2cb370a262472085d23902061a1c32d818517c2143479e86d10216464a0c2c685246a3cf43dd848f0e86042491c883f0cae196c85581850d46135c26d903b112e18648f68df503620d2c2c68df9224a079c11283012449061632b812ba2ce0cc4309858a821348e491a812b1472196432d868520fa13cc2e48ea70f761d0c91a89f3066a04244e4412b8d0a12dc29285c91d4e1ee43b885b10cd611b428686d109460a7c6a4410b978a43645f041098b923a9c3dd87672472040c91a810905020ba42898c67204a1284286891d0b5e178430d8d911afa0c0435684f3030a2eec84c8b6c8213172475387b91bae1eec3bc87672472040c32c8b1d166e178458090991232357c58741059a960a7c676410382061eec3358e4e820748d40aa86650d0a19ac3a187670256107c487828105d2040c23385131e7a319c3688ddb0f621ee408581090a1a156439c82a304ae04143518f9122ce0d0407e86ed0e461c0c1048135059d04168e58e9b04121c2409a4103a46a243c342812b083e1d0c32d8a9b171a1a1491a82e90502055433589151e7a319c3688ddb0f72041408184210a2a1ce4382877f05460b3c38d81c704a608225c6c7670c2e0c6c19e8b97052a37d44cac30b1f3124662338b2f161e143426d831b097a0cc41e0854e921f1a1491a841f0ece196c32c890f1232122c342865b0cb241f49198b0e923341f4594490f8d0a28bc79e9235121e143451c490f88ce1ee43b8866b0cb6128c083891911e2136c4ca441f8cd62edc487841f1775243e5db865b0cb241f4388cb1d121e144e1748281020e319a095d2350d0a48dc0958b8d2466123e5db8bbb0cd6107e79e87b90ee23914487412ba46e1d9c3a192350cb248e4918904309ae04ac20f8b0f066a40ea20fc767247248dc91890430256135c3a192350cae19640d889f3066b449c174812f1ea61b420d8c4db165e472c17482051bb6187c7d4412b89b61a1432d865920fa40ec233923502aa19ac2ca8ed3091e0cec19a89191e7a1f0c37f87b90ee2119c083812b02521ff425180c5083e144c38881b0a4633cf423392350cb61a8c16f8f91052a48ec7698b9d161e050489790149da7196c14a86850d0e196427f86151bea48c41858ed3123148ee3dc87710cd6196c2868e45132a23c291cc685145d3b4e769817b00ba332291bc7670d0a28bc2458a22a2b70a5c198915a9fdf185c8ea82430c3e3fba91ac68713bd48ce30a92318d0a19648d68f4b027648c2245c467067a139c245507d9e9241f481f5231849614b283ec21f20f93b4e08d811d1d0a46a400880a3026e05cc14b86a909fe3b4c18a522f8022422a916c61704261802915c3cb1df144460f48296a103024c06b8e3e979702349128dcd069242e25e1d08117862f2a7e2c61d222109b61368fc49a9b013c7e3471d8d5205ea38cc7191a9a1c745c45229807e31c2913c62f085e1802912c071011a451a911c3c524431854374521f85220c9290ec45d242a118430e8f22a43707547558246a43300ec7074fa584b63e9290bc5610b21485622e84f708c13a6630b82488b77038c74c45b581e603d42da85bb0cc53a661308e988b7f159c2fc85be8e43031c3904fa5846a09f2372c0c90dc901661cd8058864b0c947d25213814a029c3174059819201622d2c5a90b490216042817aa4234844619839b1b4148461c98397187d1ade359866d0d6d3a4e0628e92a41f0fbc77f4cad89e632b2906c4ff08050dae020836aa4170b740cc82d6a413066c263814ea40f077c0fb520589c2139449752038a5633cc05d520181e6052a61ac39b072630d28ffcf7906c547f6239904c998319c4660418989c606228fdc4410a751a0e3f78682993311a407d848c816302c464c4f5d86aa1f4a62ec4f51eb91a0e4248c5d0d0547e630b86aca3ef185c77545bd8cb6197c2de408180520202327c5c9073a193a341c8570b921a0c8f851f588da12fa8f9c6191fb20d443f351f18fae) (q (ReplayFast.packedGroup 6 0x77c8c38819106220fc05980af0a5a43547228507103a20dc73381d710110ad615a87f3106e399c404852b110e45a2602c6731031072e41f84e1056a172402a8051039611ec7538c050f7614043b384b5091a1a1440c87f3109603ec4048f49103a465442642b585760ad2602c4e11d4e1f0c3c58537034a14ac80a880908c61fca295c8191ac620720e5c83f016602bc29581cb249e3a9c41b87b91bae20643bd915705d2207236dc055009e1a3c2e483bc856b0ad492746898d7a1b6a15cc68900aa014c028925d0962198415c8c04a4bb014402782bb04a5496e280903aa4b30f5c25e489f8c12227a921d243052d495e14b86612171495614b8661092d494e7ae87890bd149466eb9040a49f014c02882bb180a4002926c2e722d10ae617f82b8a497185c2fe524986021ab2923c2970cc21d3a922c4b707a5490e330849a9047212c2f088228b33015402980510b323342920c0910c3a092291fc1df1ec93a263068e88995f32bc8e8c4e91c6912fe26d84bea2d30a1486e4daf9bba42e2671c67f0d3131068e88f2e8a8f13d42a345998b32338a61dc7b10cba3d2a49fc5550b9615d22e1c21905b916f616f82e112910e661cc8c4122d236ba003c65f0cb619842e180070b791fee16f82e1127d076e2fd860104ce076a1ccc7fb073230ea7c1c5e506aa1a5435386a91f0501f603e80f68acb15940e6858ca1e3269c28689a09adb18d431f8d6c890b13b427a84848fcb1af42a545d98bb243c43f28a4c8bb329542ec8a0c83c310ac0f08e1c98d7199c3348bcc8187030c0668c6aa47b13d424e523b9b9a126a7fdc4e7067a3fea91cc663246f120c24080269973179465c52358ac248ce2088d90a4630ffc7625207a45a10bc79a504984e2481a60ac1a912dd302e271904882fb05f460a817f1815489630b856f042217f2394c2130e51436686c898d09ca2eaa900c149090603da670c07519c10b460cc82d12401485e1cd8004a12b028c05b846099a738fc84a8f4a886310c470b40498092012c669521183ba35e28fdc4eb09ce25ca257c47b095d476e2e785e71b1140b681684e909ce263a8ecc2e314d136fe6df86371acd06760ce811682e71af4188415382a605ca6b0c17302f613cc6b051c7a40203cc05784f1217e44720a9c4cb02a546c6071846080fb01f49048496888f10242238402a327464c5d886111559464e307860d152145c630791678c1a27028acc3cb2441452660f83510bdd40e62f781969bcb199c303918885971d0c3bc82cb0ca63792322c4410c8932e61a88196801f003c8e345db8bc232e222dc5db08b640e2892c42f07a51d1658a860d167d10c62188cb2882318b4374415d8e8a46ca000c15d000101361ec84110099448658784e512bd436627184eb1365333631087089947328c60d8ccc9003285c3038a1a80bf0b1c02f8800a1af175c2ee8b0305c225e2079c0f302a143561748ea0a0830ba472d503d8c1a40f264cc4db193140e62709040986b19dc81c4399873230d285fc3c7236138f63038e3c9d2705fc7494001830e000279fc0e31e7d40ee35e903aa16b18747264e5f8472397a7bfc4fb21a915a634285689e6f108c7bf4da98d7236a277ac4ef1e6d065e3098ef482a7065c0a950ad81ae4762841c66f22b13ee63348fb8a0ff11ec84142ef81960bba722c6771c893b3630690b49a0b13dc68243e189c60f826cfc4f120fd331626d8ecc8107020c6cf4b6396c6141c5b644338bf618042198cc49b37034c762416f81a605ba1f9c03f06420fcc1b346d388461b4a602c65918090c76908831d1b35340635d8d0087670ecc1d8843aa1573ac42be4e8989c60cf4744446388c6399a84cc535097a10dc1e0920ca103138c8fd4f298aaa122c2e58f290dd940160838ce685ab187416a900520d941f61fa8efe9ee3041c83e4eb58a0a4592237c1010969056e75a815b1ee106b6233867109c2393c75487bb0f721f0c3b387710f163e4471a84a308de14d401a817f024203f406686f103590dd60ca8374a0fb0ba414091708e1318243844f4f8502324a363c6bd09f21b1c7a7504d89be04c48564fb19f621a3a25fc469217e12fa81ec4e72079107e334841ea08f0e04342847309553f5607d8fd4a07713e48ed4fdb85c6182c3a54f5381f604a26d6c2811fb50c7618e8dac9b8f11d48238dc69e7f10a42304deb830606048124cada2920f3c05d85238a4632b2119c2e300f613ac6f582329db713cc0a0908a9da7199c3348b5a9c8f07843314e378c2247926c8c6010bf63636133862e8f4b1e943204d7d8c42095a6a7c55f209934862838e4684bf097c13e80a31f2d340616082930cb61a6261cc5550dd92fe6309921697c70ba453b4bd38a023c3a5ddc5530c9631642fe4bb7a45619748d64b8d9a022d7c19c8b90923b15849158619242e355401e8239210108062d6820092330b8c1708a768e4f015489041dd8e4e077450b491586560e1a0eec1dd0e4e0cdc50347278e4e07723aac42307a5016602c84130ea9243e01e81788a3b14742a48897884a12ca2b5c2831a9e15aa3fecf3b03d604aa3f5c1eb04131aac10492168d2f3b6c34b4719890612046fc45d3a23a198a2e7c7190ba6173c2ed85d517f1173e2e985cf17f91ec630a87ea8b9f15c42e985ce8f53181c6c6477f804a086c13386c08ec3) (ReplayFast.packedGroup 6 0x2be427f86151e462c04282909894fb496c8124a039d4e1ee46eb906d0f762b0c8878a0305be3a9c3dc8dd714fa29ec8ab90fd16b129f675387bb05be1a8c3508f6b08d20cc40ee87b91bae1eec3bc84ff105e455c30a8a7c905f13fc4174a7d9e4629f2887cafb15fe40f48ab8af91602185435e8df495871de435186a1157e2ac456190711ed60b7c23484ff066220bc52b506d96062b1c5b782e905be455c53f90fd16ed3f467e88b6e891f123c83689729b5b3b4c5b08b8317122b2c5838b7512fe123c3038dac992f2b2464b90df8c0e44a283acabf09b62b0a602c7bd0f763b4c366875d180a2d5c8b08b44a0e32afc564884d157931fe63f91b7170141b627484df16ad41ae315862d0175224e44986e8a0bb13943485029808233da7fdc3311f6d360635582489693137c2758b489ae7252c2728ac4992f252c26f8ac298f331e427584e5169531e64bb84e312e111de24d924308f211dc0f481e5004d31de0c8811c8d9b1b3464b8b4c98eb13f47b7849708f202820bcc17918ee0f641eb8c7498ef35cc1ee8c7682f331e46c083db1ae90286050817886cf13f47b78497093a11e423b83671ff600fc050500f83ca33da804cea70f761e547ffc4fd050a0a5c0ef857d066212725e5c2851e5e0a5c1b881cf17953fee85183669c77136471d4ff38bb2362240ec81d160d3fc60a6872b1ec903560df85508133035404c400d801a48ea670c00d19c13f1e00692389f67003491b4433801a10ca656c00d19591b1e00686c685ab003416a47eb801a1faa38cc00d0e311ff600687fc8dbf003436f4faf801a437a104c00d0411174e00685d28ad700342b54bcb801a2f2a7d6c00d24510c9600683249f27003490f4f8b801a460a136c00d04d93d2600690709e77003479d4f45801a480a761c00d1d853ce600690749e3b00348b14f19801a451a638c00d18e13a3e0068e8e9ddf00347774f09801a3f1a772c00d22393b8e00691149d9f00347d74ec7801a41b270dc00d1e8937ee0068ff29bf300347d64de1801a3eca6e9c00d1e3937360068e1a9b4f00347634d77801a37e26b2c00d1bf502ee00680ba9a2f00346f04027801a009a67bc00d1b9933d60068dd299af2d4c27c8ed31e32154403c84371ff533260eb8f34992f18343038b50991f11641b1883797122d4c15a883716f931fe30786071501301626d84e71691224e70e85c6910f13a4273897090a718541e584f120d638fa21dc4e909c225da156c2ad23510f0e04884f10f763ce43ca8f6b08ca194419884cf0aee10ec1e181df23620922426c5d70d460cf4418864b0c9a33d461e484b992e193441948458c3a3e2a41fc4e7067a3a24325864d19ea0dda41bc4411b4120c681e8d64905f02442a7817907824172416c56722a5123e26d848e904f13fc7f84823840a17f240ecb030bae2c1240cc2df05c22a0c6fb897e902b1874048824690132b242eb8aca8fe7136c78a4789a07a20ba36dc4370a0231fa366c6090c1a2e02344c21905ad16ee04d803d1ec916661ef82d3235914ae21a8ece87bf18541e5922b0bfe159c77143ad9e960aac32e84f1079648ac78484d2856b2d848718b828553003491b9191004d083e33181d7801a369a057c511015d072e30a8e4c8167021c64d40af801a33dc7a4820f246d0286887817a80ab003430b8729042648b42ff865f241616ea006c00d05820282028c5cb1f25013e35d86990cb60a52006c7f3001a01440278ca9060e223a029c1eb0c363b9200cc6071941005e274919e801b005c00c8853001a014c05082bb10321fcc3398dd10f761f0c3a987670f1620fc21b8055009e0eec19880af105a0d541a78845104e183408884e307be212c71c83c10f12140477a8892815f014402784e120f214ec0d28cc8814301440278ca90fe5014e21b85c9075a014c15a87f3107e02bc0508051009e094c66b868f03821f0c6d7878b228620b2029c5c9107e0aec602868f0f861e2c0298407106e136471d8d770a69014e2e482bb180a1a3c3e1878b0f761d9c41f87f300a2013c41681cb09c220c4807853b1a2e049c608401990a6003421b80190b92005c1c88453075a213441387f30c1202cc15d8c050d1e1eec3e086cb0c82014c416903d108a419441140538c3e015402984f51f0e494c32c865d201e171c2cc884a816701440278ca88033005c02a8051109a006441882a9196614046478d99109500664268453104e182435e843700aa013c6ea87bb0ea61d9c1dd83310032202427591d107ca20b403d84f50d5a185c40a40198fe6014402781bd111d003602a804f002e0ef40eb80170166006400688450bc20ae429586ab09da0f4c2b08d908a571af402a804f0d5a160c1db42b98c32379a006c01710a6075c7f1884d0c0e172435e8665104e0ae415d8c050db61eec3de800d037a3ffc18a80958a02221a006c82701420034404809509d646247ed881d0e52205215cc2b90d120ad44048fb70db613ac0ef87bb1bca389440e42b980aa013c19883b6856b19ac8048c0483af20fc00b885300aa013c1db83bd0b92075c41684e10662072c4188e350d9a457a0e5c7f3107e20b42e482a90572072c2808c0508d21a3c3e1878b0569075e1988355069e211441387f30c1a075c3c4884b0aaa40a20ebc83122be1eec3dc87c30f2a375c3b8878b0afa))) (q (q (ReplayFast.packedGroup 6 0x2d6447f8b6d02421a4a39dc2df20851c161e885fa8d932d8c282850d16c912b623d8f852236344425984ad07060db225cc10705020ba425c8c9280bf0ba46eb874100be396a25cc73b0d921d0c02fc50100be46ca0e5c5051fd9006600c8a0c80bf04bc37b40198bb21fcc0e589e900be00641748705097225f475390250f7614043a191b3025e04c43a444b98c0e12e23fdc13109be206a25cc6730d1e409434887bb0a02135c3a191b3025e12e437b89751692139430a8f2316d91c165c0897912020ba42898ea7204a1c145b387bb0a022d3423987431e963f448d947f38396017c00c8ac710122b24303866d1296325c34884ef09d635cc79186151579072e2ec89d5003227a402f81cb120a0ba475390250a261eec3dc850116d21d0c6eb8fb51d362dec09791570e931bdc5b941cb8ce6072c27e86070d1e1a443dd874305d2409474d8501097204bc0ba86f7037a39745b141cb8bb22b1c17489010a263a9c8128b670f761ee42808fb50e86375c5bb8e9b22ae04bc37b8b6e80bf072c02f87f30ff60b844be89791f76465441d897b0c3e1d223f9c1cb103a00644738ea70f861e2c4ae82e314ce2c143f18b011cce141c0d485050a022bf48408aff08e63d2c57c47e389ea47123a4d1d50ace185c37485f103aa44fa247c50519850d9e35e8ea28397006427e805f0ce6072c4f482df24aa41cc1b38c7503be0cc40488fb715010b260ef8ffa839713f458189010a2639745b3405f80322ac43a482df14ae21ac27e847706622b1c40486a11d4e1eec3ca857d03be495200cced30592017c00c8b6117062e245658b070c0e19e4174848f0e8e3a6c8e5812f040a072c4bf84e923ae187c3108b870ace2edc30191d521c62d4c1e081c71505072e5b086070cf20ba4247874709e6072a247c7e30d4a1acc6c784e70c3e2e1c8ac8b5283970ba433c8e9b239604bc10281cb09ce2edc5a941cb8c0e37cc3e585010eda3e142688b6b0cba122c9158b52803317640e5805f05923b4c2478ea70f761d0c3f98019157e2d7c4b991cb0c0e46548c4820516ba47ec2b3922b1689006675387bb0e8619b441880191d36472c097820510322edc5a8481985d239b430f8ea70f76181c8ca9129194225ec8ac88868fe71d0c5ad8ac712f23a6c8e58ca1025e08145db86cc80332b2400c894a891f2c0c57d8b0512ba181c1e1c4e92251072e2ec81cb0592017c3f983c309e63a9c3dd87b90e86375c2478abf05d23a6c72d812f0a023e145aa851311f5123e75387bb0e86181c894866d1062138424782e91d36472c097820514fa2edc843448f958a123c55e47f396b62e04563887f05d246543058e6d16fe44a430f84e70ace1ec45a643c396be2b243368ea710621eec5a883af8e863a6c8e5812f040a2eda0e5c05f05922c0c57d8b05103a2ac433c86070d2220c42708af9091e2c0202fc05f03962c1c170897e8397017c3f9805f0e920b241d782e105be25cc4be897905d219e47539195106239b481287bb0f7225c430f85010e86375c27881ca875f1a8c3508b0315f62c144ae884d05c63a9c57c8a670f761f0c85a8f6b0f161af4198885280bf0b241d78b070bb20b7c5418acb05d213cc8e283c3120e323c04890f3012218741e58d551f8a017c84a811719510f0e2f88d97191e0c0440c43af8bb20b2450182df09e63a9c3dd874310fe0ebc43e8abf16be29ec14082e9232a39b48128ac316b90ebe75387bb0cda0b7c35186a110623dac19883af05d240942808a7915022d446fb861d0d7a0f0c5bd4a7985d240942808e6d0c3e3a9c3dd866d10621ee46eb874305be13cc8ca81cb839630ec174828114f22d3c5a591d521aa08145a39021059d072e35e8f230396185c53c43afa0e20ebc52b487f9d4e1eec3a184f310fe2e045638a7f05020ba48ca8e6d204a2dfc561c61f0a0247549128f69040a0aa4167808b1f35280e5818afb156219cc35186a11d4e20c43dd87c315f23dac3c58331091e214e58084bb8d4638fc66988530cba10a43d8448f8d7a072a1d7c0911aa90b2616483af15962c1c4bf82e905c236b21d7c5d9075e0b242478ed3158619cc50182810d223a9c17487bb0e8646cc7e8860716be12ec5b94a039606477c58243af85920ebc3f9c81d21ae0b844be43af85921d2433987f305d21fec170902512e625e41d788310d7a37a44b847f385921d24339868f0f761d9c57d895d15fe3264473474995620b844a542c98bb23b4c50187f316c22e0c5c48acb160e2dd433c860705020ba423484db0f5e37cc3a48dd70e8214142a986b305922df430f8205037a1af42fe861519ad1fce50187f2897712ec8124ac395922b1c83a90de8fe73b4c56186730d1e41b43f982e90ce61a3c3dd87431da646cc6028b5f16ae358c25c8f14980b0a04339868f0f761d0c16482051da620ec6b1861f180a12ec5b9919516e215ce2b38fa889771a3c3dd87670636136c25d857322511fce57d8b050fe62bfa836c7bb0ef21d9c5ad8b6f09b611a418d9129180a0cc44178c7e95873b4c5648ac720ea3c52363c1bd18aa1b1c81d4a0394062b2c5838b7505d20b7c541906d15861f72836d15721fa2df2561cb6108d22e0c35186a10ef23dac198882f0569280e75387bb0f721f0c6eb878b20da280c56182e90ef21a8c3508afb15fe3dac81e84690662) (ReplayFast.packedGroup 6 0x274c16f89ba980b22ec4e989f1214227ba1dac3bb1dbe0ed25f7c92f05c6270a562cac512520b8c4de4bd99ada36fa417c331105d2f5e4c682e3151d2f4635190ce81d332fc7b980e919892d3e0f38b6295f3145484890928f5b495c85c81ef169d021627e9255247a1af40de914d15f21ab404287ac847b08f47cf432981ea35dc012832919e92ede236850d20990dee34185c9000e0dec7724b8fa20a198a5c3c47b0a2e40d25c2cb85170e24b25c6c4d9130d2e1e26e8932970b13ac26f8a12970324dc2758a1696cb0b843fd4a73a3162792443cbd1110d051e0a38a7309a6198410f4a73828e13520a1c28f08fe04540a180f692032d94480499785d227c21f1c3e30a0a2f62480c901132d25165c0894505c229ca5c0c2e305be25aa5bfc28f24012de649382e313752dde168829496eb36bc14a8b7386ae0d147724b718a4611ec7b4905896df19847e74b6d9dca0a525afc68507021cac5af4acd959a13942758ad096cf302c50a84e512592d9627484e713112d8e143829696bf3bec32e8b5da13a33d2566c94d09c6254a53cca79159a13ac4a74a7989d2139c4a64a6794f213a453345158d0a1452563cac7240a288a5adc93909d628625acc4eb209d25ee4bd824296af418c1c380b903f52d56069824496a3187c8e74b4f83ce33da5a6c361069a009a5a4c4fd1a66495424b84791aed2d1e1718dce968b187477847ff95ae13ac4ac464f8c9e1ffc617839f186d2c1e6128c27073a35ea581c4eb09be2b3a580c9131b612bfe30c8e4c95fb24ec17189ce95f7298c171895895f343a43da914c958f13a42708934828b3ecc0a28f1a958b0b8416f89249587001c1c18ee4957f0d2c8f640898112102255ec03d02f50b5627282d49563029c0494a818c363c8a53fc4e1213d29ee49d85d1127129e650784eb125d299e273892c94af0d544be4a078c362fba501cebb062927a62e48c1e8bbb291c2708a288bab175434687f88bab17742ea8a5092fb17240cb417982f227f20accc851a3a0564696487d90fa13842718a0e90fb21f451141a1834242ca4bdd02f048925e6110892492eb02c445249739b3e14b2218c563086125c6306916e9207009400a81f0920313ac5c748ff88e612d2443cbd717c122061be90168a4711ec291487d89c2139c50a486b814642c2434d111201d207623a8662900b2ed440247f38a0245aa31dc0ed001118c618f9060856719b426c85051c71035668b80d501750a2e14582f1056640c225dc507035911f64fc873b139d08ce3088232883f119c20f443b8c12458217cc2e719fd0b56283866505a90626304818885df3ecc2b542d5a3021d7431d86311f790b2617c80ba83ef141c0d940498bb201220b7c47d1f5d012675387c30f161eec3ca816f18fe281c00c866500922a041648b5f1ffe25f417181f70c2a0b52164c66d10622d4430a8de716f61384348877b1ed62dcc19884ba80930064503866d103a01247b282c91d6504861738bba8093281c0b78ea70f76207430a8de7009221ac21d87f312e5012600c881d0c2a379c75387b91bae05bc63f8a0709fe37d42f890090cda0b0c6c48eff06020c2c6b58d971e5e00248b48d2f03aa34440248d4b19da048414f91ab10d20bba40ec16f18fe281c00c887d225220744408c78903b05bc63f887d2252207449584eb13f921f675387bb02de281c351886b02de31fc5038019201217c41b1885290d726fc3a4892a90a707746d2481d98fe21fa366ce6d078a3f5a16ac75d194213945af881d16f507de36691eb16a105be50581f71d4e1eec50380190cca181c0b782d50eb9207635e8ef085ab135c3e086cb0c2e214c40e82d512f63c8c2728b78903b185c26b8f2318f1179e0d4908082df281c30381f71d4e1ee46eb87c10d961eec3ca80190c2e084c429881d02de3e8416a85e712f62de443582851e5e3bc4905890303820c040d48d2285ab084c7d0861722e647dc30f862b0c5a3bb478b8eef079209c416b82d505b521ae1098fa10c2e1a8c5bc8b5d050a3cbc3bd8f6b24160bcc6f08b710662367c1d6416f8032084c503860703ee3a9c3e086cb10d645cc8fb8fef02de187c3548f171cda1b7413882e70a021ca416b82db205e00f4146828f01460aa40a6486b8032281c75388531411207635e8de90c2e3c8c27a881c82df084c30391731fde187c78b8e6d04e20b9c39482db062a00f40b748538f821b2c3dd87950c4234dc8248f16903b084c30b881d1e5e0b9c6c78bbb16ba1bb45a741f7803221ac00c8a071d4e1eec0fb86650c0e1d7443e84d710a62206804908690a7185c7ec885290fb135c8e2486b9102214a0fbc019140e1a848048ea70f76281c00c81f716be1a8c3508f6b171a024443e886b170921f674e81df0e2107de00c8a071d4e1eec3e086cb03ee21ae8fb886a83ef21f413881f690fb1a843368f17036a188421b888683ef1a8410981f71fea077c74e887c90ff19b427c81bd0d7a21fc1b38271036a10dc2a848878d461a845ae887d1f2a3daa43fc2e714f921f65ae884d169d21ae30b821322e643e4315862d1dde43fc05d481d842620748b948539032084c40ec61f226a3cba40dc2e71e61206614285111eaa04f466442cb85c20ba48ab850502620b2c3ee480989da3c8a3f9c43b09ca2d623a4c2e320851a4e28b84ae8243)) (q (ReplayFast.packedGroup 6 0xfcc1ca4253916622c445a88a3115219cc3d441598126245412982fb00a6079c2b08613032e0f0c18b830f0d7a2ddc7218ee122ea38747bd91ff085e48ac1f38db502b10f0e04981970662184c2b08fc1227a3b8413e8e1d23fe038c9158fe30fd2264c48288d1114a23f447d860b05c641ea17dc0930d3a3fca105d22701e1064e0788e01244e15b471140f18bfa17fc03b81d68127172404981930be217bc15081e703d6161c2c282fb05220c2c17f86ad09ae03c410d8d03014a02e431684111126485470e866b063a082c196c737065724ac07d89fe8417241446888a511ce241c07ac60b0e3503c62c381ef03ce1fbc770917504be18ac2d685a90b4a35dc7e380f101ea3b448958fe306561b246ca8d491a3a33ac1058d5685f7064c2f881eb122a0bea0b9c21b1c8605cc0e042fb8b922b1465488b7119e228446088cd0c160f0a12fcee122ea0cb42d241938126097c16086bb0622064c73086990cb2196c32b867f1d220bec70287db04ca16142fe425f860e037c7e0830d04be17c467185ea84bf07ac77991748127097c73185f10bde0a845a781eb03de161c2c2918b0e3e0a4404986bd060239c410d80a5016a02e42088461023a387418e8c1c9ce307bc3f78ee122ea16b42d485a51f8e0cb42928d7701e244b46ca8d691a9222566968ceb112a310a049c6ad062a0ab4721888f1dc245d470e862b0c5a0bec051819901264854738471f83d62d3c48a8317061e094c35e8e430e3e3b8470e831d1179398e16086bb062d097e7e0825f0be20a846d581eb0b0e1614770918b227a09f470e80a3063a047460ec88f1179097e16086bb1cc21a6432c865b0cae097c0f58e04838708840e189bb1d4622da3d9cda51b420e94619426984ba09a418a47ab911e398a2a2c5450f65056648987e902b2229239bca0113fe431450642778e6e307202bc0c704ee1eac02b4d3f9ae2336414f8d3e870f018465e432b9aea0e1c18e802306553ef638f830e9f7743441b44faf85c22eda7cfceab1cde0c427cdceab1cde3b2a1c6cda5188a0e541d0838d1b793e561b28459063e1fa2030c12300c13b761d08edd1b793dfe35e85510a96309c8da8427237a0c52738c0b1063a2292731c0b11a2622944548337114d392674882fb014a485239bcd41072e35120e0c0a503811c7e74890951ce211820e0c0b503811b5622c8e491af509d63eb82851f8d000e063824d04ea1cdc36a871f0005245673185c48b5f10948d843879c5235d41c3831c865716bc1958e23122936ae2f881eb1b56309c05c82b923613c1e7c5832103ce0da2327c30304bd0e6632783989dbf010414c4d798d7a0c1c8dd8c2b884e152a00ec2bb0fae00725aec65d0cb22d72613c0e31e0d308e6138c2b074a0e7c6114c2b98560e846bc4b0797be14345f6439b960e0e6a6c2c3491dbd35fe15d8ee31eca00725ecc72305312dee391913716d30a5c33084988c732f646e18d6b0c7236f2582c3950fd211641fb8ef095932dec4828ac916d23dc4582439b985636141cd8d7e97b7279c0838a368edf2dac4bf8b6116fa241c56581a91fd203ec3b74917922e2f6c0d489a49eef10f45d94f6ba3623cb418b4e9181723a42070c0e108bd35d67148f2c984f361461383a31ae9097e18b825f06253d9e27184dd09d6269a7aecb0b0a062c3a7a7cf4f09d613744b24f4f961a137c4af4e8b9266136c4974c83936e04c45f54c4989be13744c34be1926a137c51c45b18b621a425e2c6710d212c0e1eb83dd190515e60ef857895732c0c4a684dd12a12ace55a8ab7157220fc559482f905e0c6a0f6c1eb0c3a0a5c0f6865f1d1507b60f58c49052e3b8c32f81ec95f3178457c478f978a1e3c26d8be09e932c744188b0e9e7334cc92183611dc50a4e0f58c491eee0a4c1a383591dc90e3e1c783b69b3f079477147eb8fd631240f58d9f1ece34cc1b08ee49e37186414b8c9f06963b926bdc5631aee35ea78ad23d181607949234eed8c32327c8e441c9989207ac0e48f670cbe0a1c6fd812a9dbf16e414a4ed389ea3d72761c1eb06aa367a751c10713893a3e34283831df536be6d78c57069a31e2742cb0908822c72733c5e91b11393673781d51e5d386e27291289bc319bc6a94dbf8cb62dba6d6c65b16de0de47724191823a3a14899406199da04740308191197a31140938d2e971b2e344c24d9f9ff21ff4095865f222116e633085b88863157c21840498d1a012240cc7d7103102be75780ae9af7158c70d47ad98ae1eb25bacc5716e914562f085149693315c5a4493f8c0e24fa6b9c4fd24a9042e2f2810a957f13c485f45638ac62afa635c66518d535b626c90988c8f3bbc76141c789d6071a2d8c6470b61354e27086909a9b00ec6a64d238cba41fa656c47b195901661cd805899eb41bc7a441718c2e47a2069c0d302e13356837917e8fd731243f547fd98921ff2667d06f1e7131e674782989283250417091d89283258416f89408b8b457408d41f98d0a197c63c8ee4838733746678cd519a2304412781c31aa617140fc4cd7a22242da64cc685070211cc77d4c9798163e1a649cc57191f495c5b9829698ff048c6764c798706171a63acc7509d2136c4a84c7595b6137c4a74c378cc23dfc2dc4c2f95be138457745b98b723b925e2c78f178930961748f4e98170d5c67b874e93a7) (ReplayFast.packedGroup 6 0xa7a17dc06104ee00940098d7e853f36941ca8edd188909de03082c105760a7c156800500c2007413b829f05f6010467b835b03d6026c3a78f6f0a4a1b2464289fd137e01ec49542fb800a018400e82c105763fe45a682ac853f00140308277053e007417d832b008233dc3a784970d5213ec3db8b04865b2cfc4908af50a262f72195c00500c209dc14f801d1ff20cac196838b0fd20d34013874f06ba11621a6c00500c209dc14f832d07161fa419583490e9e1162196c00500c209dc14f82bb065a005414b865b0cbe2d5c003432d800a018400e8ff904ee0a7c15d8027063e001c14b42fb800a018413b829f003a0d841a6835b19ee1d3c22c87e91c3a4184684429f858217c41b08587069a35fa13bc06105820aec13b829f0b1e0ab4002827706561cfc14f82770b1e0cac00284950d560bea195c661052d0bee03082c1000a3e1c150c45905410a7e002827700c2007416085f1193e1aac79c427780c200741608005080e0bec13b8011002a07bc2ec84991d6612742428459053e071217dc061003a0b0400285f103de09de67b849880c32f6403041e380922a0c5c18b5312fe199c0d841c388b2308a06ec1c3123e10fc4854061853200148c580dd05f601040f191f104ee385402090d30bb21cac48181f10df63f8c30a876103ae180403081c51bfa1fb20f1c00501ba0bec70a80410c2e07ac7c485d903c63dbc14a800f08b2071439387ec85f703740cb8ff31c2a037606e858705f5037606e800486530754100917485f717c404985ea855b012450642a1993e176414fc7b3188a0e846de4277869a2db212fc4590fd1078e27d83491fb22db20e2c6c90a4a37020e1c43d088a24320accc23003103766ee849881271aec67140619c3a418430140338092241a002c005058e1c8c5ec9137083201948c38b6305820a5c7b28bf9014a028c06c80db01ba00642f885d903f63c4469e8061190e35ac058803280c335146a083931a8d00d607880750df6075c6bd913a802f1bec0784005800a461c00b8035183e17646228d3d005a0184697809305fe0c1c6cb8d6b049e07146ac81d51a96056414f8c7719d905660f189d513ce249c4ec89db067632ba049c035000a005c60f8ff280c3005c01a8005183e17648c38cbd0182228446788cd1192058c0b090ec806b005c00291870be217bc150861317f216540b982991eca00d417f8307052e198432d8289023601840ed882d1ef616b42fc81c280c307b46cd8a06806b005c2f885ef02e600145fc8613230e01847bd803504920a5c32d8289105a046c2fc888f044222da01ac005002e17c45fc8f7b06420a642f781730c260a842e48b63230e09c412e8eff07de38cc14b811b0cb6223c2e3862b0bf20f4c12384c902b202c401a4061800a005c2f88bf90c2617bc2e48b63230e342477084110c3e086c0f68e330236223c46788bb107622e201ac8b3116a229c21f889e802f3404002c0170fae0a1401a809323161a7472691310196403489782ff060e01840cb80051c3a0e2c68483290b65001600b8093006a44c4185918b0d3a39340658285201a0bfc18380610c261ab4897818f0a8a065c0f787e9117a03040028b7f1c663f8c1f7876f1a12187c36481b2800b22f40a68f07239a131c3b785d50b2a0cac65d8cb5180e329465385b7000903061c38c4480c3176472f8d4b188a33b465e8c871ad6365c03080c10d7d024e01a8017050a462c34e80930196223c45e825f1c3a09dc0cb86311a1109de0ef85d904a634bc65e815f190e00f472f838d1df248b404d425f802e0a1401a918b0d3a024c065888f04be39343f48395215a01043948fbb0ac2184c1568277062a002435e86d50d164422156c6130fd2032c44785c10c5609dc18a86bd212a1b542968b7f160109de1ca87e9215a0bd492483f51c663e548e6853f09da02c46d888ab0a1a22b212fc2fd05ae3e9407185a482fb24ac4ff89bf13fa19a41194053a44e17f201ac0170b92014c0f585870b0a024c15d82c10bde05cc01a912f0616063c356854509ae0c741968158806b014c04982c10bde05cc00b80cb057607ac2e4888f006a05620b9ce1d0b5634220acc907120a234445288fb1582182c17184e90d2100d600b809301960b0415d8e4d00a616142c3831d1b5600d2065c2ad0c7500d613b831d058217bc142888f006a032c18a86bd08b2247429289131b2a22546b440cba4920b4c770825f09920fa43aa4035911e344c01a8397114234a468c8157196900d6447817d1822301c6108c19182e039c01a80cb02ae1bba049d131002d014e00b85f1058244c200bc09302b2014c00b81e703d6158430983f30436099c0e085fb1fc63de200bc0930d3a014c15d81df0bb2311465e8061002d014e049815905f6014c0f385610c2616a40b981970c26158477091751c3a47fc21783cb07ce3f8c29387e90d92361a2d4c0df22a1005e46788bb1142230446688c905c2005a1e1c26704350566049869d02b20aec14883c303ce07ac2b08613032e0fcc10d80a5016a099c08e85fb111e387436985a58fd222f21f9c1970c26158415d8ee11c3a47fc9158fe307de0f9c77f87e90d922b242928d691b7618fc6e043c383be176400c8c451a5e32f4030825302be321c01e8e5f07860e343008ef90c2e026a1c6c6570ace3b9c1c643c39c3a))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac16081c102e728342ea8172838b0db41038d08838306b412f41af83b236420d6c005017a0a4407e81a1858217ba0b9c9bf065618444fe4163817a001414881730cae058c66b8f5e82e70b0400280bd052203f42f682bb08e6058c0f4845902e6065600c84990f6e1fa20b9c1e91e6a310490387da82c7434c7af41378bda116409b40fd8ace47f205ec0bd1fc603f460f80fd017a0b0415d80050bde1a1414b828916de16ac1c181730e9a058a0b9c0bd000a0a5c14480fd0d7a0c5473c8163a32e1a4c8cc8d0881fb02f47f180fc826f0e6415640fd858217c405e82bb000a313c14b8f6506c60a2400c80fd037e1d3409b40fd989e1af407e8314826f0d84064ce09112e117205ec01d0582032405e81239dda0d2c1af8ee2817b032400e82c105760a5c7b28c37003202f4180830b0be217646cb8d2f197a31145fd812702c6058446488cf118223343039036817b0aec00282970cb60b04064801d16de0a1c1ea834d02461c9c01f85f10bb2321c6228d6b1a7a352c05e82290f460934743412385820a5c15d8f65003217c42ec8361197a31146ba90951a5e3c443df8d1e81ff0d8415640e784123ce206ec0dd087a111450d40dd948e10fc50a40d38cb607e41c1880311fd032614b828705123d9416082bb000a039c4c080c901a60704714874d232e14040ca8dd3140e086c11089bb139227044e880ff137d034e00282bb05820a5c14480e71302048c7b282870192196c5b7865f003a0c54353858d0b221724393803f0492034c44780dd1179034e08b8d11016a086c06940dda32e223c28088cf118e0374822412385fe39e48cb888f0a02233c45c88bf118e22f407fc673211903261b1801901fa03fc1a683151c521d340ee82b7186632c46d08d8b19be35040648123035d03fe35382a081fb0d8c17f82d103ba344a073c2bb000a0a5c32d82890cc23dbc24b86a901ce0c543a69197032a42ca073c65b0cc239e40d0919681a702c44bc40c18d0a15a436f85d2809f0d8400c403586c20e5a00fcc4519da34bc6438d1f024a392a002c01f000a1c8c0318065058e3d9400881bb01b600ce38e8d610629007e00f802d8582013a00fc005038a00d427f80c10d8e007c1a591f318f1007e00281c5006a030407380d300820da400f8023064600b42b591da805b03042e28ca9038a034c0208005006a0304073836906420c7c19186c7005a00cc3f49095228a36c4883891281cf315c6c240c1806a071400280fd01a60a4400e82bb000a00d427f802d038a055407f80c10c321f1c6bd92490616378c09b8175023a04fc44785251226310c6968cbb17f63652060c0410bb23eec06080e7006503fe27f8f990616382a073cc45197a00ac060804109fe05542438349092e03fc78486590cba11e437881cd20c6046c38a838b19da3a4c582830b1a5d034e00281c5005a00d407380d301fb06f487583711f321ed2073c619223d034e0028d73005a461c2ec8f650182006446488cf1182231c461846708b500d68c58035000a07140308b49005a034c020858921f63e54719811b195222f201ac005038a01845a4802d01a601042c490fb1f2a11641b2801f03d638cc15d88bd02360304447838d036e06ec2ea906b0069034e00281c500c200b460f4061835a0d8c0078c6f1ae640a424b402d805a07142f88587053100b60e285f1005a161c00e835f1e3500b60e285f10b0600145a490fb02aa018400282bb0be22d240e28e330236160c87d84590b0e0554069830b111e00b2069c005057617c45a481c51c66046c2c190fb08b2161c00e8155052e3d9432d802d111e05cc18380d3140d00b606e8c3f19ce34e465b802d01ce03f437886f30e2a1b5c74987211a560c1c6b341739c66046c2f785f10b06223c0db81bb02e641ac41641c5838a065c0029073070e43ac0aa831d00c30184500850714090e365b58acb06ba401218ec1c50bde0e1c0b9831c870f07140028387037a13e435e86c720760aec21382b9204646d422e80d702ee40ec27c81bd0a5e05047bf4387800a116427f81c50c321ab48f99095070e0aec1c64387800a116427f81c50c321ab41c3800508b213fc8f99095071b31e41c985ee870f425408e800508b213fc0e286190d5a0e7c21b85c90616327c2f7857f03ce223c38e83ed010e118470380b9085207ec2e38659099e231446788c71c76230a0e2c5f1000a41cc1c686bd07ce0d841d1804900660e841c38b8916d62df45658b6108ce141c0838ea51c7e18d40e243e7800a41cc1c686bd0be21a9c354839f072a10dc1d083a385763fca1d0c04900662dac5be8acb16c2119c27085070dc10e7e22c8e1d084a102c0438460872f01241c343938d521a9c1e486c10816021c835438d871a3bdc002438d800a41cc2f885d910a50e1e22c883686c31ecc1b0839f074231121b0cc3f074636f21aecb8916a611045be41ad89fa13fc1b14061941a280450281ad13fd00160028b7b00c10d3613481c103f50bee60d8c1284ef2b1489441d397b6233a030c06105820aec13b81d305f6079c156432b93fa26fc506892b09d60a7e171912883a7001403082bb04ee008408d802505820bec0f381d3039a17c42ec829f18de13ec24b865920c60e2c3f483f71bce492477f8d75020b365c0828706853f0184160827705f6079c2ec85f1004a) (q (ReplayFast.packedGroup 6 0x6f427c86bd0a96109c22e80d72299000e00182fd06120c1c00e82bb000a015c04d801f005e00c40148d7b0ac6186415c8aff06be2d3c1448eff04120ffc88f81eb021e1fa40218113016224aa021cf2f028633542598e2b19c23422014c0030136007c018802f00ae0bf4184830705820aec021821d0c3a09ec70585d92462486c6de8d2f1b2e31146438d4b1b6e030c0c08047005209540264043803e026c00280430082303c7dd404380060a5c7b28043050e44e2021c09b003e0a5c00180310cbe3be2018c3f1241d00be1fb907c803f015c0cb809b00ae000c184830705820aec00f8de90bb236946978c45018a011c01780ff060e34bc17e8d97030209ec10e83d5243a010c79f840f190e3a046e1401f8136015c00182fd05820aec002801f0eb23aac395803106c2101400c8f2f0012344403f80bd096500c600f872b00060aec07180c10006026c0638005003e240c15d87590522015c183801d05820324780803105821762018c3d5020a14c465e888f190e00c469741059e7e4882064c0e3072a12cc00c821f084e191a00fc09b00ae000c1848307003a0b0415d8005052e3d945b18289003209a41b080e30086007c060ceb9022d010e1fe83fb1dfd007e14486611eca010c06091c70b9e007a063c3eb07d23bfa05ec36d0d0a16fa04dc0570006007416080050136031c05e8105052207bc0f381eb0412043c06441139a224824259410f863e3b041c441058136015c60f40c98fd205ca05ec0c70136015c00180bd0d56447c0f58c26818f026c02b81968137015c00182fd05820aec00280c70522026c1b190d3008211cc627823508b20b5c0ca409b8006031c0ef805705fa0b0415d809b06c200647978205046a078a063c05700060c1c16082bb000a0a5c7b2865b16de031c1b18f6f01e6176468f8d2f197a1efc62240c78032350c1b040bd9af2116204dc05700060bf416082bb000a038c7e1839500323cbc004825b1a22369c2594057803a0b040028057052206b204cc07b2245015e00e82c102c6048c001830905760c1c14b828704d2197c32d801d02c63d9417e82c1000a2dbc1d585ef0b560e0c1c281f900ae160c01f8eff0bf60f4c26284c909da02c404c894b12ee25741748d2481330374494892705d2364a02bc12b0132010a001c1c1013602f4148801d05820aec002849f00060c2c02b81ef03ce21bc2b182b915fe0824714834d13260e246ba87e90ff231146b58cbd1a9636cc6de802b0826485c02c859b141a27fc45e892b08d63f5202bc0030616026c05e82bb00ae07347f1834c80af0b042ec80030616070404d80bd05220aec0028c0f055a031c6f38de90e56015c1b080411f75015e3a682ff0372127c2a083eb1e1a053402b40c79c5235d41b087e900823b9c18f8e2680af31146b58d971a9636dc6e08ced1a3e031c20d81128007070404d80bd0522007416082bb000a000c0f781e703d6186443785630572082462880570baa04143fc839d0192043c8f78ab10711043e6948cb5024e233a064c86f0baa04143fc83a5021e055c68880c882af175444788ce821f0fd40cb4105980e233c51580fb1279015e6228d6b197a34bc6a5802b024e093402b88c7116e233c450860b02c2386a072c0e51945000e16080030bb2070404d80bd0522077c00e82bb000a303c1568c45197a34bc093825302ae057c68f8c871a2200f472f810505ae1bf40e68c51029605bc2da8cb281cb049c0928c9080070aec05e8e6f0382026c1608005181e039400880230e560da410e85d9055a31146b58cbd1a9634bc1b08395024e3c042ca800281cb0b0400280bd057639bc0e0849f1cf2223c2ec8c451ad632f46a58d2f19da39f40bf810e819332dc6958d671dae346a04dc0bd019207ac0f381ef0382026c00280e5037206fc6278291003a0b04104823b02e6097e3f48ebd06c108ee2a2845d0b1210941ca81728193001404d8c4f06c6070416082bb01fe02f4002809b038203940df902f03720bfc16082bb0a8a1764064874d1a221cac11d80019ad6347c6ac8d97197a0004643410f8dea043a0d0ca0d141227f45058ac52105039604d86bd062a02f40728005052207bc00e81e70412068462785610c26065c7bc8e331cf214746c841a1800a007405e829101ca07bc0f38209034103960b180bd000a026c627836305761af418a8291003a0b0407281e503d2185c79182ad06c208a430b91b50a7e097c6888f551c91097e28e8e1709660db46c842298ace05ba072c0bd000a026c35e8315003a1cac48190331cf2147411485510a92039435584ed0a3e46646e68df90bfd08a628e8c4f06c646d412f83890966145c114425fa36a313c1b186850d2608a60a687aa8413157c0b7420788b200d20f0d0d312060e2409b41ad835a058e16085f0813702f4148801d05820aec0028163013638a415b81c1006a07bc0f385610c263de40b78d90806b0d8c01a409b8582058c05e8291057600140e081e103de07ac2b08613032e3de404d85fb0c0238cc1338fbf1f2a081c0048d111839081e73c8fc9111e25d20f0c36303c2173c42941e18d0a159c3318b5d0bb2116425381e11b6e369483b8dbd06c20f5c5a541c1817a0a4400e82c1000a17c40d6c1ef03ce15842f7816f9a4e05bc0134163800a02f414880fd02c6184c0d6914f038a) (ReplayFast.packedGroup 6 0x78e7ae8b0c83c32fc43068baa820b3ecc082410f83ae043c01340f181e201d40eb8705004d07762aa859e838b10d46c841c3871e100a0e0c06313021d720d6c60f14c506860d086070c1e29d20d0ca710c162cfa0cec03f024506562e6883e82ff23cc58f8b311cee25a20bece7711d105e656f84e715a505ce2eb883112be3f54474416389c22cda015cbbd17ca136c5e44003800600aa0b0c4b91349057e2b3901c82b3199c7f241578a02187c61d41538cb60e045b741438d0a0e045b780fc801f003c55786071559039607282fb181102f62b780bc8007000c30388da826f181c3078946817b075c05e807501e104ae7578fb309a1048e09180a0824f2e8474e8b9e8247025c0518e6a81ff0504279848107a21352069c0d301fe2ff2089c56d021f1dfc05840bd83ae17dc2f980ab017904161e8832e81ff181c3068bb281bb479c12140db81b603745e640e38bae20fa06fc6151df20f0c2fd40dd866e0cec5d840db86720cec5c940d99b8a0d72069c6090c0e2ec2064ccf7192d031e2728b9c81870a14772877f018503163338e208187197c0588ee48183086c02940bd8ada03c4711862e81630f2477c409b879e148203fc33d038d013e09c804e80cb1aa4186817680c7018c30586090c0e2a2a031c063155618445d740638c1a183c547404f85ea0022015c00311bd003e305860f17f9001632d86611d59000e305860f1241000600280030e46019416380db1d3244dc5fc82bb0582000c3918f650be2176403280a301b603640318013014a086c632800300ca028c3918297058e3d9406d80d900c600440198f1106020002002cbd90007462c00780030d8e0012014c29903d22db2002c0290d7600140018ed4805347c4001802918f2008c0028d6500fe35ec01186d5002a003c0018daf000a013c12f802a80ff47c4001802918f200146b285ef009f008c747402980060014014804e80870b7c76c9126801f462c007401f8512045a007c00f0d7a000c0028d070136007c6f481eb0be21764627807e803f026c00786bd0006001468391f100860c4418b81bf03721f24898829516ee198432d865f1a6a12c48df801f1f3e3a441368fab017a0ae40f7903308ba02c205ec6bd1d223e7c4818389037e341c748826d1ff9010e0019131001e1af432791f100060a54144865f0cb6198404d91311f82003c00287591d561af4683831301be06e48bd827d0f9234d413084b1003e3eac02182b903de309c058c1f90bde308c0bc40439ffa010a04dc003053101fe1b19210801f000c0028029001d015e47581a912c1013651185051441011e7758228801f462c00740318b7a24644b7401993722fb45a08b6515ed003e018800f000647c400c836d008e0a6414a865f003e101401e85ef23da3c2c72f861d0c01011e1b684250a523dac23086a70d52035c2054019808e47c40188003000a0e141c1829922620a54144801f1aee17c400c804d06c1013e2f88ff2809b3cb47de40478062003c00185af23e20a6489882950eb20a2400f8405064e35dc2f8804e8063000c0028dbf052900ae2f78046801f462c0018005001e00a635d8ed4801f00a41388003001e00ac14c9131052a077c685804d003e00c40f5817d0bde070a026c1df04e201340f580b102f901361b18136808f1fe46c4402b801e000c002868505320a543308289050e01fa007c4590006003c2f7829922620a54685828900560064023801f1845011e0019131001e342c14c85ef052a0a2401580570031010e76089030711003e0018029181a0a6414a82890086001c00787eb1eea00aa007c2952262116400c8c231dbe003c3934043852a0a6400284730be21fac0f785871eea126c20381f90d52011c77980df062500a6014845900060a64898809b0bde01340f5804313020682058c5ef00ad026e0018295050e0a2432d8661053200a403fc0051df600c41c181ef23e2009a02bc4590735013622c85d906c6077415680dd1b45011e7728289033a034a014c003005238a418791311d2100a622c8003053244c401481eb0032010e06e8d828053000c14a8289053247c401485ef03c200ae6bb914f0d5634ca014c003052a0a248988299000a116401480070706007c6bb815880530a541448299000a11cc2f8858703de35dc24d84070d523b2c7cd80d30e9a0c5a00fcedf0e4d000e00f800309fe007416082bb000a00a43e3830b00560d2c1af8ee506e205d414b83f91a22079c2c3888f041222f40e287e88057186427f8eed052207bc0f381750412344402140298582007c00185d90be2311430a8cbd09fe05546fa92490616365c5fd8d2e803f001400e8003003e00ac0148307057639647199089008e0a440f785890b023e2c10481eb1d823642023cf65052e196c5b78727007e455426581531cd6066c8cb40438bde10c42c540318be2081a015c003003e00bc014801f00060074160800500620a440f781e70b0e16040b78459093e39647ca83650ff20c6418f8cbd1b7a31146d9802b00b100c60028003003e0aec00e8029052e3d9432d8b6f0e4e00fc50386610cbe00c201acc7f188900c618f8613038a076c1c283d309e612b426690a4805f184c87d4029803e0074160800500520a440f781e7041240e2014cbf9003f000c16082bb000a396400f90eb02c600d200fc00308b2))) (q (q (ReplayFast.packedGroup 6 0x2fa4342838103aa159c6ef443d95ea100c5f542a58c2e13cc679809b065a19143848cc304e2187c2808e99244a3da404580f082ff3d940b082b5087a05844fa40af815e058450b40af80321f8c152816102fe21fc62a845b15e9025614280af012a43720bfc01902c20a9430b8f65101205fc21ecc4b126d05fe336817e854b182430290fb0c0a20243508ea70f761d0c0b08af51eca2cfc6418e9a845b139c19e9119106100668c381610d1a006434185d900c60f9411685d7143619b41528a29191e2bf449d84eb10650a962eb84e710660b7c7b289f8845b058400c86830d1a17641168c8f1eca0a92116c16100320f94031866d02c2285c51284e7045a20ca003c381000e03f21f2c9cb0bae273a00cc001088e00621c2cea70f861e2c1c2850720b6330c46f438591aa179c54f401980320f9443e81610cda082421e82df1eca0e121f2c01910fa05844e58209045b0b7c7b289f48033491c0b08063003210f422e822d10fe286a116c16108ba3a9c3dd879500c60f9411684810af90f962738460845b058422e8ea70f761d4c0318209045a0f94240c33d08c321fc51443e587ca10dc875445d9d4e1eec3368a6704121d245f78831125910f64e08789138500660b08019139505e60f98ffc803310f48f88161003211740bc845b94fa0ba422d445da3e210f400c816122520b7c22dc00114fa43ac81d887f05ce109c22b8b3f06ce013c3234447a3e2323c00c4445938220c44e140198d1a3d9400c443f925a3f6c4e0443d82c2018a218c07300ee134a18eceef063910be6158550884b187c8b642b198aa345c87541fd9f3a40c40fe82b0876316441d8858c85633d0c158441b8cca19b43ec441986b20d1c78c440d948e138c50d409b8a4637c4279809b195a3c74106824288070ba48ab4401a3963d3a1ffc9851306372c4c3403f82e200fc38843f987961ec46c892130852111a0e4c1c900010c76323836684a7184c2ed416197f21fbc000834706b23b8a00cc01902c22b141ff80010d3e135c5338b810fa60cc4129811116b508263368ea70d221eec200904322cd05861fc8a67158a307c2e4805f84c244a200cc2a5081a017c14b803118d6464c81687cb0eda058432f8661006231ac8c9902d0f961db435287470d9e439c00c8403063a0ba48e58e9b1be61f64102812f0a02187c26886ab0bf905864b78b25165a3fa447c405f881a0a9414b82870cc2000464b91930062017c333892315ee2f7c5a084b90411017e82587af0f961e2c20c801900be058457488e520b62bca20cc96f11f22cb482d8b3c88270ba43ec44019396184450b42a5881a0a94200440f93ea28c486a8a42854b0a5c20680010cc20a1c64b866d0549103614b8289050e00046fd8bf8880724445dc8c2515c510065338063158a373a1ffc0631b9d058645a816112b50a960318ac516ce20ca11dc9672241006619b8019137226b44ad89a5131e199c1748fca8033439c00c86670f5e1ce411d8ae9176e2bb211dc28105d21fec11d82a48033006457b8bed160e1924174813102b90ff68ba8d09043602e40ec43fb934a2cb41658ae887f300041aa8bf887ef028c8574123852e2d246e340a18e560e8c050803d02450fd64e484e113850fce767840c87e3185c02343ef8fde35dc5fc43ed80ba38c4122403b807638448d743eb8ace3ff21f4c93d143a01ec4e843e7919a110445f43ab878a02ea1d2ca3f146a3cac5234399850a0b749058ff0809337fc3aa8399077201221d1c90f21150e86279813f245d0e7e62b847706ae0d146cf802681c727e44f689f513e6038c4f5439d89c61384542423d807a08f21cdcae507190e5e511884d14290e561c68aee861b0b441ca830d107e42845854395963242844754393978e20c45d4438f8ce63d221c6cadd10622b420cac19513c10e2e3958ff8871330144f94387939e0b7c19d438593da27cc74489ea856b0ad419c8a4c8707278c4ef89e10cde181c6a9436b86d60a5a1b8c35d13021a4438d8329131a266c41f89b686db3a9c89487bb05c20c5c4a6903d12a90d9659d896d08c623da1b0c67305021f121aecb3b162a2cfc41f8b22869b24dc49a892f107e24b21a5d0d913f2279449d8a4d05c20ad4678433b94a2291c6f08a28867318244004337866e26b426e898e866f13ac26f8ba4865f2c644268b0a86571784200432996760b844d9432396520b844d0431f8c16181c4e5431d95d2256c7f488e483ff07fc62887348633345c2a8419593b2277c4eb819513c50c5e56f894f1bca2b82187c65d0bf50c36479903d11d1015e5848b23163a015c8404309a2922fe2180c9d91062275a17dc60d0c0e2b5a168cb1b10622c32163d11116d9056e0ad88ed1616179c59542b791de2c344b285e716690ad63068800855b2a8403d8b9a8543184c0ff83290ac9098613089cf0c22286a104c20917da2d0409889b884db2a1c4188a9284d33a2c26f84e91441005e395801683f307e45488609155d098630586091381097e34284f316e20e04256419d8142067485242539ff23262126c94909ca2aa211dcbd5020e246a0edc2970c2a13fc330865b0cbe0a2406181db011a0f2c050420ba1821d2a06dc0db056902f605e820a846b2a5c5c9807b133908265f98bed17be248c3b98af6840f17f42ff856d07a507e6308860b1765) (ReplayFast.packedGroup 6 0x45f7861710120a94045c28504263d54045920b00460532152c01903d2079418091f7054a0c341708b2311d62c6c722832e861b22a44b0851313210c064cc82e116410bee198923d14cd0a966d6822884bb183400c81df05f6467418087e303d2185c30681df0cda3a9c02287bb0f721e546eb857d067a0a94109812104b90c060ef8afb0cda3edc198833d247a296c171894e85f700640ef87ff14f22ae4203866d1ff50b561e082050c010b3e338883085530cf424842a78bae286a152c6a3062e2ad213dc95305c22ada0f0c60703c109e65d484e5131509760f58c40825713cc09542479ece2e32121c28306f508ee1418dbe828b00440a2409b8c26026a11bc4d9189102c62b680b08217042c7c141e38cee0b520dac6671cf501463038050832b029c440419389d23f520a2c0a9028905ee62b8bca82e310c4154415f8b320eb204dc0b9246900fe1098171007e004400a84070116197c8098f54811748b490383d2803300640b0868d0136000404585c90bae05ec0aa8c931eca43f43898a73145227e452384bb05d228d46ed861f02bd05ee0b085d7230e3d941a580f38c2e19944048a73056a24ec4fc8b65147d03761748d6306c2140423740af843e14b2045c09b1d4e1f043658001230e19b40b080f3015e187c06e8c931eca022c1388f1706ba20ec1c68ae1107e2b5a045c0190c2e026c06e8df11eca000464980af0c3e39b417386dd0a0203cc8c38e9918b6090c0458211054a064c83581b7062a1aa4154817b1076444a0c9c16101c620ec0ca40dd815e187c07980190c2e3a9c3e086cb0002461c33681611eca064c13882791e2e06d406e8015052e0a6432f8eff00a6180431583d309de0dc41ae883b05f506d630f86dd0a023a9c3dd87430cda08142fc827b06e23bd40c541939eca187c36e85011cda185c75387bb0e861ee40b08243040a08342fc827b03263bd40c581b510762b348948de5058a254c3588950836b3a9c3e086cb0c3e17e436e85011dea062c32084370f721dc40b0868d047644a40da8143067211040f141b58bd2484c31788810711064e336830102f7058407140af81e6006430b8001244a02bc153827902f6091c8ea807101160a940c9417ba44a461c0b08001054e09741388f651926185c75387b90ee21f0436587bb0e8619b4102823704f605ec1678f17036a188418683210ace1ba46ff85c70cb60a5a190cea70f821b2c78b86210f72375c33683930c8a2e842018ad4861b1a345598e850642159c7fe830d071d0c864188b12859f19b409a417b89e63c0c0bd42a7a44a185c74c8c5b00ba022c15281d7004e17ec19083271e6e0eda152c0231dc504d65148831143502be00c8617015e32742fe40af82c2006407980af244a461c12e82711eca185c75387bb0e860004102827b026a3fe419684010cda062c0da8ea70f821b2c3dd87790f2a0a9c6f282a502861ba41e083b907fe0f743228377134e43c432884bc854b3a9c3e086cb1e2e1884152864513610a9e894818b1d4e1f0c3c587b90ee21f0436587bb0ef20a9c0a186e906720f04322834c854f3a9c3e086cb1e2e188415286451671062e75387b91bae1eec33290d922520ca40bf918912b2100c4d5417f966a14141b241359d4e1eec3a1827b0f721ce43e086cb0cda1a344c083711e2e06d431286230c4205fc6f2836d05d20a046b18c67059e0a9c0c5806b01d6103c04e8e7f026a12dc28289b107d643c2207c4430892261a0bfc66d036a2604894868d1d0a05fc2b38ffd065e119c0b9417f930219b441882a4815f00647b2922501e6185c75387bb0e8600048c3866d02c21a3474c8243040a075413d817f1ff20cb405744018d46100456643b99d4e1f0c3c587b90ee21eec3bc875322520ee46f283ff07c2269c19189531c8a22ba1dcc33907c20d3615b815b07fd0ce65978323156e3914478432d89de03c41ab924282ff05844c0837101c637941a640f38032185c75387c10d96461c33687e321fa20247b280f30c3e39b4173817f04e23c5c196830190760c02196c66d166a2c8c4b68e7711ed05fe87e86171e461af40008e9918b6090c18a87170bf217dc0dc81bf0a86366c21983b681e7006430b880921fa00048c381610d1a48940bf825d015e03ca168c98d23122c52152cea70f7619b47d88621162637944c5427b8d420bec30391cb0e8903ce00c8617244a1a340b0817f1e4643f47b280f283473a9c3dd87790cda2c648858dc905a103ce1238075230e097413d8279101200040b0868d052e0a64330865b0cbe0a24079830705fa17ec6ff85c70bd2405c77d853d1a2e046c0d1417fa44a43f430b88090002461c74c824303aa02be14b87170cb6197c14485fb1bfe3eb48bb85c70bd20ee204dc01902c202bc341918b0c2e00041528c9321fa3cf43dd87b90ece375c7b289e1144a290c207809b147605fc50b42a58002462c336801902c21a347b282a50fc62e9c3898143065a27d419c843c854b058450b816112023d94000866d1e7a1ee46eb82a50c1227d421ec71b126d0a963468713231617243368a7313f20cb41748c5902bd02be8c380ae82ff3a5415983d7063502be0b08a1702c202bc00c817f1eca000475387c30f161ee46eb87c10d96185c15a89f514860a9421e864508821c24661827120ca0acc35788870486)) (q (ReplayFast.packedGroup 6 0x15a058c0030d423a9c3dd879504ba062c00380030d423f8c00081370092185475387b91bae1eec3bc857101e605e477580b082f319b434691cf0a0a056c30f86b508da1ba48b991d50782075467c8ffd058a258a058cea70f721ce46eb866d0d1a26ac4a880b112ca20ec174828121aa187c1518179133d03ce00386150cda24cc8e785050c3e1ad42fd8f35078203cc67c8621058a25b20c5c0071fc624d2024cea70f761e542788cf304f22afc0478ee50092154c1214049a45601241088fb2811f023c1a98d54826f00040038fe300061a8c30a8ea70f861e2c3dc8dd70f761de43de91f1026e070417182e104ee0a7c2b382a50a0a056c0c5846308da3ba446a42a58ace00043368a6d050a235c82d8a991dd21a14549866308ca064a14fc0071d4e000c35181371fc600048f881c105c60b8413b87b91bae271c8e7850508c6237431088de84ef00047f1866d154629bc142810915363ba446c8e771529070600386151d4e1ee46eb87bb0ef21ef449a81c10ace24cc0ad818b08da3ba449841c18d421ee46eb87bb0ef21e543de80071266070412ec5530cbe090e75885768383473c30f86c10c2a1a340ad818b08ca3ba42dc910c826f47c400080071fc6000c3518ea70f861e2c3dd8795079613c40e082e305c2272412e80490f6211ec30f81f714d6051c09b41c19fc63a9c3e1878b0f761e5449a825d00921ec423d861f03ee24c20c5d1cf0c3e056c2fd8469078225041428f4c8163084c058861500ae3cd4763861f011e40ac833415ba39e10947fb413789e218540e0405784263ccc9038fa11ddd000e02b80010006062c0038ac70796185423a8ee9069e3bd48d6819b12e5000e02b80070c2a3a9c3dd90432252181c121815b148e000c09b817f0fae09da09bcea70f72375c1749157147d000e3038571026e2a9c2828463000509de1098f311f420b9c3668eee82b744a4303815a848744a43038007048609dc13c8a472252181c75387c30f161eec3ca89f904ba011213cc2131e620f7c1d64277800e3a9c3e1878b0f761e54578825d00921ec423d861f03ee2b9a12ec65d0aa6197c6698297066215e2121d1290c0e3a9c3dd9043139d07061fc922b00921ec410c8fb3010641aa0afc65d0ada15bc669815f06a633d20c5cbe109ca414a0b9c2cb13f1056e575895915e2141423188e281172a8c53690d51531015e7f1800680931ec47a5861f17e9011675387bb0e8620ec8e5861f040a3ea2003c571000e0a9c02286170032077c02486a11d3a1a8c2b88001000e022c333866d1d4e37bc3dd87b90f861e543bc8dd70f1615f40a68331054a062c02b840702860bec8c4815a80af199c2b8808b000e012475387bb008a00640ef86a10cda37bc3dc8dd7029a062c35180011d3a0a9416891f70ca2185c0f481e500ae46240b98b0880af3a9c3dc87710ca2253417d805712be3ecc1c0868501b9062e35186a1130e462458740498ae2006402281df000e022c0c5919d046e260433680491d4e185c86c8def0f723edc6eb8331029a101c06382fa831715c415a40458ae2001c1538571000e022c0224057914e25346908982809300640ef91291d3a09e2022c92d16ce27048b8829e800f000402285d70b92022c3468019009207940f480570e26291c1a58243000e3ccc17c8a3480af1a3400085d70d063cf43dd87670e2628a42b38243091605bc51a4049808a175c57e808b16ce18346e740458092022c02b801903be183475387bb0f2a15f419887c30f161ee43b88dd70ef219b40228e9d000205340e084eb189644a4203818b04ba050c19c815b82b60ada12ece2f166623d422081a90a71070675387c30f161ee43b88dd70cda07040a18407031609dc7b3825d220109de2208cc30566141c4cf425d84f60c8c19c8513115d070620380f282fb141c66140578c1a022c00c81df1d4e1eec3ca857d067a1ee46eb866d008a01240a68ea70f861e2c4978c4b00ad053630b82851e66084c09040498032077c306808b1d3a00043368ea7008a1eec3e185530f2a1e2c2be833d029a01240a1817d1ece44a40e0828504ba09dc171838484ef2bf4247893284bb1ee43b8825d05c623645308a9b1c8a2a8a12ec9a7021226820e0c60d1ece09da0bec01903be183475387bb0f2a15f4198808b067a101c0a640498662006448190330d1a2d642f49129128a0a140be83990df600e47af804907c6149464583db1b7105f6277881d0fa61a2a0a6cea70f7619945f781c081e726c44ab89a9080625aa045c0f3054e000407980190cca05340f281e904ba022c0648f6f0fae21b4441880f16ca21d2045c0f30032077c12e8e9d029a19b46f78ea70aa61eec33686bd0cca185c356880909ae022c15282fb23122c340be8b0885f73a9c3dc8dd70aa61a344a6898512be0ba441d8e5b1776187c28681d51ffa260a152c98b23122c4a12ec14d01e618143038809131a19b45d187e3172239dc486414d803205340ef80631d4e1eec3ca857d066248f20a6c0f30cca3a9c3de814d0d4610fc5eb414d8032077c0318a67233903ce346814d0bae1c4c2b3825d0c2e03cc404808a84bb175c49d84eb14e6183457e8cf0829b00640ef860d04ba19cc34787bb0f2a15f4198923d0032077c306825d0ce61a3c3dd87950afa0bec8ce833d0f721dc402285531d3a) (ReplayFast.packedGroup 6 0x20e75387b91bae002c00380830c0e18340fb40838016185c00380191d4e1ee46eb87bb0ece1e540f481e503be000400181550ae237b42be85530ca2053419880f301c608b404180f9110a05141cd8513172d03e63dc8dd70f761de425d815b172903ce34684f319e63ecc045850110d630c436e8e0f077e187c1db85e901e20a242d340e38d1a3a9c3dc8dd70f761de42b88b8b0a4a2ed44028dc1204a187c2f486e9078212f40d182e915b5022e2798f6902e1002e0038019000615c40058089810247c448184f9037a2af40278001000a0bcc158408189f206f455e86bd229a025c11e820e809b393408b80459a4612ca005c0070ae2018c00c81df00063a9c3dd87950afa0cc48398007003247c42b8806303be3a746f685531d4e1eec0018081036e06ec0228767009a08b432586510aae15643ca857d0682002c000857110fa286439d83810d0a41ac0718e4d0b8d0206003801903be15c400180631d4e1eec3ca857d0ece37b42ac85570ca2192c74e8045009a08b41a0800b010204dc53f873b06ba1dec80a8ba28103001c2b880630032077c6f6864b00060114040804c801708b4001800102aa03cc4698a8d14b2216c42e839d1aa60e04342848d01f2002c1728d6301ba11ec08040819d4e1eec3b3822d0ae221f42228209072e1cec071877b202a284a026c001000e00640ef857100c63a7475380030f861e2c5118a29144e283c66183810d0a14045b8804c808b001c00c81df0ae2000c0318ded0c96055404080448107242c25d890881033a9c3dd8767045a15c443e813504120e5c25d8a10808b001c75387c30f16288c5148a1f02fa283a003c003000e0004048861d043a13fc0aa804507663e64356830b1e0645e463d8c291ab602046b740498002012427f87cd132a00a2024c3c9068615b479240458c3a13fc6c489950d59001e0018001000e005e35e81bd1a09001e2b8800309fe000475387bb0f721d0c3bc87710c2a1f340228b751dd20d3c7c08c9324920c2c39f817b218605d4232865d002e1bec097861f0c020f0400386dd0712449c88940078dba39b40038bc105d229ba022c6151d4e1ee46eb87bb0f2a47c400184ff000201243078045009e04440448193014a021c22a808308120fcc11283c9066231c4002808b0ae90226001817f1d4e0f5404482850c1e048419d8a4717a228fa090c60f00020e440908a45107a210451c86210316277a090c60f0cda1dec6a98a3d1d3a188409041118aa648fc6f640898c1e28a45138111212e366419884371c7e0132022c0490112159c0af85670c2a3a9c3dc8dd70f76000c00081f30e760b7c270804513bd07ce0aa89f3097627bc1c08685105a187c36e91cf0a02097c4f8415f93b227b416f804481130124307808904ba3a9c3dd857102be1cec16f84e1148a46541c1415f8c1e19b44fb89f31d3a18846a98121844e3ec2044c60f04ba27644f69195144d012675387c30f160224024408b84320482044c9c31392000400184e10ef6271c0af817e8093185475387c30f161ee439c8dd70f761de43b38571000600040aa826d04ee159c044828f0092298425d8a5d07021a14416861f0dba473c280825f14bd01262b3866d0d1a0a04174883b1ac60124151861f03e63ff40458bc121b50a3e3368a6f097613846a98a6b204e1b0c198870b01d229b413dc47b19a509de13b869f0c0e11f213bc25d139a26ec8ca89bc84db2a5452d8a691ac60ba42828049152509761c389f883ef2b5c5d58b9919fe07dc86a82e70c3e414458a42438c2a0f14214920c841f39cc83441e199ee083a0e0c5f10bd20dfc1db4081849e02020c9d06b032506b61e28eee83430f2c81f41938c2a3ea42fd8217075505fe27f83cb0f620aac0a081470a5505ce30a83cb0f6205cc8358d9082e713fc1e5813b09a502262b886a10342011404441459d4e1eec3dc8dd70ae2078458781371bda084c0a286170241055e87c8eee828b3a9c3dd87950cda185c7b2821320a2077c87c82db1a6e04e48358392826f2eac81e8bc8820319b4079850504d903ce54a8831151100160028f188163344408b828f05b1023e0988cc48113181c0d640499cda055c812400794c23fdc52f40058432333a001c0070d1a15c400186830bae00047f1866d14e624ec3898a470ace139472787bb0e920f94002805702e628fa002c5670c2a13c413c808f07962afc208922124560844013814520d63b3c04440039d4e1eec3ca80030d420974079800301620b8400386a11fc6000409b80490c2a3a9c3dc8dd70f761de4346857103823bac02b817f000a473c282815b0c3e118c23691d503aa3ff447640058c2a3bac02b82e10d423a9c3e1878b0d1a001430f91d503aa3ff4593905b11dd00160008ea70f861bfc3e086cb0cda1b740fb86410a022c9c2998ee90d0a2c6c0c9800502023d4c47741938cc611940c988ee838303cc00180b105c2001c3508fe3000204dc0248ea70f72375c64a805702fe27c48e785050c42118c47a40f380061a8475387bb0f2a097400180b105c2001c3508fe3000204dc02483910d46185475387bb0ef20f54346857101e63bac02b8b2f167609ec43c88770316187c37491d5078207547fe8fcd0645062e75387c10d9639b436e864120ce0bac0c6850f02f3033c70140f39fc632544f98057850a)))) (q (q (ReplayFast.packedGroup 6 0x1e40b1813f0cda05cc3038e77126d05ce3038a3a82c7181c51240798c0e04fc03c8a24827f181c46440798d3e04fc79e87bb0ece12343268078827f181c09f40799c9e1eec3b386070d3e01e41988493027f03ec49b407988ce119472787c30f16181c34f807901f6268c6698f6d135d01e672786070f861e2c3dd870d0d3e18143508f4b235a38fc6aa8cd30a7e04bc03c816b135d04d667982ee824f182c2e8912881471a9c84d8f13062500e634081270072004423f918d01de198c14b8581076900e609391a50d021c943538135007232cc14592190b1500e634d87250d4e04d409f80391c1e028c15e8116827f164c2c683592432027c79d4135824e469434087250d4e04d41dd835906a20ef4213845f013e0a2c6fd8f3b0952387c2c64135824e0eec1a387250d4e1a6c7ac84b30b1a0af47e98d76824f1c943548681024e04d42578f85057e344209ac3810e4a1a9c1be81970ac232e40d741278d361a042538c1f10e2065a087c4b703b103762b29090812b199c30387ae8057077c60f400b90fa00ac005408d8796026a015c02b00833d44000402b8082002e04684d7024e33cc563800b043a012409f802b021e461a020cac7024e002c10e804900821a341e5809b061102360208007185e2b1c09380491a160254563812700160874024808c812b2b1c093804905f2058a046c61f027e00ac06e4041826a21f44138ac68057023404a400b958e21f40fe83f503da0bec0208bc30f1e0aec77e81df0cda00ac7db83310015010656382fb10fa0fd4048861d09ae0f2c09f8d551f8a33cc179842920220c0c9158d9102e6084402082ee85f721f41fa8ac709ae0c041e58fc519e60bcc21480911aaa04fc30e9011060648ac108817300820bec1a1800082e718741e592331f8a02449208df100ca369c0b943038cbe195c2b785f7064a2052179c0911aaa04fc1e5861d0f6248942ff865d0cbe195c10691ad05e60c9474c430190fa0fd40f681fd1786001c3c7416382c62c7a087c10f039e1d820fec1fd07e9024e160809283fb21f40fe812685f73ecc88b8026827f04fc24191ac85f319e435182e90d660ebc3ee4171a03e24742b0922b04320d7c0b842f389fe3f146d384ce85e30d4400042e5a27a25ea168c4fd08ed07de0d481f6858b136475a41cb8cf20ba40e542b7a1d60ac681d84270002013c22b831c855706a4272853a854f12dc29241bb837602ea152c2bb226104de17882bb026d0a8e60f81970082184c0f38ac3008d0a7e5f18a64851f1aec34a428b896212cc23d8e2a833b13f47b78e5720e611e40ce427780820d5437d42439cf20022105c90f0df50686303820a810f021c024414786560002043c4f30c2a0f2c0d082ab028e197429f808681373b8404d8fbe807b0d445fc85611ea218646c88ee11a12029c2278243080a00f480c426d8a0e13842338c351d4a1f743f087670f1639947c8425d86aa1eb2123c56701f1091628b84ed0fc9056e3dd87b90ef2375c0ad4241914213a4460423d885218ba11bc61300a508b6326917c844f18ac8ba422586062d544bd420f8a0a394c65f4209978a417c319904483fb13c442241f79ee6394465f41f389ea0c620e2ca550c162742029c56100a5068e1988d6c8327012448e418b8ac21ec20bfc50702f714d47c78f0e82bf10ac219414d927a0b844fd4145919e292449e905b146d050e3338970826f07f4343828a826b29242708a2a824f049c51184db1471049e26c90cc824319d433b8a328227141c33b901b1e4e37ca06dc8bf067a230206cc0db06c6036422c8da081bf2aa447081a9129102361a9808d1aa9025608986150796004c04680df1aaa326c32e80951c123d2a081c6670c0e040a088c6211fcd040e33d86210a0e3afa06cc0d917ee3ddc5c440c79ece031a080c8a109be2312063c247046e031a07cd06b1f5103ce1a1800a80e301d4038824481c7185482a80e3000903c630a83c906864832071c61506920f2490640dd83ae1ec204ad0c306d1022e27f808d1b3902263898e66810f185470c85fb1df2021c6704083838a17ea024c1a10cba05fa005c61509fe1f9c2a783c90051001e0018571000e3f8c87e80890031001e00385d70002000c34685710e2623345398a471e7a1eec3dc87950ece1dc40058019056a286c20681df009228a40a1857b1a4228d2024c33d091241e2005c68d000e15c438985d71e7a1eec000800309fe1f340058b7502863e041858175025e0e92005c5d7148e1a342b887130ace1a0c0aa8a290bba12ec51a804908fa05fc3bd8a3e800f000c00380190016020c35e84f904824532041c0070032002c0f481e50006020c62b8f0881071a340038019001607a40f280031d4e1ee46eb80830116025440c82851e62187c1f882e70d6d022e0038571056a002c30b8007003207a40f281df000637b42a980dd0116140436e861f0bfa03c411c90f281bb001c00c81df1bda19442a98e9d0cda002c30b80831d4e1ee46eb87bb0ef21d9c0f481e50002000c2b880f3045a038c0ad88850726051406e839481c7220c5868acf01c6049a079c0070032077c6f686510aa63a74336800b0c2e020c75387b91bae1eec3bc81e903ca000400180f302b622341c98add163a0376081838101b903ce4458b1b15b62efc071c3810d0a0376114866101b9) (q (ReplayFast.packedGroup 6 0x36c33388cf0bae3a9c3dd81430eba231c2738085118104067b788c480a3040412080db0072232433380810c0e040c02888c7058242f435d8113118501460408051020700e446486070202090406d8103119d014635e803911920b0404988cb1a02077c02841218072232430380db0207175c89441018002040408182c1119d040e01c829b1191040608080391192040c14d88ce820700e446481030242178c3308081119639a410088be8243040c76481208207036c01c88c90d3638b470988c3118e020408188ca8243036c01c88c90cce178c04081a11195040645084eb02023e0445f40db80722324350800101b6230409388cf02423a9c3dd879502a6228400182e102c5054e6498b7520e60a448ad4127824e22fc06d88c10072232485e88c3012607fc46541278002036c0c288c081b7036c01c88c9024e232c2e58080824f036c0908093119d048601c88c90bae020206dc48700021a8401c88c90242233c09388bf01b60b3c4618ea70f761e5461c88cb02a642aa093c121119e00e44648007024e22dc16f8163854a22ea093c121119e00e4464800700021fdc09388bb05c2228415d80f381e600a2093c121119e00e417788c88243121c3508039119242f435d8e6101260b0446188b9119604842338555226222ec16f82e1050222dc45081b51bee036a01cc03902c6072445b82e3005e228201cc0010072230c09388cf0ce202043328e4f0f7a05f445f8609087623146609141118105f601c81630002186427b8f5106a2070a093c163000217948dc403982c600e476980008073000401c88c102fa22fc27388cf02c202043fb81c903de079c45b8283024e08a4465417d82c6230401c817d0cd23db446284db0eba1eec79e88ce82fb0204305817c82ff07ac60f41638102058c13d817f0cfe097a0bfc8c707ce095c13a88c3001605fc465427b82c632e4000427582c600e601c800084bf177c147425782c6042c0004163919e3cf43dd8163118e233c33281610392079c0f78b49114222dc3fb8e37063222fa0b1c8cf118e002c0b188bf02c202041f386090cda0acc84b8dcf1c72231446585010a0e157c461847b0d0a387c0e481ef200209d412f8ac482fb072445b4163919e002c46380810002058c7a883511186232c79e87c30f163664282827b1189058e46788c70fea1fc41c88163001605f41ea8f5106a2232c4be86710d1e1f0c3c587b91bae376482f90a70a0e37ac3148627089a14d20bec8c7119e058c338817d06623d0412b417d919e22fc463867112fa1a3c3e1878b02fa02020b1c355080e295c4628e3b02c60f9a12bc8c1001638d2100c1ff1186080462788c684030f541f38d7d03fe230c19887d30d5242ea0ffc0810b9615540ff86b90c4208044628407066230f412b8793086e375c5e9854684031374236850d1c7a3c3c3ee87950ef2496449f41ff87aa020446383e703fe23142818e3c83ff101c1988d7c8103020452a90bd146a0b040ff89e5119a171487741ff8102398452a4081a31602040008007149a295c12e866d064e1a3a040c20102aa28a40408a4703fe12ec51a41ff8d1a07fc72c8a29231627940038a4d1e7a1ee46eb8329147e11ec18643298102291c8ab877b05d227e2186c16103d63cf43dd8743139e13cc19a89f922d2184c924830c84031a340ff416b98e605aa06ec20101b907de07d81f68553139c154432589fa0e7a189c4db22950ade315922283b73d940ed40d58d7a0352082c02502090a0e1418dac84ff182432241538506054a0ffc27f119902060ff86c705760c4c52a81ff037a1af442780070002293415b8d0502c20724040431383fe0b0436341ff919a07fc13fca55062609fc514431394aa0c9452a83271baa3a9c51a8a5706250c9e0e489cf02c2079c0f786651276213c3de82bf0632286a13fc66d127603ec2748e771e7a28fc3dd876723420cc413f8325949a0a6e8c5800284ff24ec27481c912fa2bf42d8891d04c107fe53981ff058206bc51441ff853619a485e80010582024c51a85c514a207fc23381070cfa0ca41938a3f1c8a1dd4192829504fe1952194c4670ed61d943c18771094612942808507148e38b46d48cd10b92179450d85970dda2932193d0bd146a1aec7f4893b20220c9c3098a4c864f122c30a8a1a864b0c942a986bb00020b040498299052a2944330865b0aaa1a5c2f28a4c864b1f0c6e88a5486471bb419e90c686433974354872482f33a9c3e086cb0c4239b46cc830320ca41740c68415049e05e209fc7670ef204fa16ac1b105aa071a18ec3471fc10c661ad84fb00190c5e05c83d286271724341918b0baa0a8c2ec430d8fae03fc63c42bf85c60afa184c93f0f2a1e9c3c98dd70c0e18846c78d7d1e1e463c32143038c42174483342ad855a2692180cb2d11f2041c55d42fba316001a179c35505e50be61e183fc8073179401c42f38bc2065a177c2a5000d070e2298e0d00ba070a16bcc7723520c5215fc4eb0c221d2a15ec2f5062905ae77782d681330b8c03d809902d61c3c39842118ace208a0fec3810d0a463464c41af9bba1d3a0b9c33112f9056e234815a82c719c41ad897d1c76400c21b83c11c8101e618f82b50c0e289403c869f1e7a1eec3b38779027e05cc3dd876701221a7c6aa836f09fe33f417987f31e9504fe234882e80f3) (ReplayFast.packedGroup 6 0x406c5544215982a27ca03ec07d004d081e278800282130424001415b9386056c4e4418382c21c646af40cf89c6330c84080cf0306065206ec61301ba08f20dac68919e9000e0168002826f3a847c6848a8007290417d81b500060a944f840038006020451d8a41026e174410a8a20800700040018a3b040e09745104207840e085651d8a4100020584001802f02aa28e451e81e709762be4516420794823a9c3e086cb010228ec0008161036a000c01787ef1e8e188417389f1147207bc384800502ba284a0dac0011482000c51d81c90586081c75387bb005e1fbc0da84ff02ba1f1c3a180030cca097463c800b06160aec0ba812f042a1d7474d8a5f0c162baa10ac2df138d06d651d8a4102c2000c0e482c3040e3a9c3e086cb0f7600bc30981b5063a0974005821505be2a8c5538a87199a2a9210ac66504c21d720dac5610c2606d47df83170135081e2b0861312fa27a40008351068e06d417c82151f7d05e62458f8d21a905c62b086131dc245d40da831d23c23cba0acc61f0c4205c209bca570001000e0168a41040e05e409b8249126602044e3860b231644a40018159047628ec1198000840f081c1348255830a0002103cb85040e09248c58003000244a409b8a3b126602040ac823b0465081e13081798392462c0018a3a826f05e409b800282f302040008a3b026e058472681c9138e182c4998835072219b4332824904aa28f42e88f63040e05e212ac24905e6145451082691f7228b2119c1c9138e182c0b081df0cca08cc1818a131ea228f2124c249147609540168a4084ab095489882bb0005095649982e113e1092612481c904aa250c1708a6c84ab0b7c1718964849324cc87b82e3138d09068e9856723b906ae7a38080819f033c0d5853a847b07548e9423b8c6e18f420d42398ea2069a118c3470ff90776279861d01220f1c1a1840a8387188433a874b0fb2040c7f38ebf0f2e1e9c0c681dd0c8609540e141a388d214140d1831a83f72d8c0fd407580ea01dc77c420d851a170a104cc7514b63f6c4a742078f7a1572100c0a9015a14b20ffc5051c7907f6304883282fb13dc5404007800e05f20bcc00702f1078e003878083b3001c37241c3800e46120d3c0070dd50276003809c832b001c399416f82de157c0f8418b911e00e20b8d1d314a5050e0a1831082bb0f2401e41439c4a050c7974159932e27720abcc550561048625b805510ae048478a8be6824312dc02a885702423c542924121824204c46868c0100aa039c15d830b05fe2d1468782e915ee2ba456c860d1f5d048609880391a1a0b8426f815500aa33ec0d482bb2386245c579846d05d20572073c7ef1ec20d5407381ef03ce0034355910319ee048414882bb0d161584331412184ba3b0c1aa923d080e3d842928be703ce07bc67b873f20660fa463e40db800e0c22036c2851e66084c3e882fd1c4901ae28486270db901a627281a70a1614da033c66d034e142c754400781b6001c727866d01b5001e003806701b60bec44e40678f72375c3dd87790f7a036c332806700da01a400081c902c2077c0f381ef10ce01ac44c87191abe22240d8881101ff0e84043c0ff1aed01be309880880d70a1406d806700d601bc78f8f4d1122032444d406990f61eec04387790e861cb4035806f00d201b40e4918703be219c16f82cd0462194c34f8611098622240468898810f07243a1887b010e048442c408780d601b416f82cd050221ca003d18b01b6001c0438846824301ac0368f20810f072406d80070242219464081610f761de4035806f010e218478f885f02ae217477886bd19f2218a0abc06f00d61eec3bc8f1f10be1d4c6308f8910c5021e3dc8dd70f761d4c043885d18c2202443140878ac2036c0c584f12456187c1338fbf010e423c0b8412181b6001c3dd87530e5a1ef4037806900da182c09081df0462211c17182df1016207c017828510820f847a68829009220e2090c0db000e058442341158c42020207ed2070c2e084c0ab40db805a215200dc01b00460b1c39540c785ee0b2203ecf1d01b501568c591f11ebe2dcc07e807d03ca3dbc08a82130472462c7af8e591dd211cc64b80c700aa0d54198802d0bd21c4c0ca81d90242294c0698a4f029a0562090c007148604846db8c8707b236f208ac07d03ca3d7c1a28e5d0d5611cc64b8357004e3dbc72c8ee9036a04540e185f503c602d405b8fdc83c7195c74b84ab24260df478e897a83873dbc02a8f5f06aa3ba410385e90329045672e86ab068a3ba40da8321075232cc75b811523323a5c2ff407d9ebe0d5c1a2918b23e23b8a02acf5f074e08ec14b8f5f074e08ec72c90ad06ae0d14774918b08e607947b78dfd189e397414a86ab003a009c0e1805500fa3d640da85fb041a08f203ec26300f9070e0fe8263208d06d62fe91250c01068655080071539067e63b819f0a9505f602586e282c711fc5c740ef81de349a0a9cebb0579050e8988fc0824f139428381e30411014e2b0924b00a6484c172412193122e7c56982cb1621044e62b82d08207199c3e7410189ea302c24e40db83ca0922049c2e9210900e602880390126209c46740938126048404040938126231c00584d90201024e7f18039917e036c04080510072232400082c1217a024c5ba88c311963ca446040db80722324040860700a2))) (q (q (ReplayFast.packedGroup 6 0x468c5bc816f087212340968331067e0ccc0ee865100b225f40ec81f50b41017e79e87c30f161f043658001003200bc52b8039019e0202020c02f09ca373a00cc02f05f6010450b84e300be24dc00c89cb00c62d1a00cc06f05f6010400c8029005e0a140f281e91e620b9c67f8a3107e202fa037c2fb0cda010402f8019126e285c4248029005e199475387bb0f7238dc6eb89cb050a07a47988f5505ce1acc741861f00060524664405f805200bc17d805f000601bc92686d080df14042838d151461017e79e87c30f160bec0208a17005e14146618080808300bc17d8f3d0f761f0c3b387790f16010449b861500de000c0d1805e80df0bec0208937005200bc298804880830bec79e87bb008200a4017866523ca272c0008185144a1dec13c80028083010479e405f83e20002020c7b91bae0bec4248029005e020418f8279035a2d440014029808200a40e48b49158a00040c2802f0a622d245b38a570392017a020c02905f627d402082fb126e00bc0008185142e138c33682b50e350106000818505f621240304029805e14c417d800b008201bc424893713ea28943368e4f0f760234040807905be12ec4e58a31027e37dc001802900fa0c2c8614079805e14c40058078811b0bec50b802f0cda393c3e1878b0f821b2c000853101020ad40fe844119860b7c83282b30a02141c4e58a4b000628c400c81e50d0a0e042798f6908f607a409584b5026a3442037c02f0a62002c0e4808d13da26f4037808d005e27b479e87c30f161ee46eb87bb0ef21d9c4108041011e1a8425d89ef01ea00bc79e87c30f161f04365816103ce0944000853113d602042208cc320ca0acc280812713ed0236020808f039200bc04686a105be270c25d89c5021227040408f3d0f861e2c3e086cb02c2079c1288001005e14c42208cc320ca0acc28081dd024f000c7b48af909e604d2084c02f1e7a1f0c3c587b91bae1eec3bc87670392205c07ac6190346060c001408d811a07240178531001609846e7408d8cda07240b08001005e14c4005861906a225f43488ea701020234305856102b6000a047c1c9005e14c4005892f158a2494037c06f01e9010617d815500822b1417081c913e90106017853100160bec02089f50392373c4de806f8c160202020c081005e0bec0378041144a00040b0812703ce287c8c58af8808300bc298800b008201e603c8dce808300bc0378531001603d43048041011d03d68948173109501be017853100160bec0378a4b03ba19b407a406f805e0bec33785d120ba1824305808f00de28940e489c2811f0bec50b81c904c101be33785d10d1e1eec3bc807902aa00bc0008351123a023c001402f80020bec040802f148605840e481ef03ce2724305810900de24d45b38b4680df01bc24f8001010200bc17d8a4303922724305816103ce07bc421883d1692002c5118dcf1e7a0b7c3dd89f30ef20a942b089df15f229147a38d990606425c17382eb05da09cc20a84191e3200240f183791f4604bc23490e082132724305884305f6290c0c28f51001629146e78f47212e0b8c16f82e7086e24d44f980f11e3101be0008081005e0bec52181c91392182c3328a2f1baa1ef403781851ea2002c5228dcf1fb6366416f89350a1a27cc024800280df1ef417d8a43039227240b081ef0cca285415f89351692002c6e782df13e63b6c1428108805f00e400082fb005e072487e8849126e01bc5188dd50f761d9c7f48f15144901be17d81c90cda43f449b8001007201545128e770006185c404402f80020204332806f02e21724341918b0ba23f8c00c81df033a25f415186130ac200bc1988a7b1cea0b5450c419da31617245af80be82e3000404082fb02e2272c18f8ea70f761ef43bc8209126e3ed40de84f9033a40ec51280030a0212fa104c2fb0cca0b8c15f8ca1142e07c60c28a2482e305840f78fe302e206f487290ea82e33a9c3dd87670cda0004769816103ce020401c82612066299c3488bef158a0a9457c86131012000c0b8831b1cee249449689390606425c310822b160617e4644406f800201bc0c2808504c207c43098f8883e30bec4e5893717022d1a037c08100720bec037918b1fc619b472787bb0f721ef43b3877104ae07c41048a2513c23fa42898e45126e08f476d80028413462c332897d005e184c1988a67101238d40018e45041107c617d8665146207c44e2406f80723a9c3dd87b90ece1dc412b806f050e2d3c3dd876701020bec4e58a31063e28947f489371fc6285c2738cc105be27d476d810884af0bec1288a251462462c17d825113c23fa42898e45126e27d400181bd202909460f7816080df3a9c3de82fb0cca01bc51889c51fc607c60178a11057e24c2037c06f03e23f8c00c406f9d4e1ee43b8803904a23914037800284a33a9c3dd876700720ae4130918b13b2275c7f48cc1124e274c0abc15721d50936203800284932e1c001413f89b204fa122c4cf0005048e37b8002814313f409180a1052d0146028892513863fa44e2423d93f2175c4fa41dd839227320d6d0510426185c2ff8fa1035906760de8244805300040ee802880c341cc6b98e57033a01845b9886884770b8c6a8407d8122000430e81dd0a46402c879807c84670edc00040cf99861c2413f842104a2033a0b5c21702d506860d080df049a) (ReplayFast.packedGroup 6 0x82c0298215086a0c3a08ac21705ba0b6c32f91e281df07bc076c17501b706dc0dd40599eae04f403982850a22016479940839fc20672029c14103de08aa00ac0d70c3604cc029801501b5014e06d8451014e035c0be861b21fa1af48fc85610106014c2c88ec50a9236041838292810710b404140e3816e029c056815e81b717bc06d405383d6035a00ac0d721fa05f40298d09248a008c00a823080a7186c6c6805281b705fc06bcfe301a6003438980d7011a43f404080fd02de0874333819d03860534152807501b60cf43f1806881af1c4c069819d001a15543338081022a023403c80d7127e1bb4198923d00d1035e3c987950f1a375c3d382bf1e1e190436d812881ab079c35e81b903f2152a04cc1e71e46184c04c8129050a079c0de814102ee0b7472f8296813302fc91f8098817f1af40dc81528133007415281e70d7a1f347918285008247c400086050072345c06a82d91e5e04bc10c810101ae038c28081fd017e02ec0df831504e20264096813e81c7079c7ad40d783ce07c480340d5803a0a940f386bd0f9a0004142804123e2345c0aa80d50b7600e417f854d03e614040f88c4d01a206cc64681ac81ab00040f38f230d7a050c17a80d51a2e07f467240bf817e03e46468086818f059c063816c81a302fc03d8134818f038c03d80e8803b00b400e80c700d103260658d1101de090a063c02d006a00ee01c80fb025100d601a903a806f1d5c74f82d3055e46fa01ac1bd0d7a00d418a914d21d606f427c817503361af421790fb047e00dc00880d718aa00e4323888f046a07c40764035a29a43ac06b86bd09f206f42178175033643f462a80c71dde000422980d11efa004411a81f1023e062a00ec02d189e13d435e8001231648f462e819f035e00e401d801d111e06fc0dc80c920d61c4c2f48034819306e418382ff037e13d435e8001003a48f41ab83450e9e032478a8ee30cba073413b826f1a2e02ec5ff8602848b140412241259a6233bc0928c46840f081c107822a84a30e44225423d87220dca0a7c4b7029d08d625b8e6a82a312dc0a8400389a2000a115c4d30005085626a8002841f0f2c001420b879e000a09dc13b000508261e8800283fb146400141f98a36000a0f8c517000505260a480028283050400141ef89e6000a0f4c4ef0005079e2768002821711ec00140619692018200dc28900350106052804081bb037415040e78216039a0f1c4db041d0266275809880af1f5c02b41dd855639448d141d782b21aca099c809000504b6096813305c6061e20f803882df07740eb818708ea1d3c0b741dd84aa075a0ecc6e90339075e09484e900d105be0b782550015033608282e90199048602a8121024e01ac7b8806e83a7060466e41c980d20614046400d801a293a0e2c00d042905660068158834300340d041b5801a0fea090c00d0241039e00680e68367003411a41ad801a0ab20d5c00d0601068e006829e833b00345294195801a07120c9c00d07d10536006814c81bf003406f4145801a051206cc00d01b1061e0068336830700340fc40d3801a034a007c00d001d00c60068030830300340e94173801a464a0b8c00d20ad05be006904a82d700345dc4161801a2ba20adc00d165904fe0068b92826b003456c4133801a2a42096c00d173504ae0068bac8253003449e4127801a26d2084c00d129104160068ae281ff003452440fd801a214207cc00d152d03d60068aa881e3003457940e9801a2c5a071c00d14ed033e0068b42819b003459240bf801a299204ec00d12dd023e00689fa811b003450e4087801a2a8203ec00d146d01e600689d080eb00344f3406f801a2692035c00d12b501a60068a2a80cf00345e740638e0204a202fc475000501660eb80fc80a3000c1e883a11aed01261058296808302e40b540298ace01d415b8029017618546f382850d0a0e046938117051500be30a808b01e20012014c56700ea029405a821701f1006657c81cd0a29003600c81c9003200a401785310082003402c8003009220340288ea70f72375c0c1405980b200bc28284d9001a010400c802905863cf415986d103661eec3e18437082e0b9c30f82590ef21e2c7b980cd030234241e08077097a130423881331cfe027441580e3100d0166017877b0051003601482c3005e003479e87bb0f721f0c3b387791bae1e2c02c80030a0a0c6c0748cc51d2a0acc8e78f730da239fc0c3841d07ae0964066882501390166017800d00320584020802900b220340008251050a1c6425d89311a9e24e42b0805f036a0d1c1bc810480bf0b9c0d5405987421fbc043400d8032058401487d700b2000c07f80590006000400c816103ce00a43eb8251008224bc27783550019016601482850002010400c802f0a0a01644978a571d4e1b743de861f1e9a0f046844059803200bc5a48a0f010211041594041808209840208605003200a4017853100a23a9c000818506a20204305856102b6064c001405185e225f2020c02f0cda3fac0208155003200a401782e3102600040c28f5117de0a940ee8e750102019c5bc806b212e3d1c181844905d60652020c66d003200bc0b0804105c6204c4e08f3d0f761f043e187670f321bfc3c5806900be05545f782e300020e4400c81e700520a141288817005e139401c82a500a23fa40d482ab01f6)) (q (ReplayFast.packedGroup 6 0x96003801780e6074a009c007058600040018081007a00e400981ef002e1fbc30985610096036c02891870bb60ec40c8819d0c5e18840924017806a000c01e8007001600ac0068c6b004a005c16f874b0ed201f42838a23091604aa00bc01701e9009600981ef0089004e01e8035002605c46c382bb004a1aac0174025807205c46018d870576439c01d8007058600040018081009e01c401292448077001c005802b00760b7c75f40258072361c15d90e71806001c16180810016000c01580251206086c69d81591aae00ec1118ebe809f1584025810f248a3f8401280c08097158404d85db1b2100f600980350002185427f8fdf007a05c4022c0131b0e0aec017c191005d00f630a8207041e04ec76780b30175004e01a80070586020400580010056140415380130c2a00f4107807118d600e401d918b05be439c75f4013808a0a9c0f7820110d630c400980db017604ec0ba40138102000c13e8435041618e468485e90ace180c10d8013004a0a1c707836b0381011605a8e548077000c07a80f904da021a003c069011e001400180070056013c03e81870251005e28380868017002c0258001002e05ba001c0810056015c046918b00ea19e4001800d03d6051c03b8c1f033a03fc2e4862108821e94174806d011d000e048918b00ea19e402b808d00d20204022800100560cf400180ff003a43f400a824902522d94189808f0eca375c044400380d2015c046833d012202040258441000600e424981e303ba1dac3b3810b02521d7c3c381ef0f42330c1e08244800701a402b808d067a02042208d7d033a02448c580750096000401d808f05d200e4342838100ea19e407d8129058a027c08581ef0a02000a01dc059007502468c5807500ae0234034807d01520034048801d01fe05e409b881b011d02a60348081028e01dc0ce80ff0c4209b401c409180d2119c8c580750cf2015c04680810096011401582a90eca1db46eb87cb0112053404790fd21aa03fa013c2090292009a044cf310426185c17381d680af011402b407385d201d2038c61f0c420762032c9f305c2049a02bc06500da07ac00681df010201c42b3805680e3067440d8e8c80cb01c4032816f231601d4047808100560b84174805a80e304a4032c61d000237dc048808901e601cc0328070813f14d41169164813b43d4041408b80d601bc7b8809c81130c2c38e4077828e005202dc679008e027c3ec40478cf21ebc3ec87410c3e011c8e5404b811a139c0344047840a15ca001d19b000500ae0158080807b083c01e402b80561824046402b8c0e00340f68194805306640a7400f8a02048a003c005009e01e4026800f033a0a94040809f000200a40348129000e19a401540078096182c33a828502de013424f8069025201d43348ca11fb607d475f87d90f9604443ce87a705ce063414e877d082a190c16c8f2f04e604bc1028007034e1d8c3a880470f3e1674235823c808f182c3218273082a19a42aa800d008e3ac40d84047811a094401e8cc5041d00a6026800f0102182c0ce82a5013e19d4000816f093e01a407e812900ea19a46508ebf0fb21e443ce87a705ce0634175872f1e5e08140148273005604442cf85a3082a156c11c823c805717243898197183e1584309833106a2077c16a808c8053182c321822f0b9200ac389400f850a003c2af8d4f1a4e042c02482850c261c0c10c8046801f003c0268c6b050a1a143eb85671a4e198c0858001009244c410c821704520a9401c80c903aa3ff4014805b01fe05bc0948505047600e202dc10901f207dc07a40298d0a0a142b386632192013405f8fe31a2e1284835836b00b600a2024c2850091019e0b9800d0aaa31ac3c8878300d21bb40464055831e4702026c04d0001014e010828d03a2073c90591c0809f01e41718128809b39740f484731cae3d7c7b08055005a462c02686851932432c7fc404d801a199c0b78357068a0cc40c28183033a1c4c634838b23e21e0c5b98ee30f221bec0188049a416470416e40458cd201a2014c4a70465001600286130051001601490fb008a13fc002813d00020d440ae83ee808b43ec029804500d2136c014808101fe02342208076808b00a40738000805300a40ab8059054a013c08e804503de0122022c2a702e200be0c08cea8053055c02284ff0c2a00147ef8139027a00a4142800100823b3c017808b05a602f2014c157054a011427f8615000a04e40148000808b055c02c82a5009a00040278e5901120124033856701920112033c00d033a02340548a2300ce11040ff4045850a055c2b386850cc60e047b28e4d008902a6006819d0e261554191408980b2055c15280011cb2013c3eb800d0d5607bc0348f6503be1cac08b808d01121c4c76640898d0a09041c0828b20d501360448e590d0a055c2b382a501b20e040b186851df6013c0268e248107020c2a5409f8c420672024c141050a012416e4083885e3c1203bc505215205ec19880830001014e0a08052800b01dc0ba8fdf0d5a001405b9031022a0834029815505860c14781830b05b202c4330865b0cbe038c2fd862b086a080c25a817119b235746b88d0d1a7e03ac127875a800b0f34211842b02ea0c1400290a30d8a08ca03bc1151fbe03b2029c1ef01de01dc04f80a9015602b402990fb1e8903be0f7811501de) (ReplayFast.packedGroup 6 0x2d2316000c0008185009a002c8f8868b002e00140038015004a00fc00182852222013434581e503c1001e006800f00060004026800b0d16005c002816f23e2001c89880111f2609340b880130eee002409791f500f900260018001001601343458017000a001c0098dd721ce3e9c0044013800601343c281448023014c02f8e1e801f004414b400d8016000c00080e701ae0004001804d00161a2c00b80050062039c0c28173001a199c01c801d0026003c07f4011800600040c28017009a002c3458005050a0a1c8f88b730cc2325c01c801d00262da401c801d000640cc008824c800b000c0738185000a324c1928b750522028200bc003009a002c8f8800101ce00e4010838b1ff2006c38985e9002e13f40898d4d0322039418591f8802f000c000818501ce0e2c069800d001606742aa8ff903be1c4c2bb879b0f1617a48f880210202006c026803902de005c00e80c500ca0b8482d815a802f032c30b8f31042608941f680e48017000c00081850ace005c8fb801900160a149168f65240e084c7aa911103ca009c02480232489002e00c80170006002c000802508f2007a012c03900060614073800d0cce034c00e816f009a046c01280290066048c097814b07ee00ac17091890f5e1e1c3a08e9b005d00ce01c801d02de000c0268501186200ac17091890f5e1e1c928802f82c2416c078402b8072000c02681ab01d207144f980cf0882331a014c003009a046c01c8171054e054409081ab038a332a012c003009a046c01c818506ea38a48bd80e1024604840b881ab01d227cc67480ce803f006400b861700060004073804d05123fe400d801f18ee0c2c07b86ad031e053c0f4401f8006006400b801f1ff20a2401186170ace00040c2804d0d5207a40128fc123aa18043159244804b0b5c18a802901ed007e24b80028033005c8fb80030002061402c8060802f000c000818523e2005c0028060802f000c026800101ce0e2c08d91f10016061401c8017003e16ec00c802500d601bc09381070a0e314a012c0250006002c8f8801f00320004073838b002e06142dd8039035200ac02f81e9092d00ae001804d02e231b463e8055225d009600580fe803f005c001800101ce06140b9800b007200c400e80ff00060004073800d0cce00e4007c1a902de000c02687af0f96375c387878b02d2416c097815b036a05840079040803b000c026808b024d006614280410ace0134153886b06ea02bc10f81e900be41ac216824b0c06085435380a304fa00dc18a40178006005c000401380060004073818502e6004a00bc1850325004e0018001030a01340d6816f01ce003401c801300f61d24095878720b5004e00180390002061402681ad01a2041c073800d0cce03d406f81a120b6059403140118006013408d8171054e05446298c63026206aa005c007000602140b7800109ea1af400e80e7001a199c0c2804d0fc6060c018812900161f2c38780c7034a020c04e8a028017000c00087e3000e0214073800d0cce04a41c584f500be03547c3814b066208541e08003090e01e40e381c8800f000c04280010fae0404010800701320864024400780061f5c08081e500d9000e8c580750102001c1618003002200c40058013001a02543a081030fba31ac00b819d00560ba404980472396187c10285670c060f04635800d0022000c03c8069025201fc0464013802e067400382c30002020400985e10032187c06e8c1f22ea065c2e08fc10db218e200cc00700320ba400182c3002e067401c80010026439c0088031001600ac04987d90fbe19a439e8c2502d5006600180070586005c0ce80390002004c0088031005601ac082841f02c1005e04086210049004e00c82528023004400382c30002000c040918b002e187c310819d07021a14019882d00261a9c7cf829880270004008918b002e187c0408621033a00cc009803d03f5005e03a8679003d004e8c5802f002e004a019c567234d005e8c580070102002c001802b00f201a403a82df0cd219e417480430f5e016c00f812f0e8218841d191cb033a1aac1084013802602e405a80a50006462c8f88011093e001c040800b0056076c14b865f0512045c019801704ca096c1b3845f00f201a407f8075011a0b7c33482e9008611040c481cb19b61be46554033a31600be30f862d033a009633a801f800e002c001802b00f201a403a82df0cd2104a00bc0070016000c8ba8ffd033a1c4c03382df00f1004e05a8003231647c400880070586340c00b8297003e004a00bc26b017202d4052829118a2159c12386851c8e180a009c01100020a5c33086e70219004600382c3002602d401c918b005e047400b8011053200947cb82ff111e01740194025802602d48c58024802f000c00980ab016a029405c918b023a00bc00382c3006a030c04b8017000637e47cb822100f100d68c58297005f004c05a80a5006a001c1618003010200e43ea811d111e0694654830b05fe30b477b81a3019a0ba409a82df0cd206240784013806a000c00980a7016e00bc635803900761cac3ea8119111e06948c58003000e0b0c005802b1d22074c0d182e905be058480d80f0807b462c62f403b8076004a017c013000e0b0c001802f1f7e00ee00382c3230e3a4405b8025823a0092017c227046d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26869 : (runProg 6 (evenMask 217) (s26869,get4 s26869 0) p26869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h74 h76 h84 h90 h94 h96 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26869 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4026 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z968 u84 84),(R (R Z5129 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1969,Z6281,Z1969,Z1969⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨Z270,(R Z4504 u120 120),Z270,Z270⟩,⟨(R u57 Z1248 57),(R Z5255 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R (R Z7018 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3047 121)⟩,⟨⟨Z493,(R Z4843 u76 76),Z493,Z493⟩,⟨(R u96 Z1639 96),Z5525,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2401,Z7320,Z2401,Z2401⟩,Z3439⟩,⟨⟨(R u7 Z713 7),Z5002,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1799,(R Z5695 u120 120),Z1799,Z1799⟩,⟨Z2596,(R Z7754 u28 28),Z2596,Z2596⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4136 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R (R Z5149 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R (R Z6835 u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 Z2830 63)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1362 u28 28),Z5283,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2207,(R (R (R Z7078 u44 44) u74 74) u108 108),Z2207,Z2207⟩,(R u62 Z3192 62)⟩,⟨⟨Z547,(R (R Z4891 u76 76) u120 120),Z547,Z547⟩,⟨(R u65 Z1692 65),Z5546,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2438,(R (R (R Z7449 u28 28) u44 44) u108 108),Z2438,Z2438⟩,Z3505⟩,⟨⟨(R u71 Z751 71),Z5022,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,Z5727,Z1831,Z1831⟩,⟨Z2637,(R (R Z7808 u44 44) u108 108),Z2637,Z2637⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4163 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,(R (R Z5170 u20 20) u84 84),Z1121,Z1121⟩,⟨Z2044,Z6876,Z2044,Z2044⟩,(R Z2899 u64 64)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5445,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R Z2319 u61 61),Z7176,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3319⟩,⟨⟨Z635,Z4927,Z635,Z635⟩,⟨Z1732,Z5575,Z1732,Z1732⟩,⟨Z2489,(R (R Z7608 u44 44) u108 108),Z2489,Z2489⟩,Z3589⟩,⟨⟨(R Z806 u76 76),(R (R Z5062 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1871,(R Z5765 u120 120),Z1871,Z1871⟩,⟨Z2662,(R (R Z7849 u44 44) u108 108),Z2662,Z2662⟩,Z3862⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4223,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1165 71),Z5215,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2081 u120 120),(R (R Z6928 u44 44) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z369 71),(R Z4782 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u62 Z1510 62),(R Z5470 u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2360 62),Z7273,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3378⟩,⟨⟨Z664,Z4969,Z664,Z664⟩,⟨Z1758,Z5670,Z1758,Z1758⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7708 u44 44) u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3677⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5096 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1948,Z5817,Z1948,Z1948⟩,Z2695,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4050 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1046 u53 53),(R (R Z5133 u20 20) u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1974,(R Z6746 u74 74),Z1974,Z1974⟩,(R u62 Z2786 62)⟩,⟨⟨Z289,(R Z4543 u120 120),Z289,Z289⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5261,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2145,(R (R Z7033 u44 44) u108 108),Z2145,Z2145⟩,(R u121 Z3060 121)⟩,⟨⟨Z509,(R Z4850 u76 76),Z509,Z509⟩,⟨(R u96 Z1650 96),Z5532,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u63 Z2409 63),(R Z7355 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3446⟩,⟨⟨(R u7 Z722 7),Z5006,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1814,(R Z5705 u120 120),Z1814,Z1814⟩,⟨Z2605,(R (R (R Z7764 u28 28) u44 44) u108 108),Z2605,Z2605⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4147 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u63 Z2843 63)⟩,⟨⟨(R u71 Z324 71),(R Z4741 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1366 u28 28),Z5296,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2228,(R (R (R (R Z7133 u28 28) u44 44) u74 74) u108 108),Z2228,Z2228⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4907 u20 20) u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1700 65),Z5552,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2450 u127 127),(R (R Z7470 u44 44) u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3522⟩,⟨⟨Z771,Z5031,Z771,Z771⟩,⟨Z1847,Z5733,Z1847,Z1847⟩,⟨Z2644,(R (R Z7819 u44 44) u108 108),Z2644,Z2644⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4168 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5176 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2050,(R Z6889 u74 74),Z2050,Z2050⟩,(R u57 Z2936 57)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1469 u61 61),(R Z5451 u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2330,(R (R Z7198 u44 44) u108 108),Z2330,Z2330⟩,Z3333⟩,⟨⟨Z644,Z4935,Z644,Z644⟩,⟨Z1743,Z5655,Z1743,Z1743⟩,⟨(R Z2502 u108 108),(R (R Z7627 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3602⟩,⟨⟨(R u1 Z825 1),(R (R Z5066 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u117 Z1903 117),(R Z5771 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2666,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4323,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),Z5225,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z6939,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u1 Z392 1),(R Z4815 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u63 Z1566 63),Z5479,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2367 62),Z7284,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3388⟩,⟨⟨Z676,Z4973,Z676,Z676⟩,⟨Z1762,(R Z5677 u120 120),Z1762,Z1762⟩,⟨(R u121 Z2547 121),(R (R Z7727 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3710⟩,⟨⟨(R u90 Z907 90),(R (R Z5103 u20 20) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1952,Z5823,Z1952,Z1952⟩,(R (R Z2714 u84 84) u120 120),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4111 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),(R (R Z5139 u20 20) u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1981 7),(R (R Z6760 u44 44) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 Z2792 62)⟩,⟨⟨Z293,(R Z4579 u120 120),Z293,Z293⟩,⟨(R u90 Z1316 90),Z5266,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2161,(R Z7051 u74 74),Z2161,Z2161⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z518,(R Z4866 u76 76),Z518,Z518⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5536,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u63 Z2418 63),Z7370,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3469⟩,⟨⟨(R u71 Z736 71),Z5012,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1818,(R Z5714 u120 120),Z1818,Z1818⟩,⟨(R Z2611 u122 122),(R (R Z7778 u44 44) u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4154 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1101,(R (R Z5159 u20 20) u84 84),Z1101,Z1101⟩,⟨(R u71 Z2021 71),Z6858,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2879⟩,⟨⟨(R u71 Z328 71),(R Z4745 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1388,Z5419,Z1388,Z1388⟩,⟨(R Z2239 u108 108),(R (R (R Z7148 u44 44) u74 74) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z609,(R (R Z4912 u20 20) u84 84),Z609,Z609⟩,⟨Z1712,Z5560,Z1712,Z1712⟩,⟨Z2454,(R (R Z7485 u44 44) u108 108),Z2454,Z2454⟩,Z3533⟩,⟨⟨(R Z782 u32 32),Z5037,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1860,Z5741,Z1860,Z1860⟩,⟨Z2648,(R (R Z7827 u44 44) u108 108),Z2648,Z2648⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4181 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2061,(R (R Z6913 u44 44) u108 108),Z2061,Z2061⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z361 71),(R Z4772 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1485,Z5457,Z1485,Z1485⟩,⟨(R Z2344 u125 125),(R (R Z7223 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3341⟩,⟨⟨Z650,Z4958,Z650,Z650⟩,⟨Z1750,(R Z5660 u120 120),Z1750,Z1750⟩,⟨(R Z2506 u108 108),(R (R (R Z7648 u28 28) u44 44) u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3613⟩,⟨⟨(R u65 Z845 65),(R (R Z5071 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1914 117),Z5790,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2671,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4358 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,Z5229,Z1182,Z1182⟩,⟨(R u57 Z2102 57),(R (R Z6978 u44 44) u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z428 65),(R Z4819 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1580 96),(R Z5491 u120 120),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 Z2382 126),Z7294,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3415⟩,⟨⟨Z693,Z4991,Z693,Z693⟩,⟨Z1771,Z5682,Z1771,Z1771⟩,⟨Z2560,(R Z7738 u28 28),Z2560,Z2560⟩,Z3716⟩,⟨⟨(R Z913 u84 84),(R (R Z5107 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1956,(R Z5840 u120 120),Z1956,Z1956⟩,(R (R Z2718 u84 84) u120 120),(R (R (R Z3977 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4130 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),(R (R Z5143 u20 20) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1990 7),(R (R Z6789 u44 44) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z2815 126)⟩,⟨⟨Z297,(R Z4639 u120 120),Z297,Z297⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5277,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z7064 u44 44) u74 74) u108 108),(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R Z541 u76 76),(R Z4876 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1659,Z5542,Z1659,Z1659⟩,⟨Z2429,(R (R Z7379 u44 44) u108 108),Z2429,Z2429⟩,Z3489⟩,⟨⟨(R u71 Z745 71),Z5016,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1824,(R Z5722 u120 120),Z1824,Z1824⟩,⟨Z2632,Z7798,Z2632,Z2632⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4159 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R (R Z5165 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2032,(R (R Z6865 u44 44) u108 108),Z2032,Z2032⟩,Z2888⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1393,Z5425,Z1393,Z1393⟩,⟨Z2299,(R Z7165 u74 74),Z2299,Z2299⟩,(R u126 Z3302 126)⟩,⟨⟨Z628,(R (R Z4916 u20 20) u84 84),Z628,Z628⟩,⟨Z1724,Z5567,Z1724,Z1724⟩,⟨(R Z2478 u64 64),(R (R Z7557 u44 44) u108 108),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3572⟩,⟨⟨(R u96 Z794 96),Z5045,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1867,Z5759,Z1867,Z1867⟩,⟨Z2657,Z7840,Z2657,Z2657⟩,Z3858⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4195,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1149 7),Z5211,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u120 120),Z6920,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z365 71),(R Z4777 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5462,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2351 62),(R Z7254 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3357⟩,⟨⟨Z654,(R Z4963 u120 120),Z654,Z654⟩,⟨Z1754,Z5665,Z1754,Z1754⟩,⟨(R u57 Z2516 57),(R (R Z7683 u44 44) u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3649⟩,⟨⟨(R u65 Z853 65),(R (R Z5092 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,Z5797,Z1928,Z1928⟩,Z2678,Z3880⟩⟩,⟨⟨⟨Z247,Z4395,Z247,Z247⟩,⟨(R u96 Z1210 96),Z5247,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2119 121),(R Z6996 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z444,(R Z4824 u76 76),Z444,Z444⟩,⟨(R u96 Z1585 96),Z5521,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 Z2390 126),(R (R Z7303 u44 44) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3425⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4996,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1793,Z5688,Z1793,Z1793⟩,⟨Z2584,(R Z7746 u28 28),Z2584,Z2584⟩,Z3735⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5112 u20 20) u84 84) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1963,(R Z5854 u120 120),Z1963,Z1963⟩,(R u117 Z2761 117),(R Z4006 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4030 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z969,(R (R Z5130 u20 20) u84 84),Z969,Z969⟩,⟨Z1971,(R (R Z6689 u44 44) u108 108),Z1971,Z1971⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨Z286,Z4524,Z286,Z286⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5256,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2128 121),(R (R Z7023 u44 44) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3048 121)⟩,⟨⟨Z496,(R Z4844 u76 76),Z496,Z496⟩,⟨(R u96 Z1640 96),Z5526,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2402,Z7325,Z2402,Z2402⟩,Z3441⟩,⟨⟨(R u7 Z714 7),Z5003,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1805,Z5696,Z1805,Z1805⟩,⟨Z2598,(R (R (R Z7759 u28 28) u44 44) u108 108),Z2598,Z2598⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4142 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1081,(R (R Z5150 u20 20) u84 84),Z1081,Z1081⟩,⟨(R u71 Z2007 71),(R Z6840 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u63 Z2833 63)⟩,⟨⟨(R u71 Z320 71),(R Z4736 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),Z5285,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2212 u44 44),(R Z7080 u74 74),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u62 Z3193 62)⟩,⟨⟨Z548,(R Z4892 u76 76),Z548,Z548⟩,⟨(R u65 Z1694 65),(R Z5548 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2440,(R Z7451 u28 28),Z2440,Z2440⟩,Z3517⟩,⟨⟨Z754,Z5023,Z754,Z754⟩,⟨Z1834,(R Z5729 u120 120),Z1834,Z1834⟩,⟨Z2638,Z7810,Z2638,Z2638⟩,Z3823⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4164 u20 20) u84 84),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1124 u94 94),(R (R Z5172 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2046,(R (R Z6878 u44 44) u108 108),Z2046,Z2046⟩,(R Z2900 u64 64)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1447,Z5446,Z1447,Z1447⟩,⟨(R Z2320 u61 61),Z7181,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3323⟩,⟨⟨Z637,Z4929,Z637,Z637⟩,⟨Z1739,(R Z5584 u120 120),Z1739,Z1739⟩,⟨Z2495,Z7613,Z2495,Z2495⟩,Z3591⟩,⟨⟨(R u1 Z814 1),(R (R Z5063 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,Z5766,Z1899,Z1899⟩,⟨Z2663,(R (R Z7851 u44 44) u108 108),Z2663,Z2663⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4227,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R Z5219 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u120 120),Z6929,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z370 71),(R (R Z4810 u76 76) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1520 62),Z5471,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2362 62),(R (R Z7274 u44 44) u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3382⟩,⟨⟨Z665,Z4970,Z665,Z665⟩,⟨Z1759,Z5672,Z1759,Z1759⟩,⟨(R u121 Z2541 121),Z7713,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5097 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1949,Z5818,Z1949,Z1949⟩,Z2700,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4051 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1049 u53 53),(R (R (R Z5135 u20 20) u84 84) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1975,Z6748,Z1975,Z1975⟩,(R u62 Z2787 62)⟩,⟨⟨Z290,Z4560,Z290,Z290⟩,⟨(R u121 Z1274 121),Z5262,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2157 u44 44),Z7034,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R Z3069 u127 127)⟩,⟨⟨Z512,(R Z4852 u76 76),Z512,Z512⟩,⟨(R u96 Z1651 96),Z5533,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u63 Z2411 63),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3447⟩,⟨⟨(R u7 Z723 7),Z5007,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1815,Z5709,Z1815,Z1815⟩,⟨(R Z2607 u122 122),(R (R Z7772 u44 44) u108 108),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4149 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1090,(R (R Z5155 u20 20) u84 84),Z1090,Z1090⟩,⟨(R u71 Z2016 71),(R Z6846 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z325 71),(R Z4742 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1369,(R Z5300 u120 120),Z1369,Z1369⟩,⟨(R Z2236 u108 108),(R Z7140 u74 74),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4909 u20 20) u84 84),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1701 65),(R Z5556 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2451 u127 127),(R (R Z7479 u44 44) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3524⟩,⟨⟨Z776,(R Z5033 u120 120),Z776,Z776⟩,⟨Z1850,(R Z5735 u120 120),Z1850,Z1850⟩,⟨Z2645,Z7820,Z2645,Z2645⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4170 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5178 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,(R Z6892 u74 74),Z2052,Z2052⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1470 u61 61),Z5452,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2334,Z7199,Z2334,Z2334⟩,Z3335⟩,⟨⟨Z646,Z4954,Z646,Z646⟩,⟨Z1744,Z5656,Z1744,Z1744⟩,⟨(R Z2503 u108 108),(R (R Z7628 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3603⟩,⟨⟨(R u1 Z827 1),(R (R Z5067 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u117 Z1905 117),Z5772,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2667,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4324,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),Z5226,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2091 57),(R (R Z6942 u44 44) u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3018⟩,⟨⟨(R u1 Z398 1),(R Z4816 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 Z1571 63),(R Z5485 u120 120),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u62 Z2368 62),(R (R Z7287 u44 44) u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3390⟩,⟨⟨Z677,Z4974,Z677,Z677⟩,⟨Z1763,Z5678,Z1763,Z1763⟩,⟨(R u121 Z2548 121),(R (R Z7728 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3712⟩,⟨⟨(R u90 Z908 90),(R (R Z5104 u20 20) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1953,(R Z5825 u120 120),Z1953,Z1953⟩,(R (R Z2715 u84 84) u120 120),(R Z3963 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4121 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1058 117),(R (R Z5140 u20 20) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1984 7),Z6762,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨Z294,Z4590,Z294,Z294⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5269,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2162 u44 44),(R Z7055 u74 74),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨Z519,(R Z4868 u76 76),Z519,Z519⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5537,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u63 Z2420 63),(R (R Z7373 u44 44) u108 108),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3470⟩,⟨⟨(R u71 Z739 71),Z5013,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1819,Z5715,Z1819,Z1819⟩,⟨(R Z2612 u122 122),(R (R Z7787 u44 44) u108 108),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4156 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1102,(R (R Z5160 u20 20) u84 84),Z1102,Z1102⟩,⟨(R u71 Z2022 71),(R (R Z6859 u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2881⟩,⟨⟨(R u71 Z329 71),(R (R Z4748 u76 76) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1390,Z5420,Z1390,Z1390⟩,⟨(R Z2240 u108 108),(R Z7153 u74 74),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z620,(R (R Z4913 u20 20) u84 84),Z620,Z620⟩,⟨Z1717,Z5561,Z1717,Z1717⟩,⟨Z2463,(R (R Z7508 u44 44) u108 108),Z2463,Z2463⟩,Z3545⟩,⟨⟨(R Z783 u32 32),(R Z5039 u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1863,(R Z5750 u120 120),Z1863,Z1863⟩,⟨Z2651,(R (R Z7828 u44 44) u108 108),Z2651,Z2651⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4182 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5185 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2067,Z6914,Z2067,Z2067⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z362 71),(R Z4773 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1487,Z5458,Z1487,Z1487⟩,⟨(R Z2345 u125 125),Z7225,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3351⟩,⟨⟨Z651,Z4959,Z651,Z651⟩,⟨Z1751,Z5661,Z1751,Z1751⟩,⟨Z2507,Z7667,Z2507,Z2507⟩,Z3620⟩,⟨⟨(R u65 Z847 65),(R (R Z5088 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1919,Z5791,Z1919,Z1919⟩,Z2672,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4359 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1198,Z5230,Z1198,Z1198⟩,⟨(R u121 Z2112 121),(R (R Z6988 u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z430 65),(R Z4820 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1581 96),Z5492,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u126 Z2384 126),Z7295,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3417⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4992,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1787,(R Z5684 u120 120),Z1787,Z1787⟩,⟨Z2566,(R Z7742 u28 28),Z2566,Z2566⟩,Z3719⟩,⟨⟨Z917,(R (R Z5108 u20 20) u84 84),Z917,Z917⟩,⟨Z1957,Z5841,Z1957,Z1957⟩,(R u117 Z2746 117),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4132 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1070,Z1070⟩,⟨(R u7 Z1992 7),Z6791,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z2816 126)⟩,⟨⟨Z298,(R Z4663 u120 120),Z298,Z298⟩,⟨Z1341,Z5278,Z1341,Z1341⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z7070 u74 74),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨(R Z543 u76 76),(R Z4881 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u1 Z1663 1),Z5543,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2431,(R (R Z7388 u44 44) u108 108),Z2431,Z2431⟩,Z3498⟩,⟨⟨(R u71 Z746 71),(R Z5018 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,Z5723,Z1825,Z1825⟩,⟨Z2633,(R (R Z7799 u44 44) u108 108),Z2633,Z2633⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4160 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1109,(R (R Z5166 u20 20) u84 84),Z1109,Z1109⟩,⟨Z2035,Z6867,Z2035,Z2035⟩,Z2890⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5429,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2308,(R (R (R Z7167 u44 44) u74 74) u108 108),Z2308,Z2308⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z629,(R (R (R Z4918 u20 20) u84 84) u120 120),Z629,Z629⟩,⟨Z1726,(R Z5569 u120 120),Z1726,Z1726⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z7561 u44 44) u108 108),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3574⟩,⟨⟨(R u96 Z798 96),(R (R Z5058 u20 20) u84 84),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R Z1868 u108 108),Z5761,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2659,(R (R Z7843 u44 44) u108 108),Z2659,Z2659⟩,Z3859⟩⟩,⟨⟨⟨Z180,Z4209,Z180,Z180⟩,⟨(R u71 Z1158 71),Z5212,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2078,Z6921,Z2078,Z2078⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z366 71),(R Z4778 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5465,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2354 62),Z7260,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3372⟩,⟨⟨Z655,Z4964,Z655,Z655⟩,⟨Z1755,Z5666,Z1755,Z1755⟩,⟨(R u57 Z2521 57),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3651⟩,⟨⟨(R u65 Z854 65),(R (R Z5093 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,Z5800,Z1931,Z1931⟩,Z2680,Z3881⟩⟩,⟨⟨⟨Z267,(R Z4411 u120 120),Z267,Z267⟩,⟨(R u96 Z1222 96),Z5248,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2121 121),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3032 57)⟩,⟨⟨Z453,(R Z4839 u76 76),Z453,Z453⟩,⟨(R Z1605 u127 127),Z5522,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2391 126),Z7304,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3427⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4997,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1794,(R Z5690 u120 120),Z1794,Z1794⟩,⟨Z2585,(R Z7749 u28 28),Z2585,Z2585⟩,Z3737⟩,⟨⟨(R Z964 u84 84),(R (R Z5113 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1965,Z5855,Z1965,Z1965⟩,(R (R u117 Z2766 117) u125 125),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4038 u76 76) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R (R Z5131 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1972,(R (R Z6727 u44 44) u108 108),Z1972,Z1972⟩,Z2772⟩,⟨⟨Z287,Z4528,Z287,Z287⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5258,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2131,(R (R Z7031 u44 44) u108 108),Z2131,Z2131⟩,(R u121 Z3058 121)⟩,⟨⟨Z499,(R (R Z4846 u76 76) u120 120),Z499,Z499⟩,⟨(R u96 Z1642 96),(R Z5529 u120 120),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u63 Z2404 63),Z7334,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3443⟩,⟨⟨(R u7 Z716 7),Z5004,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1808,(R Z5699 u120 120),Z1808,Z1808⟩,⟨Z2599,(R Z7761 u28 28),Z2599,Z2599⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4145 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R (R Z5151 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u71 Z2010 71),(R Z6841 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u63 Z2834 63)⟩,⟨⟨(R u71 Z321 71),(R Z4739 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),Z5287,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2213 u44 44),(R (R (R Z7103 u44 44) u74 74) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z551,(R (R Z4904 u20 20) u84 84),Z551,Z551⟩,⟨(R u65 Z1695 65),Z5549,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2448 u127 127),(R (R Z7457 u44 44) u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3519⟩,⟨⟨Z758,Z5027,Z758,Z758⟩,⟨Z1837,Z5730,Z1837,Z1837⟩,⟨Z2640,(R (R Z7813 u44 44) u108 108),Z2640,Z2640⟩,Z3826⟩⟩,⟨⟨⟨Z88,(R (R Z4166 u20 20) u84 84),Z88,Z88⟩,⟨(R Z1126 u94 94),(R (R Z5173 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2047,(R (R Z6879 u44 44) u108 108),Z2047,Z2047⟩,(R Z2904 u64 64)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1450,Z5447,Z1450,Z1450⟩,⟨Z2323,Z7195,Z2323,Z2323⟩,Z3326⟩,⟨⟨Z638,Z4932,Z638,Z638⟩,⟨Z1740,Z5653,Z1740,Z1740⟩,⟨Z2500,(R (R Z7614 u44 44) u108 108),Z2500,Z2500⟩,Z3595⟩,⟨⟨(R u1 Z817 1),(R (R Z5064 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1900 117),Z5768,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2664,Z3864⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4231,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1169 71),Z5220,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z6934,Z2083,Z2083⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z386,(R Z4811 u76 76),Z386,Z386⟩,⟨(R (R Z1521 u26 26) u32 32),Z5474,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u62 Z2364 62),Z7275,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3385⟩,⟨⟨Z669,Z4971,Z669,Z669⟩,⟨Z1760,Z5673,Z1760,Z1760⟩,⟨(R u121 Z2542 121),(R (R Z7714 u44 44) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3707⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1950,(R Z5820 u120 120),Z1950,Z1950⟩,Z2706,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4052 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u117 Z1053 117),(R (R Z5136 u20 20) u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1976,Z6749,Z1976,Z1976⟩,(R u62 Z2789 62)⟩,⟨⟨Z291,Z4564,Z291,Z291⟩,⟨(R u121 Z1279 121),Z5263,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2159 u44 44),(R Z7037 u74 74),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3071⟩,⟨⟨Z514,(R (R Z4856 u76 76) u120 120),Z514,Z514⟩,⟨(R u96 Z1652 96),Z5534,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u63 Z2413 63),(R Z7359 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3452⟩,⟨⟨(R u7 Z725 7),(R Z5009 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1816,Z5710,Z1816,Z1816⟩,⟨(R Z2608 u122 122),Z7776,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4150 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1093,(R (R Z5157 u20 20) u84 84),Z1093,Z1093⟩,⟨(R u71 Z2018 71),(R (R Z6852 u44 44) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 Z326 71),(R Z4743 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,Z5301,Z1373,Z1373⟩,⟨(R Z2237 u108 108),(R (R (R Z7141 u44 44) u74 74) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4910 u20 20) u84 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1703 65),Z5557,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2452 u127 127),(R (R Z7483 u44 44) u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3528⟩,⟨⟨(R Z779 u32 32),Z5034,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1856,Z5736,Z1856,Z1856⟩,⟨Z2646,(R (R Z7823 u44 44) u108 108),Z2646,Z2646⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2053,(R (R (R Z6897 u44 44) u74 74) u108 108),Z2053,Z2053⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1472 u61 61),Z5454,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2336,Z7200,Z2336,Z2336⟩,Z3337⟩,⟨⟨Z647,Z4955,Z647,Z647⟩,⟨Z1746,Z5657,Z1746,Z1746⟩,⟨Z2504,Z7636,Z2504,Z2504⟩,Z3608⟩,⟨⟨(R u65 Z840 65),(R (R Z5068 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1909 117),Z5777,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2668,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4328,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),Z5227,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z6943,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u65 Z424 65),(R Z4817 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 Z1572 63),Z5486,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u126 Z2377 126),(R (R Z7288 u44 44) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3412⟩,⟨⟨Z678,(R Z4976 u120 120),Z678,Z678⟩,⟨Z1764,Z5680,Z1764,Z1764⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7729 u44 44) u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3713⟩,⟨⟨Z909,(R (R Z5105 u20 20) u84 84),Z909,Z909⟩,⟨Z1954,Z5826,Z1954,Z1954⟩,(R Z2716 u84 84),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4122 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1062 117),(R (R Z5141 u20 20) u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1986 7),Z6764,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨Z295,Z4594,Z295,Z295⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5270,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z7056 u74 74),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨Z532,(R Z4869 u76 76),Z532,Z532⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5539 u120 120),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2423,Z7377,Z2423,Z2423⟩,Z3471⟩,⟨⟨(R u71 Z740 71),Z5014,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1821,Z5717,Z1821,Z1821⟩,⟨Z2613,(R (R Z7791 u44 44) u108 108),Z2613,Z2613⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4157 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z6861,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2884⟩,⟨⟨(R u71 Z330 71),(R Z4749 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1391,Z5421,Z1391,Z1391⟩,⟨Z2241,(R (R (R Z7154 u44 44) u74 74) u108 108),Z2241,Z2241⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z621,(R (R Z4914 u20 20) u84 84),Z621,Z621⟩,⟨Z1720,(R Z5563 u120 120),Z1720,Z1720⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z7518 u44 44) u108 108),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3546⟩,⟨⟨(R Z784 u32 32),Z5040,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1865 u108 108),Z5753,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2655,Z7834,Z2655,Z2655⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4183 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2069,Z6918,Z2069,Z2069⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z363 71),(R Z4775 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1490,Z5459,Z1490,Z1490⟩,⟨(R Z2346 u125 125),(R (R Z7244 u44 44) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3353⟩,⟨⟨Z652,Z4960,Z652,Z652⟩,⟨Z1752,Z5663,Z1752,Z1752⟩,⟨(R u57 Z2509 57),Z7668,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3642⟩,⟨⟨(R u65 Z849 65),(R (R Z5090 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z5794,Z1924,Z1924⟩,Z2674,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4380,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5232 u120 120),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2115 121),(R Z6993 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z431 65),(R Z4821 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1582 96),(R Z5496 u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u126 Z2386 126),Z7298,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3422⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4994,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1788,Z5685,Z1788,Z1788⟩,⟨Z2581,(R Z7743 u28 28),Z2581,Z2581⟩,Z3722⟩,⟨⟨Z935,(R (R Z5109 u20 20) u84 84),Z935,Z935⟩,⟨Z1961,Z5845,Z1961,Z1961⟩,(R u117 Z2757 117),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4134 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R (R Z5146 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R (R Z6814 u44 44) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z317 7),(R Z4683 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1352,Z5279,Z1352,Z1352⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),(R Z7073 u74 74),(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,(R (R Z3123 u108 108) u122 122)⟩,⟨⟨(R Z544 u76 76),(R Z4883 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u1 Z1675 1),Z5544,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2432,(R (R Z7392 u44 44) u108 108),Z2432,Z2432⟩,Z3500⟩,⟨⟨(R u71 Z748 71),Z5019,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1828,Z5725,Z1828,Z1828⟩,⟨Z2634,Z7800,Z2634,Z2634⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4161 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R (R Z5167 u20 20) u84 84),Z1114,Z1114⟩,⟨Z2041,(R (R Z6870 u44 44) u108 108),Z2041,Z2041⟩,Z2891⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1424 90),Z5443,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2316 u61 61),(R (R (R Z7168 u44 44) u74 74) u108 108),(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z631,(R (R Z4919 u20 20) u84 84),Z631,Z631⟩,⟨Z1729,Z5570,Z1729,Z1729⟩,⟨Z2482,(R (R Z7562 u44 44) u108 108),Z2482,Z2482⟩,Z3575⟩,⟨⟨(R u96 Z800 96),(R (R Z5059 u20 20) u84 84),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R Z1869 u108 108),Z5762,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2660,(R (R Z7844 u44 44) u108 108),Z2660,Z2660⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4211,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),Z5213,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u120 120),Z6923,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z367 71),(R Z4779 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5466,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2356 62),(R (R Z7261 u44 44) u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3373⟩,⟨⟨Z657,Z4967,Z657,Z657⟩,⟨Z1756,Z5667,Z1756,Z1756⟩,⟨(R Z2530 u53 53),(R Z7694 u28 28),(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z3672⟩,⟨⟨(R u65 Z856 65),(R (R Z5094 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,(R Z5804 u120 120),Z1937,Z1937⟩,Z2683,Z3882⟩⟩,⟨⟨⟨Z268,Z4476,Z268,Z268⟩,⟨(R (R Z1231 u84 84) u120 120),Z5251,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2123 121),(R Z6998 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z461 u26 26),(R Z4840 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u96 Z1637 96),Z5523,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u126 Z2393 126),Z7308,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3428⟩,⟨⟨(R u7 Z707 7),(R Z4999 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1796,Z5691,Z1796,Z1796⟩,⟨Z2586,(R (R (R Z7750 u28 28) u44 44) u108 108),Z2586,Z2586⟩,Z3739⟩,⟨⟨(R Z966 u84 84),(R (R Z5127 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1966,(R Z5860 u120 120),Z1966,Z1966⟩,(R (R u117 Z2767 117) u125 125),(R Z4014 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4049 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1044,(R (R Z5132 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1973,(R (R (R Z6744 u44 44) u74 74) u108 108),Z1973,Z1973⟩,(R u62 Z2783 62)⟩,⟨⟨Z288,(R Z4542 u120 120),Z288,Z288⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5260,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2136,(R (R Z7032 u44 44) u108 108),Z2136,Z2136⟩,(R u121 Z3059 121)⟩,⟨⟨Z503,(R Z4847 u76 76),Z503,Z503⟩,⟨(R u96 Z1649 96),Z5530,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u63 Z2407 63),Z7346,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3445⟩,⟨⟨(R u7 Z719 7),Z5005,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1813,Z5700,Z1813,Z1813⟩,⟨Z2602,(R (R (R Z7763 u28 28) u44 44) u108 108),Z2602,Z2602⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4146 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1087,(R (R Z5152 u20 20) u84 84),Z1087,Z1087⟩,⟨(R u71 Z2012 71),(R Z6843 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 Z2842 63)⟩,⟨⟨(R u71 Z322 71),(R Z4740 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1365 u28 28),(R Z5289 u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2226,(R (R (R Z7124 u44 44) u74 74) u108 108),Z2226,Z2226⟩,(R u126 Z3201 126)⟩,⟨⟨Z557,(R (R Z4906 u20 20) u84 84),Z557,Z557⟩,⟨(R u65 Z1698 65),Z5551,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2449,(R (R Z7464 u44 44) u108 108),Z2449,Z2449⟩,Z3521⟩,⟨⟨Z762,Z5029,Z762,Z762⟩,⟨Z1845,Z5732,Z1845,Z1845⟩,⟨Z2642,Z7818,Z2642,Z2642⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4167 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u94 94),(R (R (R Z5175 u20 20) u84 84) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2048,(R (R Z6880 u44 44) u108 108),Z2048,Z2048⟩,(R u57 Z2933 57)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1461,Z5448,Z1461,Z1461⟩,⟨Z2325,Z7197,Z2325,Z2325⟩,Z3328⟩,⟨⟨Z641,(R Z4934 u120 120),Z641,Z641⟩,⟨Z1741,Z5654,Z1741,Z1741⟩,⟨(R Z2501 u108 108),(R (R Z7623 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3596⟩,⟨⟨(R u1 Z823 1),(R (R Z5065 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,Z5769,Z1902,Z1902⟩,Z2665,Z3866⟩⟩,⟨⟨⟨Z194,(R Z4243 u120 120),Z194,Z194⟩,⟨(R u71 Z1171 71),Z5223,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),Z6937,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u1 Z389 1),(R Z4814 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R Z5478 u120 120),Z1553,Z1553⟩,⟨(R u62 Z2365 62),(R (R Z7283 u44 44) u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3386⟩,⟨⟨Z675,Z4972,Z675,Z675⟩,⟨Z1761,Z5674,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7723 u44 44) u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3708⟩,⟨⟨(R u90 Z899 90),(R (R Z5100 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1951,Z5821,Z1951,Z1951⟩,(R Z2713 u120 120),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4080,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1054,(R (R Z5138 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1977,Z6751,Z1977,Z1977⟩,(R u62 Z2790 62)⟩,⟨⟨Z292,(R Z4578 u120 120),Z292,Z292⟩,⟨(R u121 Z1280 121),(R Z5265 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2160 u44 44),(R (R (R Z7049 u44 44) u74 74) u108 108),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R (R Z3092 u44 44) u64 64)⟩,⟨⟨Z515,(R Z4861 u76 76),Z515,Z515⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5535,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u63 Z2415 63),Z7367,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3456⟩,⟨⟨(R u71 Z733 71),Z5010,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1817,Z5711,Z1817,Z1817⟩,⟨(R Z2610 u122 122),Z7777,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4152 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1098,(R (R Z5158 u20 20) u84 84),Z1098,Z1098⟩,⟨(R u71 Z2019 71),Z6856,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 Z327 71),(R Z4744 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1374,(R Z5310 u120 120),Z1374,Z1374⟩,⟨(R Z2238 u108 108),(R Z7147 u74 74),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3231 63)⟩,⟨⟨Z599,(R (R Z4911 u20 20) u84 84),Z599,Z599⟩,⟨Z1706,Z5559,Z1706,Z1706⟩,⟨(R Z2453 u127 127),(R (R Z7484 u44 44) u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3531⟩,⟨⟨Z780,Z5036,Z780,Z780⟩,⟨Z1857,(R Z5740 u120 120),Z1857,Z1857⟩,⟨Z2647,Z7825,Z2647,Z2647⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5181 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2057,Z6901,Z2057,Z2057⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1473 u61 61),Z5456,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2342 u125 125),(R (R Z7211 u44 44) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3339⟩,⟨⟨Z649,Z4956,Z649,Z649⟩,⟨Z1749,Z5658,Z1749,Z1749⟩,⟨(R Z2505 u108 108),(R (R Z7639 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3611⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1911 117),(R Z5786 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2669,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4342,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1177,Z5228,Z1177,Z1177⟩,⟨(R u57 Z2099 57),(R (R Z6955 u44 44) u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z427 65),(R Z4818 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1574 u32 32),Z5488,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2380 126),(R (R Z7289 u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3413⟩,⟨⟨Z680,Z4977,Z680,Z680⟩,⟨Z1770,Z5681,Z1770,Z1770⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3715⟩,⟨⟨(R u90 Z910 90),(R (R Z5106 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1955,Z5830,Z1955,Z1955⟩,(R (R Z2717 u84 84) u120 120),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4124 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),(R (R Z5142 u20 20) u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1987 7),(R (R Z6775 u44 44) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨Z296,Z4624,Z296,Z296⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5275,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),(R Z7059 u74 74),(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩,(R Z3119 u122 122)⟩,⟨⟨(R Z540 u76 76),(R Z4874 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5540,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2428,Z7378,Z2428,Z2428⟩,Z3472⟩,⟨⟨(R u71 Z742 71),Z5015,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,Z5718,Z1822,Z1822⟩,⟨Z2629,(R (R Z7792 u44 44) u108 108),Z2629,Z2629⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4158 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,(R (R Z5163 u20 20) u84 84),Z1105,Z1105⟩,⟨Z2030,Z6864,Z2030,Z2030⟩,Z2885⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1392,Z5424,Z1392,Z1392⟩,⟨Z2295,(R (R (R Z7163 u44 44) u74 74) u108 108),Z2295,Z2295⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z626,(R (R Z4915 u20 20) u84 84),Z626,Z626⟩,⟨Z1723,Z5566,Z1723,Z1723⟩,⟨(R (R Z2477 u44 44) u64 64),Z7547,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3547⟩,⟨⟨(R u96 Z787 96),(R Z5044 u120 120),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R Z1866 u108 108),Z5754,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2656,(R (R Z7838 u44 44) u108 108),Z2656,Z2656⟩,Z3854⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4184 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1148 7),Z5210,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,Z6919,Z2074,Z2074⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z364 71),(R Z4776 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5461 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2348,(R (R (R Z7253 u28 28) u44 44) u108 108),Z2348,Z2348⟩,Z3355⟩,⟨⟨Z653,Z4961,Z653,Z653⟩,⟨Z1753,Z5664,Z1753,Z1753⟩,⟨(R u57 Z2515 57),(R (R Z7682 u44 44) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3644⟩,⟨⟨(R u65 Z851 65),(R (R Z5091 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z5796,Z1925,Z1925⟩,Z2677,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4393,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5233,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u121 Z2117 121),(R Z6995 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R Z436 u74 74),(R (R Z4823 u76 76) u120 120),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u96 Z1584 96),Z5497,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u126 Z2388 126),Z7300,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3424⟩,⟨⟨(R Z702 u94 94),Z4995,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1791,Z5687,Z1791,Z1791⟩,⟨Z2582,(R (R (R Z7744 u28 28) u44 44) u108 108),Z2582,Z2582⟩,Z3733⟩,⟨⟨(R Z938 u20 20),(R (R Z5110 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1962,(R Z5850 u120 120),Z1962,Z1962⟩,(R u117 Z2758 117),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4135 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R (R Z5148 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R (R Z6825 u44 44) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2825⟩,⟨⟨(R u71 Z318 71),(R Z4722 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,(R Z5282 u120 120),Z1358,Z1358⟩,⟨Z2189,(R Z7075 u74 74),Z2189,Z2189⟩,(R u62 Z3191 62)⟩,⟨⟨Z545,(R (R Z4886 u76 76) u120 120),Z545,Z545⟩,⟨(R u65 Z1689 65),Z5545,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2434,(R (R Z7393 u44 44) u108 108),Z2434,Z2434⟩,Z3501⟩,⟨⟨(R u71 Z749 71),Z5021,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1830,Z5726,Z1830,Z1830⟩,⟨Z2635,Z7801,Z2635,Z2635⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4162 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,(R (R (R Z5169 u20 20) u84 84) u120 120),Z1118,Z1118⟩,⟨Z2042,(R (R Z6874 u44 44) u108 108),Z2042,Z2042⟩,Z2897⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 Z1427 96),Z5444,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2318 u61 61),Z7173,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3318⟩,⟨⟨Z632,Z4925,Z632,Z632⟩,⟨Z1730,(R Z5574 u120 120),Z1730,Z1730⟩,⟨Z2488,(R Z7594 u28 28),Z2488,Z2488⟩,Z3579⟩,⟨⟨(R u96 Z804 96),(R (R Z5061 u20 20) u84 84),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1870 u108 108),Z5763,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2661,(R (R Z7845 u44 44) u108 108),Z2661,Z2661⟩,Z3861⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4215,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1163 71),Z5214,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u120 120),Z6925,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z4781 u76 76) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 Z1509 62),Z5467,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2358 62),(R (R Z7268 u44 44) u108 108),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3376⟩,⟨⟨Z663,Z4968,Z663,Z663⟩,⟨Z1757,(R Z5669 u120 120),Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z7698,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3675⟩,⟨⟨Z864,(R (R Z5095 u20 20) u84 84),Z864,Z864⟩,⟨Z1945,Z5805,Z1945,Z1945⟩,Z2694,Z3883⟩⟩,⟨⟨⟨Z269,Z4492,Z269,Z269⟩,⟨Z1235,Z5252,Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z7017,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z466 u26 26),(R Z4842 u76 76),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u96 Z1638 96),Z5524,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u126 Z2394 126),Z7309,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3437⟩,⟨⟨(R u7 Z710 7),Z5000,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1797,Z5693,Z1797,Z1797⟩,⟨Z2590,(R Z7752 u28 28),Z2590,Z2590⟩,Z3752⟩,⟨⟨(R Z967 u84 84),(R (R Z5128 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1968,(R Z5866 u120 120),Z1968,Z1968⟩,(R (R u117 Z2769 117) u125 125),(R Z4022 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26869 ok26869)
