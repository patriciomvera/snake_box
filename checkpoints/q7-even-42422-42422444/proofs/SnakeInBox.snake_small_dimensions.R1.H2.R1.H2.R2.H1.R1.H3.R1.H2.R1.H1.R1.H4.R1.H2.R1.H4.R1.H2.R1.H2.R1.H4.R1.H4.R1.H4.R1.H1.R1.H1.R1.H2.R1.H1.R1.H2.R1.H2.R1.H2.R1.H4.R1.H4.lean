import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s26906 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 7822320301741961707564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7969930299079227113608) (lf 1044936278015803404) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 128108608659657)) (node (node (lf 106507) (lf 981884783385329718) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 9150503897146556252218) (lf 7449468967) (lf 7449468967)) (node (lf 12396576851988690042896) (lf 828755800259641370) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 958549)) (node (node (lf 5570224147) (lf 774704900767711256) (lf 5570224147) (lf 5570224147)) (node (lf 105015911276715) (lf 8486529214475047567450) (lf 105015911276715) (lf 105015911276715)) (node (lf 52233044189211) (lf 936849888703545382) (lf 52233044189211) (lf 52233044189211)) (lf 3162391)) (node (node (lf 2214846487) (lf 8043555121041219354652) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311429) (lf 7305676339897124077576) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 8191291225207982391364) (lf 15369789603) (lf 15369789603)) (lf 3244369))) (node (node (node (lf 1204359) (lf 119855827861528) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 9150539918246993887276) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 6125057705276382412822) (lf 44535388921869) (lf 44535388921869)) (lf 130857723248842)) (node (node (lf 95118293049477) (lf 1026922978682372154) (lf 95118293049477) (lf 95118293049477)) (node (lf 401425) (lf 918844280918343752) (lf 401425) (lf 401425)) (node (lf 14295916739) (lf 891813892027105312) (lf 14295916739) (lf 14295916739)) (lf 2039929)) (node (node (lf 1237015) (lf 981879282806915096) (lf 1237015) (lf 1237015)) (node (lf 12819325111) (lf 7674476113383164837896) (lf 12819325111) (lf 12819325111)) (node (lf 999919527894007962) (lf 8560226090190170095654) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277089)) (node (node (lf 12819095703) (lf 8043618171436002656284) (lf 12819095703) (lf 12819095703)) (node (lf 127007083520195) (lf 8560145008904202862600) (lf 127007083520195) (lf 127007083520195)) (lf 128108474179749) (lf 3391835))) (node (node (node (lf 9463472261) (lf 954848892238331932) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 7527172402059630149686) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 7969786155846221561878) (lf 130306155323589) (lf 130306155323589)) (lf 15906676909)) (node (node (lf 1302663) (lf 954875280248963148) (lf 1302663) (lf 1302663)) (node (lf 1515685) (lf 8486529204579442917448) (lf 1515685) (lf 1515685)) (node (lf 14832804037) (lf 8781397866791225835556) (lf 14832804037) (lf 14832804037)) (lf 1933532)) (node (node (lf 48929945346057) (lf 1026922976333217816) (lf 48929945346057) (lf 48929945346057)) (node (lf 1597507) (lf 7010456377123196321800) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 8560181059691454447664) (lf 14832738461) (lf 14832738461)) (lf 3522861)) (node (node (lf 2885984291) (lf 9150503880653881835548) (lf 2885984291) (lf 2885984291)) (node (lf 57729259986953) (lf 8560226073697495678984) (lf 57729259986953) (lf 57729259986953)) (lf 128108608643271) (lf 3424615))) (node (node (node (lf 1237127) (lf 981879286095626284) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 8412697182392592056374) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 8560172038198548529174) (lf 6375989319) (lf 6375989319)) (lf 958547)) (node (node (lf 5436088337) (lf 126450683002891) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925142) (lf 9150621000632472748108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882121) (lf 8560181053094384680996) (lf 66526426882121) (lf 66526426882121)) (lf 3211529)) (node (node (lf 8043492070650799079562) (lf 1035944469373550616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55530505183301) (lf 7674584199774221926408) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832771233) (lf 1071965575314260038) (lf 14832771233) (lf 14832771233)) (lf 3342661)) (node (node (lf 11611185315) (lf 6863008545114027376684) (lf 11611185315) (lf 11611185315)) (node (lf 119311039013063) (lf 6051225687487578062860) (lf 119311039013063) (lf 119311039013063)) (lf 9076870068535266164902) (lf 3449251)))) (node (node (node (node (lf 548869) (lf 9059893259) (lf 548869) (lf 548869)) (node (lf 2617548809) (lf 8486403088396713525292) (lf 2617548809) (lf 2617548809)) (node (lf 8560262142083443753096) (lf 7969903243938975268876) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 136355080093924)) (node (node (lf 1155211) (lf 1035927978913873974) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 8486457139288823463994) (lf 12819243183) (lf 12819243183)) (node (lf 14027432137) (lf 1044936278955327514) (lf 14027432137) (lf 14027432137)) (lf 8121147479)) (node (node (lf 1728659) (lf 918820090991050776) (lf 1728659) (lf 1728659)) (node (lf 104466155454634) (lf 891787500862357512) (lf 104466155454634) (lf 104466155454634)) (node (lf 12765570287955625000986) (lf 1071957877524906022) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3490073)) (node (node (lf 4228112411) (lf 6863008536317934354460) (lf 4228112411) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 7010555456314998652936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 8560289157077627813956) (lf 1859779) (lf 1859779)) (lf 3391829))) (node (node (node (lf 1335435) (lf 126453166161944) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 1116987273641639980) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 7231862349700968775702) (lf 44535388872717) (lf 44535388872717)) (lf 130857051963562)) (node (node (lf 7527046280383705464964) (lf 1035930178205564986) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 9150503904843137646664) (lf 3959873587) (lf 3959873587)) (node (lf 981901281160872082) (lf 8560145022098342395936) (lf 981901281160872082) (lf 981901281160872082)) (lf 1693419988130267224)) (node (node (lf 47830836387863) (lf 837769590141796376) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292319) (lf 6124994647185017716744) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 1044936280029069354) (lf 6241869853) (lf 6241869853)) (lf 3408169)) (node (node (lf 10625473221738958618640) (lf 7527172387765978988572) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1035941177416278150) (lf 7969876220142187741192) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1044961022799544484) (lf 3244383))) (node (node (node (lf 1155205) (lf 1116978477548142603) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651620) (lf 8412616117599299239990) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 891813891356016662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 909391)) (node (node (lf 1695903) (lf 981896878281670732) (lf 1695903) (lf 1695903)) (node (lf 11437260579116744491030) (lf 8043735291414593568844) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48934106488855) (lf 828759099465662500) (lf 48934106488855) (lf 48934106488855)) (lf 210014640521278)) (node (node (lf 1261056276323049480) (lf 954873077803057176) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 13356277955) (lf 6125039683181291503624) (lf 13356277955) (lf 13356277955)) (node (lf 12913148743045081579550) (lf 8560289146082511536176) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3522871)) (node (node (lf 11208532131) (lf 8486457122796149047324) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 8560289124092278980616) (lf 57730333745221) (lf 57730333745221)) (lf 135805324288199) (lf 3375473))) (node (node (node (lf 1677795333) (lf 1116987274648551468) (lf 1677795333) (lf 1677795333)) (node (lf 1062946280693907596) (lf 9150620988537844842550) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448519) (lf 7969903249436533407766) (lf 14027448519) (lf 14027448519)) (lf 811091)) (node (node (lf 11879456909) (lf 1026940568519524363) (lf 11879456909) (lf 11879456909)) (node (lf 1515703) (lf 8412697198885266473044) (lf 1515703) (lf 1515703)) (node (lf 48933972287513) (lf 8781695104366632828964) (lf 48933972287513) (lf 48933972287513)) (lf 3178765)) (node (node (lf 1286173) (lf 136347495612440) (lf 1286173) (lf 1286173)) (node (lf 55531042021381) (lf 6272640657369000624136) (lf 55531042021381) (lf 55531042021381)) (node (lf 122060556337312) (lf 1044949475108126800) (lf 122060556337312) (lf 122060556337312)) (lf 3260743)) (node (node (lf 125905692565637) (lf 8043600165833586163756) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502125705) (lf 6272631652368769122316) (lf 119310502125705) (lf 119310502125705)) (lf 66527500755045) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 94567328481304) (lf 548883) (lf 548883)) (node (lf 7046750217) (lf 8043699245025388494892) (lf 7046750217) (lf 7046750217)) (node (lf 13893214411) (lf 6051225692985136201750) (lf 13893214411) (lf 13893214411)) (lf 16040960227)) (node (node (lf 1155085) (lf 1116992771199516683) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 1116994970223034426) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 7969732118148251156512) (lf 1728595) (lf 1728595)) (lf 974903)) (node (node (lf 12013756563) (lf 1035913683047514136) (lf 12013756563) (lf 12013756563)) (node (lf 4094124077) (lf 101166210785318) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066955) (lf 8191237165519779430438) (lf 122610245066955) (lf 122610245066955)) (lf 3277083)) (node (node (lf 6375858207) (lf 8043600157037493141532) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 8560081958509419560968) (lf 1630279) (lf 1630279)) (node (lf 55531981545509) (lf 8560226107782356140102) (lf 55531981545509) (lf 55531981545509)) (lf 3539285))) (node (node (node (lf 1597603) (lf 819740903148535836) (lf 1597603) (lf 1597603)) (node (lf 102816082649251) (lf 8486529189186280128556) (lf 102816082649251) (lf 102816082649251)) (node (lf 100344827939109294114947140) (lf 6494001593950499291158) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 892973)) (node (node (lf 1187979) (lf 954873081225707592) (lf 1187979) (lf 1187979)) (node (lf 1466515) (lf 8486457146985404858440) (lf 1466515) (lf 1466515)) (node (lf 12544308438262711230546) (lf 8191246169420499304480) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 136905708339384)) (node (node (lf 84023517546408279781031942) (lf 100061329932312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819308705) (lf 7231799291609604079624) (lf 12819308705) (lf 12819308705)) (node (lf 1810651) (lf 1044936280431722544) (lf 1810651) (lf 1810651)) (lf 3195179)) (node (node (lf 10805829789) (lf 8412616103305648078876) (lf 10805829789) (lf 10805829789)) (node (lf 48933166964805) (lf 7674737322161552801800) (lf 48933166964805) (lf 48933166964805)) (lf 61029942616135) (lf 3375461))) (node (node (node (lf 1613957) (lf 837764098019508268) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307602444) (lf 8412634131997808754742) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898083468) (lf 1044936278686892054) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 131407076245678)) (node (node (lf 1140957193) (lf 1117004867103031372) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503480342) (lf 1026932871938097228) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232641372183) (lf 8560081973902582349860) (lf 52232641372183) (lf 52232641372183)) (lf 3326211)) (node (node (lf 102815008792731) (lf 1117002666804314136) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624729795) (lf 7231844327605877866504) (lf 13624729795) (lf 13624729795)) (node (lf 14967087321) (lf 909834889216999492) (lf 14967087321) (lf 14967087321)) (lf 3506491)) (node (node (lf 11476983971) (lf 1035913683047989276) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 6124994649384040972300) (lf 48933703852041) (lf 48933703852041)) (lf 135805726941383) (lf 3482023))) (node (node (node (lf 110510650499205) (lf 837769595577647158) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288719403) (lf 8043681238323460374586) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 6125039693076896153626) (lf 14966972619) (lf 14966972619)) (lf 2023635)) (node (node (lf 14026940553) (lf 1035953265466703883) (lf 14026940553) (lf 14026940553)) (node (lf 1531963) (lf 9150611997831264501844) (lf 1531963) (lf 1531963)) (node (lf 12691900403601495359512) (lf 7010555472807673069606) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3293453)) (node (node (lf 10478164998020239958042) (lf 1117018059967332376) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 117111478853827) (lf 7231871349203642138632) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913040483) (lf 8560172060188781084734) (lf 6913040483) (lf 6913040483)) (lf 3195211)) (node (node (lf 3691307043) (lf 7527109346167288709164) (lf 3691307043) (lf 3691307043)) (node (lf 114912455598217) (lf 828755799320117260) (lf 114912455598217) (lf 114912455598217)) (lf 8121032807) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 109960223064088) (lf 1138821) (lf 1138821)) (node (lf 7046832137) (lf 954857684774584364) (lf 7046832137) (lf 7046832137)) (node (lf 14698504387) (lf 8559982887014198624278) (lf 14698504387) (lf 14698504387)) (lf 15906660523)) (node (node (lf 81000834017446539126980612) (lf 954865384644313146) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 8486529196882861523002) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 7674593220167616217120) (lf 6107619411) (lf 6107619411)) (lf 16712130791)) (node (node (lf 1286277) (lf 900814488306286616) (lf 1286277) (lf 1286277)) (node (lf 4228341815) (lf 6272523563778688778248) (lf 4228341815) (lf 4228341815)) (node (lf 999920078253867210) (lf 8560181054193896308774) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522845)) (node (node (lf 14966595743) (lf 7379535384781250838556) (lf 14966595743) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 972878683709308936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304034852) (lf 8560262142076933308496) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3178841))) (node (node (node (lf 4630585349) (lf 918820094950866972) (lf 4630585349) (lf 4630585349)) (node (lf 6862972516324592599178) (lf 7822257256844736544822) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849541) (lf 8191102048734865047574) (lf 121509793849541) (lf 121509793849541)) (lf 1941733)) (node (node (lf 1695889) (lf 1026930675532202056) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 1117002666804428872) (lf 12550824099) (lf 12550824099)) (node (lf 14564368595) (lf 828753601907441700) (lf 14564368595) (lf 14564368595)) (lf 892989)) (node (node (lf 100066162565254) (lf 918836583665713176) (lf 100066162565254) (lf 100066162565254)) (node (lf 12752191664) (lf 8191029983444245594120) (lf 12752191664) (lf 12752191664)) (node (lf 1810645) (lf 8191237171017337569328) (lf 1810645) (lf 1810645)) (lf 3391789)) (node (node (lf 1319069) (lf 918820091662532636) (lf 1319069) (lf 1319069)) (node (lf 57729796874311) (lf 8781541966586139164680) (lf 57729796874311) (lf 57729796874311)) (lf 61029808136231) (lf 3506533))) (node (node (node (lf 188423) (lf 94567060389932) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 8412670160794827784246) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 7453367393773962166294) (lf 7449747535) (lf 7449747535)) (lf 1657385143260479568)) (node (node (lf 2214731785) (lf 1117009263874179083) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841239) (lf 8486484170782192386124) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 7674728330355460833316) (lf 1777753) (lf 1777753)) (lf 3514795)) (node (node (lf 102815008776339) (lf 1035940071326973976) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235375299) (lf 6125057697579801018376) (lf 15235375299) (lf 15235375299)) (node (lf 14967054497) (lf 936857586492899398) (lf 14967054497) (lf 14967054497)) (lf 3547567)) (node (node (lf 15235113123) (lf 9150566931048665137180) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614661) (lf 7674521151578461880332) (lf 114912455614661) (lf 114912455614661)) (lf 9076870068535266394310) (lf 3252619))) (node (node (node (lf 109960357789828) (lf 918834388870463542) (lf 109960357789828) (lf 109960357789828)) (node (lf 3154468903) (lf 918836584336949306) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 6493992588950267789338) (lf 16040845519) (lf 16040845519)) (lf 1728691)) (node (node (lf 7674638256168252833928) (lf 1117018061242564708) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11584834534455804051482) (lf 1117012562409111638) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136903762026697) (lf 855785095410728998) (lf 136903762026697) (lf 136903762026697)) (lf 3244303)) (node (node (lf 10537361549) (lf 7379472334386467536924) (lf 10537361549) (lf 10537361549)) (node (lf 117111747322053) (lf 8560036922513145774088) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913024035) (lf 7969885260326791331908) (lf 6913024035) (lf 6913024035)) (lf 3490125)) (node (node (lf 127005338427555) (lf 8412553061706957799468) (lf 127005338427555) (lf 127005338427555)) (node (lf 128107668971721) (lf 8560081960708442816524) (lf 128107668971721) (lf 128107668971721)) (lf 8121032777) (lf 3539325))))) (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 900814489246040108) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560226109437932765320) (lf 7674728317161321299980) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 136904835915977)) (node (node (lf 221195) (lf 1026920779659116598) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 954865381355978810) (lf 7449600047) (lf 7449600047)) (node (lf 114912858317001) (lf 8560081968405024210970) (lf 114912858317001) (lf 114912858317001)) (lf 2023543)) (node (node (lf 1237139) (lf 819740897712504856) (lf 1237139) (lf 1237139)) (node (lf 105015911276699) (lf 9150612001129799385178) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909905947) (lf 972878685722574886) (lf 52232909905947) (lf 52232909905947)) (lf 3227927)) (node (node (lf 4228128799) (lf 8412490002516081475612) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182341) (lf 7674611221371986198536) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892579) (lf 8560226106682844512324) (lf 1892579) (lf 1892579)) (lf 3260753))) (node (node (node (lf 1335431) (lf 125353386082328) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 981879282807259180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132458688581) (lf 6272631657866327261206) (lf 51132458688581) (lf 51132458688581)) (lf 130857723248810)) (node (node (lf 112711552835717) (lf 1026922976333217803) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702701) (lf 8043699260418551283784) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 972878685319921696) (lf 14295916691) (lf 14295916691)) (lf 13872496543863466164312)) (node (node (lf 30238247673875) (lf 1026915279751708696) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819325103) (lf 7969624018563054534664) (lf 12819325103) (lf 12819325103)) (node (lf 1810525) (lf 8560262118987189125158) (lf 1810525) (lf 1810525)) (lf 3326241)) (node (node (lf 14966579351) (lf 8412553052910864777244) (lf 14966579351) (lf 14966579351)) (node (lf 927851487757353094) (lf 7305793433487435923464) (lf 927851487757353094) (lf 927851487757353094)) (lf 130307497435301) (lf 3440987))) (node (node (node (lf 1122437) (lf 85770967367708) (lf 1122437) (lf 1122437)) (node (lf 33538124898317) (lf 7822320307239519846454) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912724033677) (lf 8560081966206000955414) (lf 114912724033677) (lf 114912724033677)) (lf 15906480301)) (node (node (lf 1433735) (lf 954875276826345483) (lf 1433735) (lf 1433735)) (node (lf 12349489316) (lf 9150611991234194735176) (lf 12349489316) (lf 12349489316)) (node (lf 990910679573217476) (lf 6494019616045590200356) (lf 990910679573217476) (lf 990910679573217476)) (lf 7449862207)) (node (node (lf 48930482233353) (lf 1035930175722176536) (lf 48930482233353) (lf 48930482233353)) (node (lf 4765294659) (lf 7305604282303086018568) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 7969930285327948841008) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 2886000675) (lf 954848888681562140) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 8781587002582412951560) (lf 48933703852101) (lf 48933703852101)) (lf 135805726957799) (lf 3457383))) (node (node (node (lf 1368199) (lf 1026915279751708683) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 9150566945342316298294) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 7969885235038023893014) (lf 7449731143) (lf 7449731143)) (lf 974947)) (node (node (lf 5436219409) (lf 126453166162006) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 1026937269984608340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106505241) (lf 8191291207615796346916) (lf 48934106505241) (lf 48934106505241)) (lf 3227913)) (node (node (lf 8043618172539944263818) (lf 1117009263874179096) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 55531042054213) (lf 7969732104954111623176) (lf 55531042054213) (lf 55531042054213)) (node (lf 14564335777) (lf 936859785516154954) (lf 14564335777) (lf 14564335777)) (lf 3162439)) (node (node (lf 15369281699) (lf 7379517379178834346028) (lf 15369281699) (lf 15369281699)) (node (lf 128107132035271) (lf 6272586616372495335436) (lf 128107132035271) (lf 128107132035271)) (lf 9076870067985174806694) (lf 3473785)))) (node (node (node (node (lf 548871) (lf 126452897726475) (lf 548871) (lf 548871)) (node (lf 7046750245) (lf 9150485875051465343020) (lf 7046750245) (lf 7046750245)) (node (lf 1663051) (lf 8560199054298754662412) (lf 1663051) (lf 1663051)) (lf 128108541542600)) (node (node (lf 1269899) (lf 1035927976698888203) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 9150539925943575281722) (lf 16040468655) (lf 16040468655)) (node (lf 14027432081) (lf 6125057710773940551712) (lf 14027432081) (lf 14027432081)) (lf 8121147447)) (node (node (lf 10403111059) (lf 954848888546885656) (lf 10403111059) (lf 10403111059)) (node (lf 104466155454618) (lf 675616917771436044) (lf 104466155454618) (lf 104466155454618)) (node (lf 12765561280206010400794) (lf 8560145025396877279270) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3522841)) (node (node (lf 6375596059) (lf 7379517370382741323804) (lf 6375596059) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 7305703361494888349704) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859747) (lf 7969903275824812474438) (lf 1859747) (lf 1859747)) (lf 3424597))) (node (node (node (lf 1597579) (lf 136348502523928) (lf 1597579) (lf 1597579)) (node (lf 102815948431523) (lf 8412697176895033917484) (lf 102815948431523) (lf 102815948431523)) (node (lf 51132727140365) (lf 7674584207470803320854) (lf 51132727140365) (lf 51132727140365)) (lf 1941613)) (node (node (lf 7527046286980976582794) (lf 1116994971229945914) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1499315) (lf 954873077937373256) (lf 1499315) (lf 1499315)) (node (lf 1744981) (lf 7305793446681575456800) (lf 1744981) (lf 1744981)) (lf 136905775456473)) (node (node (lf 47832447000599) (lf 900819985864507416) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911309487) (lf 6272568599774962565128) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241820749) (lf 891813893100847152) (lf 6241820749) (lf 6241820749)) (lf 3457321)) (node (node (lf 10625473221738958618640) (lf 7822320292945868685340) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1035941177349128326) (lf 8191237149027105013768) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1062975421309026468) (lf 3318163))) (node (node (node (lf 11074117765) (lf 1116978478823964700) (lf 11074117765) (lf 11074117765)) (node (lf 90673421184014633310388236) (lf 9150485880549023481910) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8117504253868195217548) (lf 936849887629803542) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 909359)) (node (node (lf 1695919) (lf 1035940071326973963) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 8412670172889455689804) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641470535) (lf 7010555471708161441828) (lf 52232641470535) (lf 52232641470535)) (lf 3195139)) (node (node (lf 1269787) (lf 109956934729752) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 6272613635771236352008) (lf 13624713411) (lf 13624713411)) (node (lf 14967070927) (lf 891817192172601406) (lf 14967070927) (lf 14967070927)) (lf 3359035)) (node (node (lf 11476967587) (lf 9150539909450900865052) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 8781695088973470040072) (lf 48933166948361) (lf 48933166948361)) (lf 131407143526599) (lf 3408241))) (node (node (node (lf 1677860873) (lf 1116987273641295883) (lf 1677860873) (lf 1677860873)) (node (lf 1062944631225090188) (lf 7527172404258653405242) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989007) (lf 7969930271034297679894) (lf 14966989007) (lf 14966989007)) (lf 811059)) (node (node (lf 14026940557) (lf 1035947767908483083) (lf 14026940557) (lf 14026940557)) (node (lf 16711622839) (lf 8486484175180238897236) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865689) (lf 6494019617145101828134) (lf 66526426865689) (lf 66526426865689)) (lf 3195149)) (node (node (lf 18143888236557) (lf 1035947767908483096) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 6494001586253917896712) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122060287901856) (lf 1044953873154637912) (lf 122060287901856) (lf 122060287901856)) (lf 3342663)) (node (node (lf 15369281669) (lf 8412535047308448284716) (lf 15369281669) (lf 15369281669)) (node (lf 128106595147913) (lf 7010501415318493364236) (lf 128106595147913) (lf 128106595147913)) (lf 7047274597) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 100064618266648) (lf 548899) (lf 548899)) (node (lf 3288637449) (lf 8412634126500250615852) (lf 3288637449) (lf 3288637449)) (node (lf 13758980291) (lf 6125012669280108625942) (lf 13758980291) (lf 13758980291)) (lf 16040960203)) (node (node (lf 42334217805837) (lf 1116992772475125814) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 8412697184591615311930) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 8560027928508030550048) (lf 5839167571) (lf 5839167571)) (lf 7986798679)) (node (node (lf 14161240211) (lf 1116978477548142616) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 101166881873968) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066907) (lf 7674737338654227218470) (lf 122610245066907) (lf 122610245066907)) (lf 3375389)) (node (node (lf 10805829787) (lf 8412535038512355262492) (lf 10805829787) (lf 10805829787)) (node (lf 47834058006599) (lf 882806691161735176) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280644) (lf 8191327255104513048646) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 819740903416971292) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 9150611975841031946284) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939107644646129676) (lf 828753600967917590) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7315693645)) (node (node (lf 1187975) (lf 954873081494143048) (lf 1187975) (lf 1187975)) (node (lf 12550856883) (lf 9150539933640156676168) (lf 12550856883) (lf 12550856883)) (node (lf 12544308436063486623812) (lf 8560262115688654241824) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 136905708208312)) (node (node (lf 819742003734659206) (lf 1026920777309929496) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819243169) (lf 7305586267904576503816) (lf 12819243169) (lf 12819243169)) (node (lf 14832853205) (lf 8560145030894435418160) (lf 14832853205) (lf 14832853205)) (lf 3244331)) (node (node (lf 1319071) (lf 8486403079600620503068) (lf 1319071) (lf 1319071)) (node (lf 57729259987013) (lf 7969885227341442498568) (lf 57729259987013) (lf 57729259987013)) (lf 61029942616103) (lf 3391845))) (node (node (node (lf 13221798021) (lf 918828891312324652) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 8486421108292781178934) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 1071957876451164182) (lf 5436465227) (lf 5436465227)) (lf 7449944145)) (node (node (lf 2214731789) (lf 116557292945492) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091751) (lf 1035940071327055948) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 1044936279626416164) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3350935)) (node (node (lf 102814874558611) (lf 954875276826345496) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161600707) (lf 7305631303900850290696) (lf 14161600707) (lf 14161600707)) (node (lf 14967087313) (lf 936856486981271620) (lf 14967087313) (lf 14967087313)) (lf 3522875)) (node (node (lf 12013854883) (lf 1116978477548617756) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 828744804203675660) (lf 57729796874249) (lf 57729796874249)) (lf 135805726941351) (lf 3359091))) (node (node (node (lf 79174032212100) (lf 900819990092513334) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719399) (lf 8412616119798322495546) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 6493974574551758274586) (lf 16040714443) (lf 16040714443)) (lf 2023603)) (node (node (lf 11879587985) (lf 1035953267949748324) (lf 11879587985) (lf 11879587985)) (node (lf 34638576115739) (lf 9150621005030519259220) (lf 34638576115739) (lf 34638576115739)) (node (lf 12691900403601361141784) (lf 7305703377987562766374) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3326221)) (node (node (lf 10478164998020038606860) (lf 1117019159478976536) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125907571876035) (lf 7305658325498614562824) (lf 125907571876035) (lf 125907571876035)) (node (lf 6778806339) (lf 8560181067388035842110) (lf 6778806339) (lf 6778806339)) (lf 3244363)) (node (node (lf 6912663591) (lf 7822257251347178405932) (lf 6912663591) (lf 6912663591)) (node (lf 128107668906181) (lf 8560054939110678544396) (lf 128107668906181) (lf 128107668906181)) (lf 8121032805) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 112159246352408) (lf 1204357) (lf 1204357)) (node (lf 1333122667527847972) (lf 8043735273822407524396) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 8043708269824413548682) (lf 6125039690877872898070) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 15906463915)) (node (node (lf 95118293082253) (lf 954865381221548043) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719405) (lf 9150611983537613340730) (lf 3288719405) (lf 3288719405)) (node (lf 5839151171) (lf 7969741125347505913888) (lf 5839151171) (lf 5839151171)) (lf 16712130743)) (node (node (lf 1745053) (lf 918828887084204056) (lf 1745053) (lf 1745053)) (node (lf 4228309039) (lf 7231754255613330292744) (lf 4228309039) (lf 4228309039)) (node (lf 999920078253867162) (lf 8560199068592405823526) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178785)) (node (node (lf 10671579287) (lf 7527109337371195686940) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768226848774) (lf 999900281473581064) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108474425509) (lf 8560289163674697580624) (lf 128108474425509) (lf 128108474425509)) (lf 3227993))) (node (node (node (lf 2483134469) (lf 918820095219302428) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 8043618185729653817398) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 8560036930209727168534) (lf 130305886871749) (lf 130305886871749)) (lf 1941709)) (node (node (lf 1302667) (lf 1035937872303685643) (lf 1302667) (lf 1302667)) (node (lf 12550824083) (lf 8412697192288196706376) (lf 12550824083) (lf 12550824083)) (node (lf 14295916741) (lf 7305658340891777351716) (lf 14295916741) (lf 14295916741)) (lf 761917)) (node (node (lf 819742003734659206) (lf 954865381221548056) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12752191648) (lf 8559964864919107715080) (lf 12752191648) (lf 12752191648)) (node (lf 1810637) (lf 8560172052492199690288) (lf 1810637) (lf 1810637)) (lf 3440941)) (node (node (lf 1319057) (lf 8043699236229295472668) (lf 1319057) (lf 1319057)) (node (lf 44535120453641) (lf 7674755336560062316552) (lf 44535120453641) (lf 44535120453641)) (lf 108203214782563847118798918) (lf 3539301))) (node (node (node (lf 319495) (lf 94563771711499) (lf 319495) (lf 319495)) (node (lf 130303739125925) (lf 9150539923744552026166) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302214727) (lf 7674728322658879438870) (lf 5302214727) (lf 5302214727)) (lf 1657385143260479536)) (node (node (lf 3288473609) (lf 1117009265149542484) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322663) (lf 9150566957436944203852) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603593) (lf 7674737337554715590692) (lf 48934106603593) (lf 48934106603593)) (lf 3547567)) (node (node (lf 120409073901723) (lf 1117004865827602456) (lf 120409073901723) (lf 120409073901723)) (node (lf 8338874188302428700867) (lf 6493992579054663139336) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14966988961) (lf 972886383511928902) (lf 14966988961) (lf 14966988961)) (lf 3178821)) (node (node (lf 8338730055520019054755) (lf 8486529180390187106332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502125765) (lf 7969669056758351577100) (lf 119310502125765) (lf 119310502125765)) (lf 9076870068535266394278) (lf 3375481))) (node (node (node (lf 109960827576454) (lf 954863185621057590) (lf 109960827576454) (lf 109960827576454)) (node (lf 4228243499) (lf 8043699252721969889338) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 7010501423015074758682) (lf 1712209) (lf 1712209)) (lf 135255098540210)) (node (node (lf 1204243) (lf 1117019160485757030) (lf 1204243) (lf 1204243)) (node (lf 11584834534455803985946) (lf 1035953265466703958) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 16711885001) (lf 882806693175001126) (lf 16711885001) (lf 16711885001)) (lf 3260687)) (node (node (lf 10805813389) (lf 7527046286976412385308) (lf 10805813389) (lf 10805813389)) (node (lf 125907840344261) (lf 8781397851398063046664) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504023779) (lf 8191246189211708604484) (lf 15504023779) (lf 15504023779)) (lf 3539277)) (node (node (lf 127005875298467) (lf 8486340038001930223660) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311039013001) (lf 882806691430170636) (lf 119311039013001) (lf 119311039013001)) (lf 991337) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 1035927981531652230) (lf 8043681230626878980140) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262138234951729288) (lf 8560172032700990390284) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 136904835899593)) (node (node (lf 352267) (lf 1026920777309929483) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 8043735281518988918842) (lf 11879702699) (lf 11879702699)) (node (lf 14027448525) (lf 909828290133966874) (lf 14027448525) (lf 14027448525)) (lf 991351)) (node (node (lf 1269907) (lf 837755296490422296) (lf 1269907) (lf 1269907)) (node (lf 105015911211163) (lf 9150621008329054142554) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 999900283486847014) (lf 52232909840411) (lf 52232909840411)) (lf 3277079)) (node (node (lf 6375612447) (lf 8486276978811053899804) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172896167502018) (lf 8560054936911655288840) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007363) (lf 8191327254005001420868) (lf 15504007363) (lf 15504007363)) (lf 3342673))) (node (node (node (lf 1597575) (lf 126452897726488) (lf 1597575) (lf 1597575)) (node (lf 10994466657705893576714) (lf 1026915279752052780) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 42336231399437) (lf 6493992586751244533782) (lf 42336231399437) (lf 42336231399437)) (lf 130857723052202)) (node (node (lf 6346382602072256233604) (lf 1026922978950807610) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686289) (lf 8412634141893413404744) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 999900283084193824) (lf 14698569923) (lf 14698569923)) (lf 1693419988264583272)) (node (node (lf 47830433718291) (lf 1035922479140667416) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819325087) (lf 8559919828922833928200) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 8781695105466144456742) (lf 6241869909) (lf 6241869909)) (lf 3227943)) (node (node (lf 14966841503) (lf 8486340029205837201436) (lf 14966841503) (lf 14966841503)) (node (lf 8486430125394151096454) (lf 7453367386077380771848) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1062977070778040516) (lf 3473755))) (node (node (node (lf 11074084997) (lf 981870490002604060) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 900819986804178998) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 855785094336987158) (lf 130306155323533) (lf 130306155323533)) (lf 1957999)) (node (node (lf 1695879) (lf 954875280517398604) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 9150620998433449492552) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 7010528450110397169700) (lf 52232775721031) (lf 52232775721031)) (lf 210014640652382)) (node (node (lf 1261056276323049494) (lf 1116994970222805016) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 5033730115) (lf 7674539163777948139528) (lf 5033730115) (lf 5033730115)) (node (lf 6376087639) (lf 8560226095687728234544) (lf 6376087639) (lf 6376087639)) (lf 3408183)) (node (node (lf 3422871587) (lf 8043735265026314502172) (lf 3422871587) (lf 3422871587)) (node (lf 57729796874309) (lf 8191327221019652587528) (lf 57729796874309) (lf 57729796874309)) (lf 131407277777095) (lf 3539303))) (node (node (node (lf 1630343) (lf 1026915282369413164) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 8486529194683838267446) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 8191246163922941165590) (lf 7449862223) (lf 7449862223)) (lf 974931)) (node (node (lf 9731940489) (lf 136348502523990) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 1035944469373567060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882073) (lf 8560226089090658467876) (lf 66526426882073) (lf 66526426882073)) (lf 3260681)) (node (node (lf 8043618171440365453450) (lf 125351037157400) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55531042086981) (lf 8560027915313891016712) (lf 55531042086981) (lf 55531042086981)) (node (lf 122060556402896) (lf 1044946176573243466) (lf 122060556402896) (lf 122060556402896)) (lf 3211591)) (node (node (lf 11611185285) (lf 7527091331768779194412) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614601) (lf 6493947545257412608012) (lf 114912455614601) (lf 114912455614601)) (lf 1908841) (lf 3506553)))) (node (node (node (node (lf 548875) (lf 85770966892568) (lf 548875) (lf 548875)) (node (lf 3288653833) (lf 7822338316140471222316) (lf 3288653833) (lf 3288653833)) (node (lf 99739700883462732043010058) (lf 8560226075896518934540) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 136355080093896)) (node (node (lf 1400971) (lf 1035927979182309430) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 981886979388653626) (lf 11745452199) (lf 11745452199)) (node (lf 14027399313) (lf 6272631663363885400096) (lf 14027399313) (lf 14027399313)) (lf 974951)) (node (node (lf 12013723795) (lf 981870486713761816) (lf 12013723795) (lf 12013723795)) (node (lf 104466155389082) (lf 792710508083281932) (lf 104466155389082) (lf 104466155389082)) (node (lf 12765570287405265141786) (lf 7305793449980110340134) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162395)) (node (node (lf 4228112407) (lf 7527091322972686172188) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 7674638242969750470664) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 7969930297422576746566) (lf 1876069) (lf 1876069)) (lf 3473749))) (node (node (node (lf 1335443) (lf 136348770959384) (lf 1335443) (lf 1335443)) (node (lf 11611234467) (lf 8486484153190006341676) (lf 11611234467) (lf 11611234467)) (node (lf 59928820162573) (lf 7969732112650693017622) (lf 59928820162573) (lf 59928820162573)) (lf 893029)) (node (node (lf 7527046286980775231620) (lf 1116994970222805003) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1532083) (lf 8043735289215570313288) (lf 1532083) (lf 1532083)) (node (lf 51133264076869) (lf 7674728328156437577760) (lf 51133264076869) (lf 51133264076869)) (lf 136904835801273)) (node (node (lf 84022336846697872777953286) (lf 918834384642424856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 860289795624386718) (lf 6493929528659879837704) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241820701) (lf 936849889374634032) (lf 6241820701) (lf 6241820701)) (lf 3522857)) (node (node (lf 1297054836638056464) (lf 900805693153017884) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1646665) (lf 8560172030501967134728) (lf 1646665) (lf 1646665)) (lf 1062977070777794724) (lf 3342687))) (node (node (node (lf 13221601413) (lf 819749699241558060) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 7822338321638029361206) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 972878684648833046) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040911055)) (node (node (lf 7600842271574581133446) (lf 1117004866834595916) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 8486457149184428113996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 47834326425623) (lf 7305703376888051138596) (lf 47834326425623) (lf 47834326425623)) (lf 3227907)) (node (node (lf 50031738724379) (lf 981894675969933336) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 6493974564656153624584) (lf 14161584323) (lf 14161584323)) (node (lf 14967070879) (lf 972881985465417790) (lf 14967070879) (lf 14967070879)) (lf 3391803)) (node (node (lf 12013838499) (lf 981870486714236956) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 5682272791614206427148) (lf 57729259970569) (lf 57729259970569)) (lf 131407143526567) (lf 3441009))) (node (node (node (lf 4899151881) (lf 1116987274916986924) (lf 4899151881) (lf 4899151881)) (node (lf 1062946280693858444) (lf 7822320309438543102010) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040730831) (lf 8560226081394077073430) (lf 16040730831) (lf 16040730831)) (lf 13651122103079349665842)) (node (node (lf 10805715081) (lf 1117012562409111563) (lf 10805715081) (lf 10805715081)) (node (lf 16711622839) (lf 9150566961834990714964) (lf 16711622839) (lf 16711622839)) (node (lf 66526426767385) (lf 828755801064947750) (lf 66526426767385) (lf 66526426767385)) (lf 3244301)) (node (node (lf 33537319477261) (lf 1117012562409111576) (lf 33537319477261) (lf 33537319477261)) (node (lf 97926681079912863791333380) (lf 828753600028393480) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 120960776274080) (lf 1071984267011932264) (lf 120960776274080) (lf 120960776274080)) (lf 3457353)) (node (node (lf 1026915284114751620) (lf 9150404810258172526636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013061) (lf 8560027917512914272268) (lf 119311039013061) (lf 119311039013061)) (lf 8121032807) (lf 3375485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263641554968) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832165) (lf 8486421102795223040044) (lf 7046832165) (lf 7046832165)) (node (lf 14698520779) (lf 828747003898052630) (lf 14698520779) (lf 14698520779)) (lf 16040960171)) (node (node (lf 80999653353768227677749252) (lf 918836587625283642) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 8486484160886587736122) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 6494001599448057430048) (lf 6107603027) (lf 6107603027)) (lf 7986798647)) (node (node (lf 1286291) (lf 819749693805658136) (lf 1286291) (lf 1286291)) (node (lf 4094009373) (lf 130854232694894) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 7969885243834116915238) (lf 122610245001371) (lf 122610245001371)) (lf 3440925)) (node (node (lf 10805829783) (lf 8486322014807327686684) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 891813890416492552) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280612) (lf 8560262136579375169606) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408215))) (node (node (node (lf 872488965) (lf 837755301926486044) (lf 872488965) (lf 872488965)) (node (lf 12550791339) (lf 9150620983040286703660) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082885) (lf 7231871356900223533078) (lf 114912724082885) (lf 114912724082885)) (lf 7315693613)) (node (node (lf 1302673) (lf 109960223178824) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 981894675970048072) (lf 12282388643) (lf 12282388643)) (node (lf 12544308438262509879364) (lf 6272640672762163413028) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 136904768684216)) (node (node (lf 86871553228934) (lf 1116992771199516696) (lf 86871553228934) (lf 86871553228934)) (node (lf 12416589985) (lf 7674521149379438624776) (lf 12416589985) (lf 12416589985)) (node (lf 14832853197) (lf 7305793455477668479024) (lf 14832853197) (lf 14832853197)) (lf 3309867)) (node (node (lf 10805813393) (lf 9150485866255372320796) (lf 10805813393) (lf 10805813393)) (node (lf 40136939708425) (lf 8191246156226359771144) (lf 40136939708425) (lf 40136939708425)) (lf 57731273252903) (lf 3424613))) (node (node (node (lf 1105927) (lf 954857684640038923) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 9150503894947532996662) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 7305766419586253045782) (lf 5436465223) (lf 5436465223)) (lf 7449747505)) (node (node (lf 3288473613) (lf 1035944469373550603) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 1117004865827684428) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 8560145024297365651492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3449251)) (node (node (lf 120407060603027) (lf 112155958018072) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235342531) (lf 7674566185375712411656) (lf 15235342531) (lf 15235342531)) (node (lf 14967087265) (lf 999906881764573252) (lf 14967087265) (lf 14967087265)) (lf 3309887)) (node (node (lf 15235080355) (lf 8412697168098940895260) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 7231799293808627335180) (lf 57730333745161) (lf 57730333745161)) (lf 131407143297191) (lf 3391859))) (node (node (node (lf 900799099506311300) (lf 900819990360948790) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228259887) (lf 9150485882748046737466) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 7010483408616565243930) (lf 14966972615) (lf 14966972615)) (lf 1859795)) (node (node (lf 14027071633) (lf 1117018060974129252) (lf 14027071633) (lf 14027071633)) (node (lf 34638576050203) (lf 1026940568519524438) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368585) (lf 7969786164642314584102) (lf 14564368585) (lf 14564368585)) (lf 3162383)) (node (node (lf 10478164998020239958028) (lf 6715389547731715719196) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 117111747289283) (lf 7674593206973476683784) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806307) (lf 8560262132181328658494) (lf 6778806307) (lf 6778806307)) (lf 3342667)) (node (node (lf 88859811120685952352403462) (lf 837764094462738476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502109321) (lf 828759097855049740) (lf 119310502109321) (lf 119310502109321)) (lf 860261) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 116557292929048) (lf 1335429) (lf 1335429)) (node (lf 1333122666856742920) (lf 8412670155297269645356) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1679437) (lf 828750302432985110) (lf 1679437) (lf 1679437)) (lf 16040878251)) (node (node (lf 112710479126669) (lf 102263641784378) (lf 112710479126669) (lf 112710479126669)) (node (lf 401455) (lf 9150620990736868098106) (lf 401455) (lf 401455)) (node (lf 5839151123) (lf 8560036935707285307424) (lf 5839151123) (lf 5839151123)) (lf 16577781943)) (node (node (lf 1745029) (lf 954857684640038936) (lf 1745029) (lf 1745029)) (node (lf 4228309023) (lf 7305541231908302716936) (lf 4228309023) (lf 4228309023)) (node (lf 999920078253801626) (lf 7969930279830390702118) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211553)) (node (node (lf 12819095707) (lf 7822257242551085383708) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768159698950) (lf 1044936277747367944) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 130307766132933) (lf 3277145))) (node (node (node (lf 4630618117) (lf 954848888546885639) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 8412553067204515938358) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 828755799991205910) (lf 112713566560397) (lf 112713566560397)) (lf 1941677)) (node (node (lf 1433739) (lf 1035937874786959432) (lf 1433739) (lf 1433739)) (node (lf 1515699) (lf 8486484168583169130568) (lf 1515699) (lf 1515699)) (node (lf 14832836821) (lf 7969741127546529169444) (lf 14832836821) (lf 14832836821)) (lf 1711431637323710524)) (node (node (lf 18143619768329) (lf 102260353220632) (lf 18143619768329) (lf 18143619768329)) (node (lf 12752126112) (lf 6051225685288554807304) (lf 12752126112) (lf 12752126112)) (node (lf 1810589) (lf 7674737344151785357360) (lf 1810589) (lf 1810589)) (lf 3457325)) (node (node (lf 1335331) (lf 8412634117704157593628) (lf 1335331) (lf 1335331)) (node (lf 57730333745223) (lf 7969930263337716285448) (lf 57730333745223) (lf 57730333745223)) (lf 108203214782563847118798886) (lf 3359079))) (node (node (node (lf 581639) (lf 94567328825388) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 1026920777310191670) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 7969876227838769135638) (lf 6375989323) (lf 6375989323)) (lf 13577299093589848621104)) (node (node (lf 5435957257) (lf 125353386082390) (lf 5435957257) (lf 5435957257)) (node (lf 7010591510958326464662) (lf 8486529206778466173004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 7969885242734605287460) (lf 66526426882133) (lf 66526426882133)) (lf 3383707)) (node (node (lf 120409073868947) (lf 116554004594712) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 828752500516749320) (lf 1613893) (lf 1613893)) (node (lf 14832836817) (lf 999907981276201030) (lf 14832836817) (lf 14832836817)) (lf 3195205)) (node (node (lf 1351717) (lf 9150611967044938924060) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 8191029985643268849676) (lf 128106595147973) (lf 128106595147973)) (lf 8781695141208057757862) (lf 3408249))) (node (node (node (lf 109960827576452) (lf 954863185889493046) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468971) (lf 8412634134196832010298) (lf 7449468971) (lf 7449468971)) (node (lf 5436448841) (lf 828753601236353050) (lf 5436448841) (lf 5436448841)) (lf 991349)) (node (node (lf 1812127763) (lf 1117019159478976523) (lf 1812127763) (lf 1812127763)) (node (lf 11584825526706189451290) (lf 1117018059967332438) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136354006204616) (lf 891813892429758502) (lf 136354006204616) (lf 136354006204616)) (lf 3293455)) (node (node (lf 990879889489084556) (lf 7822194192156302082076) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377215173) (lf 6494019600652427411464) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876195) (lf 8560181070686570725444) (lf 1876195) (lf 1876195)) (lf 3178833)) (node (node (lf 127005875364007) (lf 9150422824656682041388) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035209) (lf 909828289194442764) (lf 128107132035209) (lf 128107132035209)) (lf 860233) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 286725) (lf 286725)) (node (lf 3288653861) (lf 8412616112101741101100) (lf 3288653861) (lf 3288653861)) (node (lf 8560262142083443769480) (lf 7969885229540465754124) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1117020816129425608)) (node (node (lf 614411) (lf 1026920779927552054) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 8412670162993851039802) (lf 11879702695) (lf 11879702695)) (node (lf 14027448521) (lf 999900282681540634) (lf 14027448521) (lf 14027448521)) (lf 8121147495)) (node (node (lf 1466515) (lf 900805692213133336) (lf 1466515) (lf 1466515)) (node (lf 102816351084699) (lf 9150621013826612281444) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765570287955625001034) (lf 1044936279760633894) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3326231)) (node (node (lf 2080595991) (lf 9150359765465805717532) (lf 2080595991) (lf 2080595991)) (node (lf 7822338331541218279556) (lf 828759097586614280) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007331) (lf 8560262135479863541828) (lf 15504007331) (lf 15504007331)) (lf 3375445))) (node (node (node (lf 1204363) (lf 126450682494987) (lf 1204363) (lf 1204363)) (node (lf 10994520702000933650442) (lf 1035922479141011500) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132727140421) (lf 828752501456273430) (lf 51132727140421) (lf 51132727140421)) (lf 129757540335786)) (node (node (lf 7526974222789667537028) (lf 1035930175722176523) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318457409680) (lf 8486421118188385828936) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569875) (lf 1044936279357980704) (lf 14698569875) (lf 14698569875)) (lf 1693419988264583256)) (node (node (lf 30238650343447) (lf 1116987273641295896) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292335) (lf 6051207670890045292552) (lf 12819292335) (lf 12819292335)) (node (lf 6241869901) (lf 8560081977201117233194) (lf 6241869901) (lf 6241869901)) (lf 3309863)) (node (node (lf 1318945) (lf 9150422815860589019164) (lf 1318945) (lf 1318945)) (node (lf 1035937878814244998) (lf 7674728314962298044424) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1062977070778040484) (lf 3490139))) (node (node (node (lf 13221568645) (lf 1035913683047514123) (lf 13221568645) (lf 13221568645)) (node (lf 33538124849165) (lf 8043681236124437119030) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 882806692101259286) (lf 130305886822541) (lf 130305886822541)) (lf 909415)) (node (node (lf 1433759) (lf 112159246434380) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 954875276960628812) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 8560054952304818077732) (lf 52232775720983) (lf 52232775720983)) (lf 210014640652350)) (node (node (lf 1261056275853262856) (lf 918844280247222296) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 5033746499) (lf 6051252706886319079432) (lf 5033746499) (lf 5033746499)) (node (lf 6376054863) (lf 8560262124484747264048) (lf 6376054863) (lf 6376054863)) (lf 3424567)) (node (node (lf 6644097059) (lf 8412670146501176623132) (lf 6644097059) (lf 6644097059)) (node (lf 44535120437257) (lf 8560262102494514708488) (lf 44535120437257) (lf 44535120437257)) (lf 131407277777063) (lf 3285391))) (node (node (node (lf 1122313) (lf 1035922479140667403) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907620) (lf 9150611981338590085174) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448523) (lf 7674755344256643710998) (lf 14027448523) (lf 14027448523)) (lf 974899)) (node (node (lf 10805715085) (lf 136348770959446) (lf 10805715085) (lf 10805715085)) (node (lf 9076653868811560468630) (lf 1117009263874195540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 8560262117887677497380) (lf 66526426865737) (lf 66526426865737)) (lf 3326217)) (node (node (lf 8043618172539877081226) (lf 126450683002904) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55530505150469) (lf 8781388844198808289288) (lf 55530505150469) (lf 55530505150469)) (node (lf 122060556402848) (lf 972891881070067792) (lf 122060556402848) (lf 122060556402848)) (lf 3227975)) (node (node (lf 15369347237) (lf 7822239236948668891180) (lf 15369347237) (lf 15369347237)) (node (lf 128107668906183) (lf 7969714092754625363980) (lf 128107668906183) (lf 128107668906183)) (lf 7047274597) (lf 3539321)))) (node (node (node (node (lf 286739) (lf 94567060045848) (lf 286739) (lf 286739)) (node (lf 7046832167) (lf 918828887755554860) (lf 7046832167) (lf 7046832167)) (node (lf 12175202411205714526218) (lf 8560262104693537964044) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 136355080077512)) (node (node (lf 1663115) (lf 1116992772206690358) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 1026922976333447226) (lf 12819226795) (lf 12819226795)) (node (lf 941365585509941392) (lf 6493992592248802672672) (lf 941365585509941392) (lf 941365585509941392)) (lf 974935)) (node (node (lf 14161207443) (lf 1026906483658555416) (lf 14161207443) (lf 14161207443)) (node (lf 102816283967642) (lf 101164465954828) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610379350219) (lf 7674728331454972461094) (lf 122610379350219) (lf 122610379350219)) (lf 3195163)) (node (node (lf 6375596055) (lf 7822239228152575868956) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167501956) (lf 7969786148149640167432) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 59930162520133) (lf 8191291226307494019142) (lf 59930162520133) (lf 59930162520133)) (lf 3490133))) (node (node (node (lf 1597587) (lf 774704907143184412) (lf 1597587) (lf 1597587)) (node (lf 12550774955) (lf 9150566939844758159404) (lf 12550774955) (lf 12550774955)) (node (lf 51132458639373) (lf 8560027923010472411158) (lf 51132458639373) (lf 51132458639373)) (lf 893005)) (node (node (lf 81605370723245044590002182) (lf 1116994971498381370) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466531) (lf 8412670170690432434248) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400632900) (lf 8191237162221244547104) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905708339416)) (node (node (lf 84023517438318590189256710) (lf 954863182198259736) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819308721) (lf 828744803935240200) (lf 12819308721) (lf 12819308721)) (node (lf 6241755165) (lf 972878686393663536) (lf 6241755165) (lf 6241755165)) (lf 3162411)) (node (node (lf 1297054836638023696) (lf 8043681221830785957916) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 44535120453701) (lf 7453376393276635529224) (lf 44535120453701) (lf 44535120453701)) (lf 1892455) (lf 3514795))) (node (node (node (lf 1351813) (lf 819749699509993516) (lf 1351813) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 8043699250522946633782) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132620) (lf 999900282413105174) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040911023)) (node (node (lf 1187857) (lf 1117004865827602443) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 9150539935839179931724) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 65427317907527) (lf 7969786163542802956324) (lf 65427317907527) (lf 65427317907527)) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 1026930672914726936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 828750301493461000) (lf 15235326147) (lf 15235326147)) (node (lf 122610177917086) (lf 891820490707484740) (lf 122610177917086) (lf 122610177917086)) (lf 3440955)) (node (node (lf 15235063971) (lf 1026906483659030556) (lf 15235063971) (lf 15235063971)) (node (lf 57730333810761) (lf 6051207673089068548108) (lf 57730333810761) (lf 57730333810761)) (lf 127008828350631) (lf 3457393))) (node (node (node (lf 79791760533807327459983364) (lf 837769595309211702) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 900822185827434554) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 8560262110191096102934) (lf 13893198023) (lf 13893198023)) (lf 2023651)) (node (node (lf 11879456905) (lf 1117012563684425818) (lf 11879456905) (lf 11879456905)) (node (lf 2039993) (lf 8486529211176512684116) (lf 2039993) (lf 2039993)) (node (lf 12691760790363645214744) (lf 828759099599880230) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3260685)) (node (node (lf 51129505521677) (lf 1035953265466703896) (lf 51129505521677) (lf 51129505521677)) (node (lf 97926681115941660810297348) (lf 7010510420318724866056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 8191237178713918963774) (lf 1859683) (lf 1859683)) (lf 3162443)) (node (node (lf 1368103) (lf 7379535393577343860780) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 828753600296828940) (lf 128107132035269) (lf 128107132035269)) (lf 860263) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 102263909990424) (lf 1106053) (lf 1106053)) (node (lf 7046733833) (lf 9150503889449974857772) (lf 7046733833) (lf 7046733833)) (node (lf 14698537163) (lf 7010456384819777716246) (lf 14698537163) (lf 14698537163)) (lf 15906660555)) (node (node (lf 81000833945388945089052676) (lf 918836587893719098) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 9150566947541339553850) (lf 16040583343) (lf 16040583343)) (node (lf 5704933443) (lf 828753601639006240) (lf 5704933443) (lf 5704933443)) (lf 7986667575)) (node (node (lf 1745043) (lf 837764092583575576) (lf 1745043) (lf 1745043)) (node (lf 1564735) (lf 999906877268279364) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 8191246172719034187814) (lf 120410684874907) (lf 120410684874907)) (lf 3490077)) (node (node (lf 12819112095) (lf 9150404801462079504412) (lf 12819112095) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 936849886690279432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076771388835266596) (lf 8560289158177139441734) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490135))) (node (node (node (lf 2483101701) (lf 900805696441352220) (lf 2483101701) (lf 2483101701)) (node (lf 12550758563) (lf 7379535399074901999670) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323595) (lf 7969741119849947774998) (lf 130306155323595) (lf 130306155323595)) (lf 7315497005)) (node (node (lf 1433745) (lf 981894678989979720) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 1026930672914841672) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262711230532) (lf 6494001601647080685604) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 893021)) (node (node (lf 100065692762246) (lf 900822184887795736) (lf 100065692762246) (lf 100065692762246)) (node (lf 104465954111648) (lf 7969669054559328321544) (lf 104465954111648) (lf 104465954111648)) (node (lf 14832853149) (lf 7969876242132420296752) (lf 14832853149) (lf 14832853149)) (lf 3326251)) (node (node (lf 10805813393) (lf 7822338307344378200092) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852103) (lf 8560181037701221892104) (lf 48933703852103) (lf 48933703852103)) (lf 61029808365607) (lf 3457381))) (node (node (node (lf 73735) (lf 954857688331354156) (lf 73735) (lf 73735)) (node (lf 130304007577771) (lf 954863182332723254) (lf 130304007577771) (lf 130304007577771)) (node (lf 6376005711) (lf 7305793441184017317910) (lf 6376005711) (lf 6376005711)) (lf 7047094321)) (node (node (lf 5435957261) (lf 1117009264881107028) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841255) (lf 8412697194487219961932) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038389123694614) (lf 7305793448880598712356) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3482023)) (node (node (lf 120409073885339) (lf 1026932871938015256) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161633475) (lf 8560009900915381501960) (lf 14161633475) (lf 14161633475)) (node (lf 14967054545) (lf 1044942878038360132) (lf 14967054545) (lf 14967054545)) (lf 3350935)) (node (node (lf 12013887651) (lf 8486484144393913319452) (lf 12013887651) (lf 12013887651)) (node (lf 99135754527527676485877828) (lf 7453160222693544607756) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 135805189808295) (lf 3506547))) (node (node (node (lf 900799099506311300) (lf 918834388602028086) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 7822338323837052616762) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 6272631660065350516762) (lf 16040714439) (lf 16040714439)) (lf 1859763)) (node (node (lf 14027202705) (lf 1117018059967332363) (lf 14027202705) (lf 14027202705)) (node (lf 11584834534455804051498) (lf 1035947767908483158) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 16711885013) (lf 8560081975002093977638) (lf 16711885013) (lf 16711885013)) (lf 3211535)) (node (node (lf 10805813403) (lf 6862963500321660567580) (lf 10805813403) (lf 10805813403)) (node (lf 125908377182403) (lf 7969741112153366380552) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024067) (lf 7674737355146901635140) (lf 6913024067) (lf 6913024067)) (lf 3440973)) (node (node (lf 100617059360931) (lf 8043618180232095678508) (lf 100617059360931) (lf 100617059360931)) (node (lf 128106595131529) (lf 7010555458514021908492) (lf 128106595131529) (lf 128106595131529)) (lf 8121032805) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 9060401176) (lf 1597573) (lf 1597573)) (node (lf 1333122667527831560) (lf 8486457131592242069548) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 44535388921925) (lf 8560009908611962896406) (lf 44535388921925) (lf 44535388921925)) (lf 16040681643)) (node (node (lf 112711552868493) (lf 981886982677020730) (lf 112711552868493) (lf 112711552868493)) (node (lf 401453) (lf 7822338331533634011208) (lf 401453) (lf 401453)) (node (lf 14698586323) (lf 8560081971703559094304) (lf 14698586323) (lf 14698586323)) (lf 136356019617974)) (node (node (lf 116558702723204) (lf 94563771711512) (lf 116558702723204) (lf 116558702723204)) (node (lf 11732412989545260630046) (lf 7453115184498247565320) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 990912328639266970) (lf 8191291208715307974694) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244321)) (node (node (lf 14966579355) (lf 837755298369716252) (lf 14966579355) (lf 14966579355)) (node (lf 113812943986883) (lf 7969849198544423469064) (lf 113812943986883) (lf 113812943986883)) (lf 130307766132901) (lf 3359067))) (node (node (node (lf 4630814725) (lf 954848888546885643) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 9150422830154240180278) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 828759098526138390) (lf 121510062301381) (lf 121510062301381)) (lf 15906676941)) (node (node (lf 1695883) (lf 1117002667811340360) (lf 1695883) (lf 1695883)) (node (lf 1466533) (lf 9150566955237920948296) (lf 1466533) (lf 1466533)) (node (lf 14564368581) (lf 8560036937906308562980) (lf 14564368581) (lf 14564368581)) (lf 1941725)) (node (node (lf 48930482233367) (lf 981886979388424216) (lf 48930482233367) (lf 48930482233367)) (node (lf 12349472928) (lf 828747002958528520) (lf 12349472928) (lf 12349472928)) (node (lf 14832804045) (lf 7969885249331675054128) (lf 14832804045) (lf 14832804045)) (lf 3506477)) (node (node (lf 2617548835) (lf 8486421093999130017820) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 8191291192222633558024) (lf 48933166964745) (lf 48933166964745)) (lf 131407277777123) (lf 3408231))) (node (node (node (lf 1122439) (lf 981879282806915083) (lf 1122439) (lf 1122439)) (node (lf 130304007577765) (lf 1116992771199778870) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731147) (lf 8191237156723686408214) (lf 7449731147) (lf 7449731147)) (lf 1657384043480219696)) (node (node (lf 3288604689) (lf 125351037157387) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925158) (lf 9150611993433217990732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603545) (lf 8191246171619522560036) (lf 48934106603545) (lf 48934106603545)) (lf 3178761)) (node (node (lf 6862900449933387776138) (lf 1026937269984591896) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 46734412161093) (lf 7305649318299359805448) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832836769) (lf 1044943977549987910) (lf 14832836769) (lf 14832836769)) (lf 3227973)) (node (node (lf 6778363941) (lf 9150620974244193681436) (lf 6778363941) (lf 6778363941)) (node (lf 110514274869385) (lf 8559964867118130970636) (lf 110514274869385) (lf 110514274869385)) (lf 9076843046387410583718) (lf 3424633))) (node (node (node (lf 1138699) (lf 100064618528822) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 8486421110491804434490) (lf 4228243495) (lf 4228243495)) (node (lf 5436448785) (lf 6494019610548032061466) (lf 5436448785) (lf 5436448785)) (lf 958565)) (node (node (lf 3422740499) (lf 1117019160754192486) (lf 3422740499) (lf 3422740499)) (node (lf 11584834533905444192282) (lf 1117019159478976598) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1794139) (lf 909828290939273254) (lf 1794139) (lf 1794139)) (lf 3326223)) (node (node (lf 2214846491) (lf 774704903586414620) (lf 2214846491) (lf 2214846491)) (node (lf 125907571875973) (lf 7010528434717234380808) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789635) (lf 7969930296323065118788) (lf 15369789635) (lf 15369789635)) (lf 3211601)) (node (node (lf 819750800901554310) (lf 7527172396562072010796) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8560262142083443769540) (lf 936849886958714892) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 136904835916005) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p26906 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c3c247618eae1d823cec7c70f391c863e387208d971fac365475d8fd61d7235ec7f90d791fce3fb86bc8fdf1fbc35e47ed8fda1af23ebc7f50d791f4e3f986bc8cdb1f5c33646d18fa619b200ac6d100291b3636680148d971b2c00a4e7d80c639f2707c08d1c1d37360328dcc8837023c20d40ad811202b2054c089015107fe03181fe8407018c101420180c60802102c063040908e60468238874b01941d2413b80c204ea03dc05f00f5029e04480a6814b022405240ab811202aa09ac061026901de02f80769b4f022c6d34161811605820afc08b02bd05960458164874f01941d343a980ca0ea26f7c3511bdd378e0788de29d8718fc3604ec1828606aa75fc195027104de03081369d7b1624019473d8fa21cf275dc061020604da75cc0e70112029c6dd80a49d6f157c36043ab80ca0eaa3d5c63d04d11d563d587548eeb1d5c3ba470d8fd21c3275ac08101aa091401d80949d6700bc1c64e5380be394a758c0f3050e0a9a757c19501993ab60e481ec8e6302d405c854e8df71cc411340af8df602ba039c04100be01ca755c0451bd138060228e009d5303dc23580cc9caf395c04c4ea780c2394a03ec04700f93a9618c893682cf022c08281669d471d8c36f4e9380ae021c3698e929d4319f46d84e9f8eca1dc63f587709d3b023414280cc9d370f1c2404e998172032c1534e97806a0262749c45300ae0d1c7494e9580ae3a4e1dd83989d23395c04a46ff8dfe02ba747c057027a04ba746c0b5018e0a9a745c2d50f011bd637a80ae8fab1fc43ea866c9d13015c01c83cd00dd38fe0578e3f035d39a61448e689c9300540578e490d951cd63d587349d0f01840d181348ebf1f643af476b8eae1daa72bce57015d1bde37b80ae9d0b0b543764e3980c638e2111c08504453a0e39587e29ceb19f473a474d8fe21d3271ac05f008638d2736c05f1cd93a0617482e09cff1e143ab86f28de31cd43d586f09cbb0224074825d1cb939f614381fe9cf71a9473cc6bd0fba1fc43f7472b8fa21caa73bc0b50182394a353c67d092a13ac29286a68db31b643c74e39850e38e273ac6850d4939ce3ff87a18fe21e82738c3e3091d1f7e3f087de8dfb1bf40574e6f8f2e1ebc40247898fe21e22736c0ef1ca539ae0dc833c9cd306741964e678bd2370a732ce4d067d398e154831905f139360738e4c9cab11b40664e4f81ca395271ec0b5017638f2398c0af1c921cc2397c7e90e5d1c963ec87248dc71c7c16ac7d90dc504e60308138826701840d082d5026501ce0728072826301640578e4f02611d2e3fe874a9cc303241964075808601d2375c7eb0dd5371636487fb8d7a37143fd4e5f9b561ec2393c5950cda1c9c3d84e5d8096029272dc7eb0e6139660dc833e9caf1bd43f486e89cab022402080a48da71dac05786d30dfd1be637c80ae8ecf1f643b34de3808a378a729c04300e539460478467019904b609680ae8e071f643814e4f8e061f6437c412d8df61c140964e4d811205ec71e47018fd21c02388c7c70e211c3e3f5870e9c9711c42a747638fd21d8a724c7eb0ded391e38d81aa9c8b02bc71fce3f0e35058e04581628267040c09947278ffa1f4a367c6cf0e4d390e07482a687eb0fd403c4e418116042c0b34e3f8fd21bd271ec049014938ee03182931c7307240ff407980be01e23e7c0630526072410046d78dae1f3a71bc6850d8e36b435143f1808e0fc271ac0ed00e538ce1be84c29c63022c0b34e2f88ea153a6d8c6851b611d261bc86db8a7e130a0eac6db0e91074e0e981d50cf502762a0809c9c5b180c35746a789621e3c35386d98db21f92715c14d02e11b763ed86dd0ff638a634286c89c4f1a6c17686b29c4b37c40194e238396012c0f64e218d221b223a1c7fd0e85387e33e86a69c3b14d43604e1b82560b3270cc7150f171f843c5479f8f3e1ff438947098db21c2270bc7a70f5e1d4270ac7fd0f3d384e0dc856c8dab1b543a382cc8f271e1c0dac7fd0f2502760da809d02f9384609584d49c1f0a3c11c4e0d8c7614d420a84489c171b1432c87fb0ffa1f22704c5a50d7e130a703c68109b6124c2574e05803600bc1c34e03839a072c1874e0180be03bc0394dd586a237526ffc5e70be62b821dec3bd177a0ee45d943bd9bfa2f041de8bb09bfb0f3c1db8bb6874701941d1407580be03b403a47058f8e1c126fdc3a50b8317042e4867a9bf30ab41614df7817e03140194df58cfe16646f9c6bd0f6a1f843f94df1839a073c33d4def80ca11bc1d14ded88f203326f5c109095137a60768de780be01ca6f2c103023d114629d84509bc7017c1fe80769bc313ec35a4ddf8c861b026eec60f0c161a6433d4ddb80be0fdc03b4dd989021d8c3f4877c9baf0a2c3284dd5811e11bc20d4dd38ac21b026e8c5530d81373e2aa86c087e3017c07883f100e9373623483e50745372e0f581e3006537262a086c09b8f1af43cf8dc58ffa1fb26e1c67d0d4a16546e0c7dd0f671fc43d94dbf849236f635e873d0fa21fd26ddc6431b7314ec3604db78cf219c40cd819d05c136d6243848d019936ce33e86850bbe178c2f286451b631a946d7c6c71b5b1f6c6d5c7fd0ff536a633e868909ca1a9a6d3c11302c1369633a86710bbe176414a81fe9b4719f434586a69b43128425180329b3f12642834d9d83e6086a351c67d0d45) (q (ReplayFast.packedGroup 6 0x23521c7c8bb071e3d1446a87a3010e020441386c109d2302221dc43b0d813d8e7c184b69e8b1304747477b8c6a02040428f44871f232c1c7877b0a5e3d8a3bdc8cb071e18bc260835d010e0204219877b0e323e044338f8d8c7a1b027c0c08301023e0418a8f629f0305cc7b1438f91960d7445d8087010223542958f810c5e10ca1c2c385003e0e3a7c5c7d70dae197a604c43b088e30227c4c0eb01513e1e1a583869f0b19dc2d54f838f1e1fca7c0c7770f16381e70388e09eff14ac74788ca9ea718e436047a38a463d4c29d85310f46232c475878b06be3dee24a84b49ee7055c75c4f5f8f121ecc2c98669095d222e04180870922127c47588e10a1b151428647138bf639d2285c50b0d761c4c4758f5f11aa14ac29688cb108e3dcc7bf84910cea129c2528f7b11e218fc44587dd1eb5222e405807f0e9a1e2444584b3114e0d740ab85ab009e380c0194f7b9efe12447b9850b1ebe235429588cb0e2623ac7bd87dd0f1212cc1ae8363117612247064f7f9ee6142c7af88d50a5a211c29588cb0e2623ac29186bb0d0a3dfc4788f810fba17dc3514f818e9a222c4538157082a147a7bfc50b1ebe235429588cb0e2623ac31f8f6e9efb150c7144f7b9eb63dce7af8f8111a93d7e08d850b1c67211c29788cb0a463a3a389c50b0a5214947bd450b810602047af86b90a1605cc7be450b8e26020c7b988eb010e385428581b711aa12447a987150fbe38ca7afcf7311d63dfc36085391ebd3e0627588269eff3dcc475867d0106021c35f863d10ce3dfc3f687d31c2a1f7c0db850b11aa1244719ce331ce93dfe18a8f7d908e3dcc475811b1ebf235441384eb1ebd3dce7b98f6e9eef0ab47bac22f061d3dce7b986850cfa3ddc3e987df1ee93dde7b98f770ef2021c040863b0c7218f446588f110ce10cc18a83651ef7211c7bcc11b11a93dde34287e51eeb18e447885f30d493dce3158f6e9ee315f43104f6f8a621b02445c083010a398c17d888b062e0ba47b6c1b906753dae18b830a9ed314d420a85189ecb14dc7b24f678e2e1fca7b2c1570a3538261be8e089ec7046c4234f618f1e1f9470f4f5f8106021c0db84950f463d763c584b09eb71a1470f4f598b0215fc0194f41893e14620dbc5251e8106c60db81b101993d5e0d385689eab18ac3604e338bf217cc45d88f109ea38ca7a9c083010e148c298853911d63d0446a4f51845e188a7a7ce790d453d3611783089e970c544338f49845e3d1e15683089e8b077c1274f438fbe387a17fc2a906320bfa7a0c4950a153cfe04480e7019902762a0809d019a02240be4f3d8a6a147a79dc34907b60e8a79cc04d014d1d562c18620863f09d437e8755063d3cde06a8425007a026279ac039076a0e64799cea300dd34de69b8d3f079634d269bc3b5077e34da798c041014d3cbe0cd810b02bd3cb62898da69e5702e42c18ec69e530a241534ee3812a3b8c0d54f2782220ab40af4ddb808e376a378c105032605dc0af427986923b5a0e1c27903861bc2792c0d7007a10a404c4edb8c723b6a791c15f02c6044c28c4f21854e032c24743fb87f601ea78fc1a102693c7607b82a69d7b162c75e4f1b805e041c08483ab0b97172c2e8867a9e33040c09a4f1789fe153a78ac1031d0d3c4e244807686ab0d541a9867a8df7021413d86fb0dfe004c3b583968df7021413d82f50df53a5e1308e969e2312542834f0f85560b0a786c3e900ed3c2e23a83aa9e130f741d24f0788ae1bd2782c06103420332781c035078e10a4780c06f1dff3a1404b4efd8c76189a77dc0191bcd3be62be85a49def0a2c1534eaf80c23aba77ac3e500ed3bce02480a49de3116437a4eef864a0332754c289034a3aa2776c1a51bd93bae08f810705853ba63288ee78b06189a772c343072d3b8e375871c9dc314ac35e4edf88f23b1a6f6c2971bd93b7623a83a89db715f43134ed98b06177a76bc47507453b5621480969da711a41d14ed187ba0e8a767c2630d813b363a587ec9d9700c41c44ec99be207b2723c6f51c8d3b1e14b86509d8b0d241d54eb9855a0c3a74dc46907553a5e22280a89d2b18f41334e938c5a1e6a747c63b0d81395e31f8dc89bfb16841c54dfb834204e23fec0eb088602a23fcc34907151bc604a86f104491fde1a7834d0cf51fd60258263088e02a23f8c18b0de91fbe252851e85cb01240bd8eb885bb0b7433982e48fd7020472b47e980ca37ea3f0c45b1d251f6606e8e9a877b17941de47d183023a3a3e3c4551d291f0e0408e968f830f446fe406f80ae01ba2cbc67f0b2d02660408098844b0214112414f8106053a1ccc05d073102560408094881f021c207439780ba0e5a1cec05d07390e6e02e839a83eb016c0fa412f80b204ba206c0870819025e040809689671a0425944b78d0212da25ac681096912c634084b0844f021411346a58cfa1a92354c67d0d5112be34084ae8b3319fc2cc45938cfe164a2cac67f0b291ed63f087c08e8f1f843a347af8fc21ed23cdc7f10fdd1ce63f887388d9b1f64366476f8fb21e6a37ac7e90de91d663f4876e8ea71d643a947418eb21d02396c7590e591c663ac87188e171d6438547a78f5e1e9a3cbc7af0f2d1e3e3d7878e8ef31ebc3bc47178f5e1c5a3dec7d10f851db63e8876c8f6f1f443db46d18ffa1b423d6c7fd0f791d5e3ab87ac8f0b) (ReplayFast.packedGroup 6 0x18042d24be18b4e19dc1614bd98d0236f25eac1df0b312dfe13280bd017602c419682a706712196047808b0a6e1472430c86117b2107c5ea48618842109462d485d9dee0cfa42bc59310a719a425a466d8cda21463c784ae909f14ac5f5484b8c8a1b1a419c08f011a3b6a417c79b10231f74354453f8f1212c2132c2ef109620cc4288265109e305c417853f06261a2c7aa881110ae239c430852919692046189852d1022053433e8b7c90231a2c047808b10c2147442e854309ba219a29fc82f06261a2c33e85231022215c473853f10c2214c0a6886516fb1af43a98e6290cb023c046886490232df4275881096fb148c7b0881110da2172432c6331db621925b4c68519692d2e044808d0c823ef258cc4f509852146419885104cb099463988358a723e32419c2ef109620cc4388c17106a2c646394b2b89ba2faa58cc68b11ce14e444f86c10a520c543158cb490673ed460b8be1058220cc5f4808b011a31dc05e802903fe0cbc19a8be4906702f401481ff047602c40468c7f198620cc5b48213054e33aa419c089011a08245be8b2b16320cbc19a8b7f16960b1c0b58832998702c477d4c7f847602f40588089011a022c63f8be2982319f418c8db097c302f411d80b1054e02f405d8be119192fde345868711192fae7a187d297c302241988be105ea2fdc1608bea96fb08241038b7c97ef090411e8bf697d3023414f8cc297cb30445f4883297c32f941608be098ff09141538c7e97cb02240458241047a2f925f5cbeb047e332a65ac67d19693316153833c991b0cb419e4be9811202345f4816b191932d673c8c7b8bf61a92611c7d30fbe3d6a608ccc518460b1c65a48ef892a12c2473c08f011614cc60848db8d2e386a436c49309be12c2425cfb5115e21b460b884b029a23bc46d853318e5236e4578fb510da305c425814d11de224c047808b0a3a147c47385430922127c46d882d18f314b434b812b09be31d626a8793096131ce0138019023d305e29e8089011606e40be4be1811202340458be118ee08fc63c4c11893e147a132c2c101120234045826504d60cd459ec6bf02f921b61608fc110da02c40448019011a022c4168de7182e2f8463d8c1118ee2cf411f832f066204f46394c17811e02340ef8b419db623e2436c89310da0c64058808900320234045882d0f560cbc19a8c171bce31d409e8b408b7f16fc33d4fc38fae1b5c32c4fc18632224a7dfc7d70f6e164a7dec1e704d51f9e16687e70d493ba605f80bd011e023477486248ff71fec3634fb98d163ee236ac6d510013eee12f82a69f730b3470f87e783aa1f9a766c14d1d9a0be2742c03500de3a143e14fb78db212c27dac027017604ea7d9c6d70fad3d767ae87d29e9f19f47a74fb1851a07441004faf850e3ea27d6c6630cd2134a0ecc1d703b219ea7d5c08504e21bf27d4c1c904013c261a48f089f4f021c22e86f49f4b08646834fa385b204ea7d0c0e904aa02a27cfc19d1f3b0c140af4f9b8d1a1b1a21dc53b08753e66079819901993e5e23b83a89f2b0a141534f9388d2123a7c8c28504a63e3e0e582389f0300bc6048da1023d3dfe316880a9ef317cc2cc8dc10d493cce32d8e738dae1f8a3bacf33072d199e7398508802b1dd400a42d1841a30da164c2c90cce0b427a5c0350842025a7a2c505081938ce046828f0199386631d86229c0f0a4c0ff4c098b0a23f634e867a91e30a94321809f04d123ae13881c1047a0892470c19b021604ea3d1c46f0f4523561828e0e9197098445dc0e90151229e19082b30611219e18c8da31b5a1b22423c2890659209e19f8ea90ad9202e2b885948ef716f43d687b08e4f15c4393473d8a721b02285c53909850e3e082815e849f093c3bd8847062a202c31e8866849f0e3c127871701021dec423808302e5093e1c78827049e2354340850b10161fca285c24f11aa209c45d873d0a1618b431788f1119615f41bd85a48a17142c47e8605114d22ee35c838f0ef6211c041808109b2238424981731c3212c2127c50b11fa13dc12788bb0a7e18bc46548bb9176229e31688f0849f209c1c7880b0fe6209c39f824e871f1dec719424f90160204042867f0d0223c446a857d071e07740f3824f10cd0e3e28588fd0b4e16ac30284bf071d202e3bd88470a1623f4405807f062a0c4c43388a705de3d2c156822f05860c94187804f03c2041401981610b12106431348278ef6211c31586390c7623c4465867f0a5e1fcc31e831510cd1dee29e850b11fa1dec405807f104d22ee39e850b11fa18e41be8605098619d42d2477b8a1623f43bd88eb0106021c0dc84f711c223543478545036e1e9c40286c905de222e18b833a8ef714dc3bd86c08fdf127c3a4477b8ef618f429b850b11fa202c03f886711160c4445382ef022a04640ab82ad1bf20c3c0e5861b0fde00ca445c67f0c5618ec46588bb0e82222c35e48bb90ce18ac28588fd01060204042824f049a077414c82ef05860cfc19c8df9055e05ec0bb8e0f17c5222e2958f788f470d441d2477b8c7223c239ec8bb0a1623f4405807f0f461dec433873d062a211c413c1b905de15b42b3833f1d520cea3d2c6410d811dee45d87a31f191cf645d87a3071e209c478873d1812235239ec4c311161e9439e877a981318d433f8f7f06c63e0c703482791763d4c3d1c5390f46))) (q (q (ReplayFast.packedGroup 6 0x2e545db86ad176a15645a980e100c22ccc0c0806316e62c2402a8395025a23943428e750fba1f6c6d586c90d8a09fc163845902621be400780ff02021c943ea85b703e904b626c805f038a01940308b3300c62dcc5ca8bb50ab22d4c0c080e1176e1ab4096812b0502223c02f806505d22e52140c05f038a01940308b3309b2018c5b98b95176a15645a9818101c22edc356812d075a13f425f8ba30d121a8c3ed8dab036a134c24d805f00ca018c5b9839305021b121c9c05f00ca0184599812500be01945da839501c21b1422c8392872b019402f808701062ebc28a8b428727017c0328061166606040318b73172a015437c82c116be00fc0df86cc825b0154404882b103e1a2473a87db1b5606d436486c509a609fc1638459093a04b20e2c3ad00ca018c0e2835d078e0f341da839509ee14e425c839309b2019403085570ac63194658813d1056207c34486a30fb606d426984991042146436080c5016610dc2474395876a0f1c1ae83ad018a02cc0328061072a155c2b1855d18ca32c409e881d0d820d8c247863f10450e56032806307273f9468981c78582082466d41c5962e155c1d68065004a005c0e28c5f1fa6354a0e2cb170aae156465685511cae136466b84f7097e207c360882b0cfa1a2440480d900ca018c03080550c5633646bb8c5b1a1e0f041ca8393099a1a8c3f187db0dae07140e3828104e6197266cc62b0d120eec1e986a30fba1f6c3d981b51f5a164c31c882299af0eb4032806305821b046578cd9077634341048cd699b3018c687820919b132be0128017071618fc1c34cad875a0194012801718be32ac1dd8cac962f0eb40128017162e337c1dd8c5f1b02158c6574cdf80ca009400b8d7b18bf12fc1c583870c7e3faa58bc06500c62c5c6ae8d170582082466f4b1781b2395c26c83ad00c6018402a83bb0782338c2ae8d1f09ee12fc40f88091056317c58b8d551a220e541c98689099a1a8c3ed81c5038e09fc1398d6f065e34e268fc0c50166347c6c48d550d5a1b047e6c48f1bfb18fc3074d1f804a005c1c58ec3070d338e0318d811a3e366c25f8dfd0412338a72bc3ad004a008400b8fcd097e0e2c1c38e57023d3f3603280611f9a0eec6bd8c570ab23f827e6cfcd1b02316c2ac813d19593f362ab856318be04f465746fd80ca018c68a8fcd1a251b3e36783d107a63652367cd8d07aa36420e3c181015e1bf439086cf030207d409581ae838b071c0e286d09fdf0ecc5d34fed8af6169a7f5c021002e372408f4fe98b7219445e14fe78c1e18342bd85aa8bc3030c059860f0c820a9a2eec5e10cde1772638c18118e13f966ac8fe3876a354a6fec025002e37f27f0c13d19553f7e34286c49fbb10543104fdb868e10327ecc5330d813f5e7e98b9499871a5c2498cc309653f5601c806f06da1d743704bd58c6a2f52091c127024639227e9c3bb078e353a7e8c69b05da1ac27e4c209041a3f2419a8cce9f9f124c2574f358d360bac7de4cf386863cd265dc06500c6017c5b98cbb042633ca7e6c06500c6017c1db83d116e53f2e1038209171d3f26030805f192330b45b1813d19213f1e031806100be2ddc64dcc37027a326a7e2cb99027e2cba652c13d194932a61638ca899430194030805f18922e5409e8ca09f8308341048cc89f0b19040f38f8505853ef6031806105560b8a7dac06500be2e541068d2a9f0f1b943b483bb072e00240374f618cea19e40ed4f55833604d27a1c34307620e5a1fac04707e90e9623b83a48e670d2c20d427d807609f40e082410d9a1ccc1124efb84ee035437c4ee78a2638c2759c1d303fd3a6e02c818f0df939e6198830886b30d6433d4e1b816602c41a58051006536c628a8dd499d701441c4838d097e101a48ac179071d059e0b3817c92072454049890299971f743d98592987b1a1c3514bf7880a3a6c2044be5808601e23a4c4f90e9122be29e8568915305f402480a8912715ec5f2488d8ef21ee2443c5a70b4a014c7c3487d86e60dfc019487580363aca438c08f011a3b9a414c26516fe22a44498829111a21c444388af0ae218b4044808d1efe164c0ee826b0c860b0c43c867306c20d94359887509f221f2457cb7f115220a443888870c5a22bc3d987cb04ca02f405d832d117b0ce414c865a90e32d2c5bf48299f6a099445e8829017a21c405d808d0116238c0958c3d182a0bd41968c4491e72db467d83b519f922f65bf88a903e61a540478089011a18f4313826904d618942b7829903ba19142de87c50e5a086a449cb7f11262d2c304489391262fdc4548b7f117a1a943ee87b3011e02240468edb0c7a189c479826b0ade18b40ee8594917b22a405e802903fe2dfc132808f011a22f476d8ccb0c5a221a665c8af011e02240468edb0c7a221c134826b0532077432d8f7f16831ebc3e648af811e023432288ae912722a405e802903fe099447f8893117b07cc68348af8c7a1892454c5fb1152179413285fd0bde23fc6f088bc9153023c04688a90d3217ec2fa8b40915317ec13285e50d622dfc2fa8b4b11f121c613288710bca17bc2fd88a9115e229634c86b090e3332c0ee8b7f10e2023c0468b4b114a18b431e86250c4e19142b785830b2a22a43d8869503e61eb42de4ccb96fe0224046863d04d5330e3c38c7f836a135263bc52d10d92fa629d8e8e97cb) (ReplayFast.packedGroup 6 0x4921dec69d0af61762094c12907791b3e0948bc10f822f1a094c1290d9d17f62fe85fb15852d16579836515c12d0e5a0865a966b044c7734b3180be03946f64b2181ca3cc258ec0431bc92c5e4bd898306ca25f2584c1cb03d923be24f851a9013067c1c747eb8a5238aa3bdc58700651db61a48ed28e4b0d1420f840c874b17141d2425b8b42014c0f6825b0b6d1bf611782668da7191c36388010e8e1ed4165866b0b791b362b88f7f0c8e1dea052c04d01491ab6041805d098a062c3698f428cbb18cc2c945e18d0e15c466586a48b7718cc6e14553841a084c61044d38a4a125425743d78c5a19621cec6c51b5a387a1c9c62d0b310d7e5bc8b91040e2d92172c51502c1088e11187351f5509f6254867a84e71c840d741c7886a123a0dfc18f09a204ba092c125078e0f346c841259aee0f4c6be4055837e019465d8209199900960f38822802b0964052400f838e009413e800f00ca018402f8055072600542a98437024a2e8c5a98b330ac61b040c78bb105ca115c58e803d01ae10a419a8b8b04e61fac32a823f177218545c04125886e0eb4030805f073a2cc45a884d10ac61b0424e835f024a2eb21cec05f073a158c1d98b570d5a10dc1d686c10a860f5a1cec343075e118406280c300be01542698b55031e13441728b21066a2e342dd876b073a16bc7f445bb810209cc06a86fe8aa700540e3802504fa019402f8b9517262d3c1d78563172d005600783ad086e069c2a180150ad1134e030805f16620ebc59a449d87723fba1ebc6bf09a615a21afc05f0042005c35684f7175a234c08f836306be14f446e8ec3118d0e4e0e3802504fa0eb4032806300be2dcc5b68b71075e0ecc5ba839316f1071e13e83ad00ca018c24e83d7078e0f340e38cfd1a2634641c9c6ad0aa6134c36041c784fa071c1c985b78aba1b021c9c1c707ae0f341e3849d004a09f41d680651ab2364416083928aa7008400b84bd0a7a047a1c9c6ad1fcd071e1c983d7078e00941d680c5016601940e38fe487270f5c1e6849d0726030c0598065041a08246a08fbb19c10e4e13e83d7078e12741d686ad0bc20e4c269c0c501663f321c9c06507251336122809887af1274012827d001e0eb40328d4f07ae35dc1e98d7d0d5a1334655855f0d8201940318d0d0bc2083469a44cd80ca353c6be86ad0a86069c27e84bd0ad10f5e0328025093a018c6868211004a1274032806118ae09f42b18cab027a11ec6a784d91afa0f5c356876d10561f8c354449d80da00941da800f093a134440f449d80c601846238c3505820824614449b8c8e16ea07fc6d90d51009613e84bf075a09f4012801701fd09f621b827c887f1a2470f443b8042005c08f44378042005c29e8539023d09f6007827d0a8615921c9c20d1a790a061068d2e826304c46bc83d51af904c61e583cd1b2904b61da83c1077e361a094c3bf07760f046cc400f875a003c098812907760ed41df8281025a0e4c6b383350ad90e4e1d683bb076a0efc14080c5018602cc21f848e85030a046c285531afd04b60988129001e04b413ec3ad0029071e31d848e825b0efc1dd80631a3a08346a14129801e04c4032812d0dfa04a41e881c71ab104a637e80650d9e0eb40308055004a005c6ad8c631b1a0f1c06e8d7905020b042b68cdd006e1b042ce8335071234fc20e843b0c86111c1398d8b180e114c094412d8262003c032812d00c634546ad820904f904b609883cb001e04b42a983ad018a030c0598065091e0e4c21b8d37087f377c153443780ca018c1068d0c872702cc1d680c5091e003c098812d0aa6110436041bf8532083465d412d875a031405980651b260f2c1e88d7b1b1e06fc096427d85823372098c00f075a019402f8131077a09f41c98bb30dfa2ec45db83c31746017c03282c116be0a040308b331762015401280170ada1b042ce833507122e2c20e843b088e190c0718273175e2c74229803b0253091409487ea872709f402f83ad00c60e4c5bb8bbd075e2ea414082c116c615b419a84368253203c0948858886f081c5c7439380ca017c1de83ad076e0ec45e08393174d0e5636e8e7487270a0401280170d82167431d83888503009400b84c10a760e1a13ec06500be2e545cc83b7172d04c61d680c5016604c424741c5976e0ec45d64131801e04c42a98e8e82630eb4032805f178a2ed41db83b1177e2eac09881bf804a005c21f84c1070d04c602f8065176a2f141d88bab076e2efc1d680c5016604b63608441091d003e1d6800f0aba005606280b31d1e123a007c1c5075a017c0128017001e00545df83af18be2eaa07fc0ff070d00560e2800f025a0eb42a88015075e017c01280170262317c5c940ff81fe3faa098c05f0d8203fc5d686ad024b18e430740ff897e32ba00ac5510d82003c0e2805f172e04b45e086ad075a37f400781c500be2e5c0968bc1026212fc5d3834300c22cd40318b750166015400b80ff09fe046c16080a716c22c8401f81bf010200545dd8515168a184c30d80fd178609f45c1401581020d0c02a845b084a206c463840d024a00520facbbb084a2c82098c6ad075a13f2096c3ad00be009400b83b90766317c5d3400f838a0eb4032805f004a005c5d8800f078a317c5d1400f801e071402f806501fe2ed2080c52511dd03fe06280c10a9d003e0e2805f00ca)) (q (ReplayFast.packedGroup 6 0x30261558c08a0d7022c046830ea0af023c82b5069834a0c2a833cdef0bb905560aa902ea0cb0a141458622a0c70a1411c5061808e01e282fc3171d41169602985a4a0bb1d348284c5f807a317a82dc33116bd41660ce8e30a0af0d2c0195055863229b278fc35708351f561718f1f05bd140e3a687d50a060be2811c68f2045414e1498200905f19f441750518622398a1d9c3b31765413e08a8dcaa0831a74820867aa07318dc1284fc1a0722d747e08cb8a09b0b8c087c10f0cf5412e2d3857f0b02412608a8032a08f0abc1588032a0830ad482347fd809a1ff281cd0412071411e15b80329a6734cc5d0820d1a15411659d84d1176d410e14a82009b5f1a146d7439d8d0a0e72820c213040e2db281fcb9d1a620834683503d8a86335a81dc68d14d140e66778fc1170d40de34f867aa06b2a0c2a28a84a067041c084867aa0371a1480d502da05a33bc1088b86a063149c69c409b8362033404d8166a05f129c28d502d841e08645b6484f8cfa13744274cb58c5e32d266bccd71fbd3bbe1918eeea05718f4276c53d0d8113a604d82a504d1138e11781e7055a3d1c161832f0999136e27184db09d2137c55c44e789da139c275891889db2804276891ca053139c276895c923f40a426e84eb123d40a650c84e51239138e573896309c62aca26dc95109b625a2813ca211452137c493502582ae147a811c68d15fd38462a28e10a0431a742ed4e11893238421b1c36506c5407e2a1856a9fc33f843f6501d8d1e39bc3624c758a4a124c34b812b18e9406e347869114bd4066177833aa02f1dc43bf4e2d8d3213ec71646678d1e151424c86670d89405680a85250a4e2b3a80acaed0a562b6a1b1c3631551404e2a18cc28ef70d941b18aa28917122c24280cc8b0b16143bd4d0d862e343428450119df600ca807c15706153b0e2a28ec2a01b014c1c4900b806207b2737ce6f09a9402624a8ec38fba1f6c3d08dab1d86142266dc68519b5353e6a7859498ff31fc3ed50079cfe1202111c271044536763dd872d1b39401618b868f0932151433386c8a0071e2443650018d0237127ffc29f0bea196a7fecb410cbd3fee0f985bc9ff329644af812b15c53fde1aa83aa9a3f347c2cc447d88fa10c27fac2951d653fce2a183949b5f36bc70f4ff1862e3d1a169c57b05a53dfe3188f7e9fdf17ec32d4f7f8bda191c7bf4feb9f6e1aa27f4c29f0cb53f9e2fd8fe5853e2d8229fc4950a7d3f8670a85089f9b0dfc2d44fad8392177a7d5c29503fd3e1e2bd85a896571a2459548fd8af623f27c1c6910d8d3dfe14f8f029ee30a7c12446d38d221b4a07fc0ff09652066007881897330aec18442819a060a045cc4f6b826a0b725f5c67d17d53d561428e429e630c2c186808d05753cb6045808d06190aee15c82bb00653c6e2a28fde9e073ccc73a4d198c8e17b432c4c3d88ee0e8a3d6c63f1a31126e2b88c210f621edc6d587ad0fc6337c24d84c518793bee34e85870cf53b9e33a867103f6178a771c67706113b56299849f09860d2c0288388984719f46114ec39c52052c7b54ec18c6a1e6a428c8510f713a5e29e8161061d399e24a849315f1395e292852b15ad38ae0d3856a9bfb0d947af4df38f5e202a25bc4b70f7137b629587d69b5b1eb43ed4d958ae21a1c7334d938d3a0b8a6c7c5170cf5362e09587910e160512446c433111a165a6c2c04b01590d661ab83589b030acc190830a8923124425847198d7a024c38c81749afb024c3f98779086535ee02580a69adf272c2978ace9acf119c2b24d5d88ce15a26aac0eb014d353e6e086a8896f1e3c25b4d4389d624226a0cdf30b29028e05182689a7f1a642f14d3d829a26c269cc68f0a8a371245fc00f117d343e3168d0e9a6f052c0be4d35896a347e3c787b89a3b17b466f8cd799ae200261ec5ed187934661bd88929a2f191c2f68e369a2b0b84689c19b02160582688c5f30cb5343e2f9882e9a1b052c1854ce39ece05d2670cf830969337e34686470d891b3e610865b040e16f2094c1290d9d33760c9833c99b71b7470f4cd98bc6176c30183a2870336ac66641e9870207a42d54cd78fbe39d2666c6471f35332e3cd87dd1ce932ee31686bc99631f743514837801e20da458c00f116132be1fc83e10bb932b61f185e30c11059e29e816690cf1a444334cab81a63b8a366c5e70d991ab623086ac8bc317a42f0449b8d1a126a63cc0dd1f0d31960408efa98c703647604b3188ee3c6a3f0c0dd0fc11f0623d87c08fd7022459846fd86261faa266c63d0df9127601d84cc82630f0424e412d825a04c262fc0d71da9316e2498c788a1b12642864c5781ae3c0a58cc53916312efe29b8bbe8e4b114c3924c35833e0b920cac195026930a60858f549843179c7bf4c0781d63a5a3e1c0d10f852f1631c8f70966b067c59a4bc3833e3cb25dfc1570a392eee35f8baa97730a440664bb588ea3cea5d7c63d0c72218a3bbc6a30fbe1dda5d5c4f50ac91abe0dc88ae85a717fc35886af0bb6176414982d308ea3cec2d48b8d839207fa126cdbd04992e2e28a8628970713d45c0c49f0a1517ae2f581df0c6a202a143c28704092dd60e4820296e718b42c94b718afa18e42d34b618cbe39cc3544b5f855a0c2a055c0eb01552d56292852d0a5626ea5a9c90b120e139c4894b5181ee03cc2b547c18776) (ReplayFast.packedGroup 6 0x19442398626a2db18ec3aa5169891e45a46ef41d383a608021f5c0471bcd01e61f583a5003e01e28acc473051645628b5c57d0b552ef61a48bbca2d314ec2474fa78c7a09b272ac1851f4d175e07b8e548ba713fc39845cf8b9e175c33d45cd8b9a174a8b3c3e31da5459622c82830df139561458e54a2c703648b0c14300dd457e3c28480a2bb0ebc772515b834204ea757c0f31d5d0d162298345081d043e086810ea2b3017c07780cca2af060c13a86f4a2ab021413d86f89b9b0d546e65153816e02e4328515187be01f203bc3df00ed35fe12e87fc8b7f170c2df4bbd87ba0e925d4cbbd17520eec6bf4bbd875e0ed45de514f85864536027811ea07f248c742c63712ad328e319891a983b08641098ce6969f328c5a78141183915062a0844899a72d145834cb781a23a125aec011072d082e1058cd31a0e08245ce420b996e08441058b5c996f32e410b8b6c99530c3c0ce8308993b40b481f4b6b87f608525b3c20b04222d9a5accc1f195232721afc11102bd08561af8215196e2d641af8215196e2d6a10ac35f042a085c1058b6a96b3083c5ac4bad87760ebc5d6514b81de01ea8a4c8870709143e21c850f21cd451e296852f1599213e344884ea28b124c26e84b099c318cc67048298bf620a28a1c089011a1eaa438c63d10e145063218dc8a26f19cc33b85d8824b17941e08124905344dc2f28fd11d7209944528828996f084410c8217196d142624c8508a26f20cc89b513f9d7220a289ec5310a3d44ee0b581aaa27312fc1c551378bea23e275cc08d01163ae289ac673058544ce798822b17313cc6019815d1e61133611784cd04d603a405351319bf2013c88c4d118c5a3442700ce01067d44be3168f4e9ef318b47bc47c583aa1f12896c7630f3144ae0ab8d809d473a8c85351298372159a6eccdd9214d449e2218f388fa303743e851258c5a18bc5685123834a159a890c4eb12c9447e348831906261fea88ec63d2237160c3115119845e08dc0f64ffb8d2a3fea88bc105186944561498eb2a22740cc019511185be0b8c0d0904d026907fe33d85e303a607fa765c6450cb10b5e00e8eca83ff0a4c16b81fea21f0124056510d9cfa38e4885c2af0585442632081e71fd9426632085a6a0f711e483d4ffd9ffa16625dfc415177d41a623c84710ea933de0cf9068997f07cc84c435f86be32fc106820919a132fe65f821319ed441e02b805900ba2cca882c215040e2de206dc05701b609c40575103857a0c3a737c68f1cde1b2283bc5310a7a0582020c04120ed44060258f88a1ff014426150fd86320aa417b4d8f9b1e0c3a87dc68b18f540be082902e9c17179c323868d1c1543e657f897309be2bca698c469075133266648cd31a62081c6834cc9999208541058cee999333241078cb8a1ef159407a8566a1eb1a04296879a9db33b6432850f38bf643ca84ad0950cbd43ce2fa85ef160d00de01b806e9f8b3f140a1813d189943c6160833e971f2e3c0a1813d18812e3e5c78b2c985b43c40a18c2c971f04fc5c750f196c604fc59350ef806a0252876c0fd025d43ae07e814e83b3076411c50e988e214543994f23833a0c1479150e788e21cca872c4ff02c1438e1a483a2a1c30cb405b848ea1bf09d471f50dd8d82110407b848ea1b71324277476d87b21db286cc34708b60e6286bc03500dd1b8e37181aea1ab18c43168a06a1a702d4064848ea19b006c86642f985520be2868ce9d1e8d433e0d18138a19b00bc1c44d4b99fa0b1c6a547618ec21bca1fdc0f107f5432e07081aa851b074414681fea19311bc1a883aaa18f013c75650c588560942861c3b70901427e31c909ea183016402d82ce9e7b105479e50bf852a08126b3c54b1ace146285ec2990cbd1b6636c843e9fd7124c26e8feaa17711c420d5027923e409a85cc6470bda304285bc647101630843d988bd862e1f2c45e50899d423c0c18b9088893717b424d50b588321462610cccd1cbe308246fc1e711bd42ce189879aa16319f4189852f199542be1748f0e9c2f014c82b4d5f9c2e14222dcc5b90b66357a36ac6910daa3882856c19302bd42ae0e982029e8711847a150a988aa13247a150a788b60d1c1cb50a587b209e2780c3cb084a3c02851c18518c542860858c34a13f15f431148ef8a6623ba616c13d1859228632088a0a13b160c7a84ca5989e32945cd509b8816188284cc2a905953e567ca833ca12f03640d486e38dc601ba6c1c3b51b05425673986a4a127124c7dbcfb70d4542461598f4ca11f12e433d508d8a563f3a7dec69d1f79422e18b8f48a1130a6419c46cf8ae218b43ff880110061ecc3da86d70d9d421e17482dca10b3d441178ee2a10717ec14f86311e053d4631e8f50a04b0df444946cd8d1a1b327c0c537204907a632181e88fd706943f5449d81aa12720aac53702a931e608181948df700c47c0412380b2048a226c1890df50c7e0c1831e85a71a64169444b889a1afc22547d1878e00e40374775827a31e41dd87050fa200440028774808b01147124ec18cfe3b02840c5270fa541fe0288e05023d41f627a8566870f01441c3507b85163e6236ec6dd0d5141e683282a6876704b45d483b3178d41de07280a8a0eb19dc33782e0a0471a1481145d38ba619ea839c69d0bbd41c615b8e30a0df00cc0a98f30a0db339c5e382091a45)))) (q (q (ReplayFast.packedGroup 6 0x327e28a8c9e8a2314442388f1e993f41c41848e309907022c6db8c0919d12fe664f8bf902d6320a73fc463073534be31c88929a5719fc3408af098cf114c21084811cfe0262427c62f109d31666958d2e981319ec5ebc4a7094a00ca1abc357181121864308c5917ae10a463351818c86460289dc58320652cae4db89c113722d545954d2b9a56132461f50458ada06642b24c718afa44ec8c944bb897637aa23ecf0d08e63d421b0c62f06c211f260dd0451791304e609817f030e306a609cc71182546de31e858b045a188a3d5c22f0f550f3e61183cf1995138627085689cf719f473d47f181061fc28dac4c71c650c0e0ce830306bd45a607b8ef708da45a28d9c185031e307a02dc05900b630ea889c05f0086444a8d8c52f0a5626aa8d7caa50a5e26c28d6c6710cde46ae28d86bf0c4546a629789529adf35bc296852b1381185e33a86170a3d24c618a89f2925f24bc52b893509ba24c252bc4df09d6297a497c92f14ae139452d4e9f8a62152c28e4e0f9c1e0ce225bc08504e21be2227cfdb1d3e429a224c52b06ca12dc8c340a5889e029422451a7a34e2b7c31b8a32a34f18d43198a16a34b11cc39951a3882a45b28aec67f0c5a42ca29fc53f0fb9456e34385f10d493fb63008feca2b311cc20d513b8c9e1d52893d1270e3d357e6af82f8a24f1c0c719427f9b563e6a0e9c67703a509ee13f827b19d917e62f985f914e60c4c4d85105821a456a876c62d223d435e40490ad0ad541668c5851e9c870c647104dfd82fe390a5d6c6331bf90ee61dc8bac9c1718b4705504d8426441206dc08501b5359e2988d669f4b08347d24fdb88b63f6a80bc41f06893f9e22a915c9eab190c70e425584aa3d52711c2591c453d0e04791589e83034486b4efb898a3d0a77cc5331e81323e0bd8c8e992b05dc64a4e978c723be2720c19b1c811bee0759126805700ac37d4c7589be31d2656ccad0c1d096e0e5825a808b017c0224b2b8d022caa336c6810cd9113602e844c856f0adc826488d8c66223266cc69919b10c7e06f831e9c231a3c7084bb98c623f9a270c5311d2d136e27084da856b0ad477d44778c42189c23b8bb89faf039c79c4e25809e3892721c0d3227538ce0c390ec9af309747214d7788ba107c39290170fb1119e11f90ee838f119c0e34bb3820a41625d4c19d1c652e9e5d98ba9077e0edc1d88ba697672ecc6bb83cb07862ec26bbcd7707a22e8a5d9cbb31af135667eb8d58979719bc33b8bca85270a4c10251a18e8e0b2a8c1c12b2305467e3f6874b05f1345e18c8d168147190c18380a30575180e30188a4a33b0aa446d4f5d8d023d72413c53d104e3db263fcc7f0d453f86294814d1fc13cce79986a49c2714f4709519b8c8e3a826fec52b1bf92fb63408bec999719f466551298a7a44a285ec6b9217a0cfa8ccc3150c621f4a766c2a91d9936360958bd297672ecc6c64f718c623dc287bd0f7091e15928cbc7b30f12165435b886c9ed73dac09d4dbd862a024c2978dbd04a12d0e14f8b42a32b19fc3408aaea327189c3109029852219425a0c647168113868c984e12051464e8c984e509d62aaa8c9c94909ba252a89cc0512271464611b81da83a70b84171829303a545ae14482a7016a211a79ecc97186604f45b64f2b85de0b0c33986b287030e043d84eed89ee1ad2251c6390942128c6e584bb22d5372631d8dc8966b18e48b54761807a0dac3b08096909715bc331884b0c4516fe69386751e79069614b81a50a7a05f423c91910b7e3bb429e817d06422cd476f869d1e560aac33d485d8a5637122dfcedf0a7a02cc360863d0b7e217276cc4930d123eda2dfc1a50a7a05f476c84790a9e144c15e85be9db3019403181a5052e11e476f8ed90d3a46462a7815706592c8e09e813f16451dd622a8774a31f06040d54eed982e3bb285fc5c7217d463618a831313f93d8e3408f62a317057c0b2819f0a312e965d38421174931664308c58a3130d541d1512d803a00b408f5011823204542c24fdd88c213141cb912d09dd3d166ea84011d07119c20d4cbf88ba3d123e2ccbf0f8a3fea6aac2ab18124042692cf5903ce45f2674c10502c133060248d54992b04140c98160991f039c645c049014d2f2e1aa83a6969b129c2528dca969318ec7ee4b47968e2d245a6820919292d26109820716912d1e6478b47041a322a5bdc02d003607b25a1c5f50c62191c5a185ea96cf0c4c5f545a99eb216a2135c63d045e09aa10bc2171a4a33a41048bca842f2d9c5bd8217198108762fd8c7b1d060872849c6970bee1374849518786ca19727e6c57b0c023f328c2c04f215d460e35481450e121f92758c52f0c5e1f4a5f9c2ab05d20ce419d8eb105bd2fb62968f5c848314b44d7423d84822fe45f6823d17e5460624484509a93194c32a8d48a0e30acc8385043a086188a100c0c704012ece5d483c71765181e2c1857d0c0d45fe61482e09f8b190c2474b418c5a179c2b886591682164a5a7cfc5169d35f618a86371af945f632085aaa2f7191484f4ec389323b0a802c14b200945e669182c718dd45de16684c71c4114fe292853ea2eb0c641549173825613947dc517189ba12be24983650a5612ba786c63d045e189a693c4151df9334622b81910de9331e0218f0c8483331c693824119a1331e122823f198d3c1e0708f06a2df) (q (ReplayFast.packedGroup 6 0x21dc2978718814f18ac06180b3054e009419f82e90c76213418a888f0bf621dc342852f1cf5015614f9094804b009402a80a70a8620ac40f85fb0d16151441085310d821594315847b212a18f414f880e814f015406180b300ca018c0108017105617ec87d8d1d19ae0e543ee88250c8a0c5c18c87b30bba20543008583213a208c2f182a7101e2f54338833d06ba06e458c811e804b015406180b30042005c26c84f5105643ec3ee87e30f121b5c0128d1d073a336c43388250c8a0c5c40a909d054e39ac08f402589ea207440f85430a8a20842988025037234b440640258bf613d440e881f00c61b042b4862b08f612241fc865f10360a6414f917116d60094407405580aa150c05384d909ea15642a886c1018a368c3ee8789018602cc66d8867062e0cf415382570c863d1c44a8899113a45c445040c58a86030c05988e511ae1a5c095849309aa1e5c4028e6f203a337c18b83190c8a23ec19e88ab213a0a9a053c0a7024e03146a588e4818b0b440538055018a030429c86c10ada18ac21d8b810a9d10ee23d835d07de0df4031805f11ca237434585fb212a41347bc42d1814e0154032805f0ab6373c20384010bca0d742ce88e511ba1a2c24b86a4824f029c02a812700ca017c168843b0ab6373c20384010bca0d742ce88e511ba368c24bcdc1239d10ee031806100be0b045a38b8f237230b2168c06100be0cd41978fc705823f2459b82c7173d029e093806300c2017c09587ab024e030c05984e509be235c29c86c1107204ac0318061014e0b042a991c6814f018c030805f16522cb410382c1164d0156093806500c2017c24b9129014e2394095843b0a72159c19a82d100aa2ce42628b3280ab018c03082c100aa471c262820d18710b46030805f05a22cda053d12900c6018402f80a709ca04ac3d5cb37186e0b047e440a7814e2eac42740a7a1f61f742fd88430d1619f4059801708f6122446380a70c5e14bc84a90b305320a7c44e87ab10b1125e09384d909ea21a46d187dd092e234c2fd884f08f612242db8bb9118e21645d6864111b9125e27a8021002e04ac2fd849700ca018c030805f1876306c10482c1185d21a609380c30166018c030805f11ca04ac44585e50bde17d447d88f522120a9c434829f18620844596488b89ea018c0308021002e233444584971875233627a806100be008400b8b3b092f0fe424b488b841a082444582c1238d222e27a80c301660184153884f08f616dc12f8c2a909f008400b84978d5e047a093c0c30166018c030805f188a213c445812711ca04ac6198b2f041a08241088c3f184e3144153825d07f20fcc8c08bd31896311c21488cc824f13d426c83ad00c6018402f8da3024e125c0958c3304222cba445c0c3016615642a88ecb067d20e631e82a6892f13646d187dd0f1213d41d680c30166018c030805f024e04ac6198b2f18a2083410483f907e630fc61386af1896311c153825d23022f4c2148838824f1f9438487dd0f12019403088d31116049c24b8c49058e3152093c127189e06140a2449780c2017c0108017092e47246524c55994231541998fb4911701940318061186633f46828127092f118424b484f988a20ac87d87dd0fc61b5c44587890bf613d426c8021002e472440f881d0926213c2b485230961213e23d8489217a213c40d488b988a20ac2fd85430ab2222c1ca4c45a382316487d87db1b561f8c36b87df0d1601940318061103e311465691cb189a340c6ad82c709a21b22656c5fb0cfa018c02f85390ada11ec24490bd103618bc840909510420a645c083ef1939311640f806300be005c0118c45239614e465691d11f82474e7c681eca3a3030c0598ecb9f1a0a9a622c06300c2017c1408c4d06663112656c06500be14e41be86c11632101433c859f058531668e080c301660194031806100be008400b8b4f18b206e408f85390d8217ec87d87dd0fc61ecc36b8cad06fa190420282a70b3e3f02656c62b00ca018c02f88dd239e0d7458c8401080a19c433a847b1d9632b28e7cbd50c7a21628e0c82b11ca316600b806100be00845a781b9023e14e4360806500c6008c09591c118662cbc2ad8209041a10046138c5906fa097c0f651cd89f6389a8e5cd4b103e137440e51c98372047a460c4df1f9d20e646088c71a5a20e2620cb47171e050c09f8c2d040e2ca2168c06300c20b4462051c780c6018461282091861471607e91c4896713fc20d4497820215243d487671dca0e5c24b84b2a38b13fc0a74c2b98560fe461751b980c6017c8dc46d989ba1b648dd51c38fba1e243ef867d00ca017c200835d237621ec1bc8eb110ed46ee29691baa38301940308c49189a1314627500f830a06aa6a6c2ad201d352e27584e511a53116622806500c6352c16384c91a0531160308c55188a13246a64c5580ca018c0308c54a37f1a643594c559a96315288cd1191e8d2eae29c8baaa37b14e42b251bb89ba3f3a8dcc20716ef084c5bb45938ae2179c2c951378cf22f5c7fac237061d369e24f8da683b319ec18381d89b230c4418989869b07375c31143b987722f046c18d9093c319dc33986790bbe3fd489b47c186220c4c4bc43b98f820ee45db498993c20c544c44d2d8a5a45125fac5810392169a071cd2d17fe038c5fa4d2d81aa035c69645fd8bea17f2838ce972231) (ReplayFast.packedGroup 6 0x140c55688670a02343a281c2a90d161a8c3ee874d05ee08848ca8c1110ce1914415850321722af42c7c5831c31140e35187dd0f12134c29285030b1e332a409ca6d102629c25f0c7dd0f122abc0808aba940b46545248ba51a1d209e0dc8c17104e44a229fc53f14ea0c448158a0a8a7f39d43ee853f140a291c5ebcea509d64152523ca4309d624aa502ca4706321dee3c48a6d020229c229fc53f1fe613648944497892e0e5229fce7517ae1f7435d86b917c20c4429f8aad140a3d7c8a0877a8a7f0c4429f902b140114fe29f8e7497c329b45d68dc914d5291e3c48a430202291a5ebca73062240ac5034b999a7a2aea120c241173226aa5dfd19515662b0c5258a75157e26d4120862d1d992cbe5978ba98c5a20ba5d2ca430a4a291a415c7df0fba4654594879b10562ab48408a9e973f290c4108a4091cb23944d54b998a5a14a4556464f8c9a193c0664b8f8cfe3efa5adcd9d0bd52d360498d8c968f13945374a45949613945224b3986ba3de259bc6bf04d92a8e294852f15452cce29389a8965f262c2948a46965b26642948a70965318bc3168aa4889f14142274b2798d6317420f8c68963f10dc31441f5964e07d4210841f17f507d66a8842917f9005e00b81f5083e10a458f4b2797fe358c2128d52963700e484b49ad954204ac52048fb9f1215b20e1cc01006a03440e148f58bfa35aa40cc81914e923964da84dd135923760dd856c91af2adc524894f0256183c2fe8c6e801f003c89b48d3801e320a466c00f1811231e0078bd6917f003c7124477801e11da251c00f094522de0078ba8904f003c41340a3801e028a2d4c00f0b5122d60078b4c9163003c6924585801e1612455c00f202122860078d54913b003c7284899801e385a2ebc00f0bad22560079132911f003c820488b801e3cc2444c00f1eb1220e00790d09103003c5cc487f801e41ea43ec00f20dd21ee007904a90ef003c82b4873801e413a437c00f1ddd21a600790468917003c245409b801e026a15dc00f05752166007887c90a3003c74e402b801e00aa427c00f1f3121360078f3e8363003c0d8409d801e0272423c00f1d51210e0078dca819b003c0664839801e36d2019c00f006520de0078da09063003c6d24643a32a2aa43218ce0905714942958aa2904b1ee43c788c0904714b429589a8904317cc35d8365103e198c332885116e5207e5d68cb0901f13ac40742418a4a090240ec5431ead206e3d786690b2920662f98a72902b17cc52548138a4a343a408c1dd1e55203e5d68810901b11ec402c5430d5d1eae1178ee31e191e5e11b83088e3318ec20a8d270c4a160c76f46979ed22efc33a86968da7003c0ab8f65023244da34bc535082a349c791851c8c872acc1b18ac28aa7003c5eb90b50065154633d8437801e3af21bac22122f5058e31d8e1c824f0dd436d410f860a058a060c00f02324122012c1fb204100860878134802f2e9458d400f802e0304007802105de3cd47958df909ee3bac01288471ed9008600782ef0041008e2f390b68043003c00b80230042049c35986b50ce210da093c02109ee003a010c021002e472409344378a72142c2d091d2824f10dc09344058806101423d84d90cbe39cc35145078bba1a7a1b5c34306d5126e2729182887f124c7ae40c383ce19045f040b38c5a43d2030c63f1b71017e3199080804b008400b8e59023d003e01288bf004a126c007806110e602cc45884eb1b461f743c480c3106e14f402f40c39a5a22d2059c53900bf1b0431e805e80c7107c2148c0a80bf18e406180b3054e0094031805f002e008c0f6860f0429018624d8025087e003c45a84e500c60184843800f0182008418b832119b6150c2a288b711de046c0af443f916213ac00784fd116a10fc3ee87891a5a20dc0dc806100be0ba45a7449b804a206224bc543225110ee20f8506873b0df459a42d1862a39ea093c0c301661b047dd833e81ff0c4c7f040a783e617bc36940658c7a188a012c02505d2019421b8f8c80cb030c059806300be005c01182a71f82049c0f680650d81009601280a7106203140dc902b1106030c059806300c2017c00b8023054e21340f6829f03be2d1c6128b5b027a204a062c53d1ea5029e01280a7018a223c40980ff1106079c16840ff818a00940538813111e17ec7c685310a7214ec440887b10ee1254275836501fd0b4632086c11fda14c429c8889110221ec34386a6818b0ba405380c503ba0b441ce882b1f7a079c41288230936207a1cec06100c60b4416e80c5014e05a402f80211f7a079c1558609229e327427a8333169d0b4606280a702d200940108017111e047c409806300be13d429c86c110fe097c2728280818b05a4012806300be008400b820b1e1e223c40982c31bf2047c33c886f09ea142c189887f07de470c6d440a7818a029c01282d1215e1b04447884d110614ec14f86310cfa077c6de887685a3018c02f80c301660a9c06282150bca029c0128fed215e1b04447884d1112148c31883150d0e39ea062c0a7018602cc1538025002e008c0f686c10a6214e403282e9111e2134409888110f618c418a84eb092a2fb2032c06500c6017c64e833f0b42157c2b08400814f029c01280c301660a9c062812780c6017c00b80231f8232742cf81ec818b0ba40d3862b111e213433e83150c76))) (q (q (ReplayFast.packedGroup 6 0x15b2164c3950a86159c19883351cf20a346994255816614fc86a8e7510321f8c36b882b0156183c3228eb9055a09546fc913116f6047425c8ead086e19ec31490670d3d0956059853f0b7e435473a87db0e8614d440c87e30dae20ac05585390d82183c3228eb9055a0b2418b86c31e8e2d7c11a8237051a186430d88e109ce0a9c19a914b04aa02d407b8b591b4e33a433d815d023a1a7c01985dd069222cc18a816d12322f7c09e8b24916726a44838017027a2182273c33d0ab2158c6a48d9a859314e43608685072a150c1648f4716be186c77c8ce9016a064c7ca42c9866204cc2b4847b07f6425414f8919140604ac164820d167502ae05985bf0a7e39d43ee85351032183c35d84fd0156139c281890709d626aa055c0ab062e3d1c5af828d11c245e2055cd6b072a35d42a1832f0662351c659856b053e02ac4bc816d181d20ae75c86851e663a8466b865905320c5c2a1847b1e8e2d7c19e8235036606ec67480cd0a62105c2b28ef909f9206686a87c1102b046c27e47c1837214f434284970ada1dee18b847b1cd60a6484a45358d761f744f185031316046c29a46d18a461b0229fc5bf1cea1f6c6d587dd0f6602cc6dd863d0d8214e4117863d0a7e3d1c18b8ccd10962ac48c38aa68b7f17f42df46a390de22022dfce7501661a8c2df90d519961b4408d89b1235e14a40b18aba8da3136c27e8ebb11ad1a8e0598e750d462abc2df8a07062a046c4d846a38d7639d452480b30d46281c18a89b10ef6150c368477b855a1f6c6d58e21062e35348048aba8da3253c45c86850da61a9c55d46a3816639d42dfc5bf0a7e2b02321c4eb1f6d14fe117853f213916fe3ed8dab2116333229fc64520be3d1a29aca47173d140e18a8ec084830c4476040b3816609045618a4b14ea19fc3168535136a0c4c2fc8abf12a22ae41b1c12b05520c641b188da85f30c646d5874b05f238821b1c7450daa1d3417cc54306c60be2280c12b0a8a1b521b1c14b11dd09062fe853f0a6a140c12080b306320d8c31685bf09b2140424f8533022e416420a8ed48a0318b428085be8bf305342948b7c8a030aa43458e75072a332c3ee87db0e9a36ac3a182f922ee140455a45bf8d161a8c36e8f4f0fba150c291874d05f2052c28088ef135e3a3c551453f8a6a09040598a49102a24ac522862d0d0a262c5978f4f0a6614bc360863b1481140e12088190a6a140c5a389368a07266451b868b140a14bc2818b2c848314d412085bf0f820c4c4d885f3217230444d986450a7d16fe49b8b470a6a206412080b3126e266418a89ef1cea1f6c0da8a6f1c2229c431e8fd88a7f447431e87550c1e0a348334535823602ca1b1c94f22ea2ada120c0b3023614fa059d195048214d40598ab31586292c53a862d0d220c6432187531cc643f40a582210bf226d4296911f0c8a191c56285830b7e18a488e83631552102c6be8a0a8bf32acc31686910632190c3a9853709b617e2321c8070d7a1b1c666852b0c8a2b148d18aa88bf30c643488e6321fa052c11085f90a5616fc55445f98c5a37143f985430f1e146c55c8675095e349c55440b38bfa17e429a8241232a02cc26c86850ef6190c5578a43063218b43688753100e1af43638ccd2362191455891a3153d1b464d58e6321fa052c11086d1236216fc54f46d1a1fa0884731814b0632371488f85430c8a191c55885830c5216fc20b86230d7e43da321c2410bf214d405984dd156e18b4472852d199502ce8ca86430d521f743a686d10166290c4d590fd0c5a345c8598221156246c42c18d27153d02ce35487dd01660c6471b86450d521f743168d17105e43d44d991a310451b463a68aaf149226c473190fd21ea052c11085bf165102ce059898a8c8729cc53689990c5a14b441745f98bfa136c2fc82410a6a190c3688a43155645d44a446d18d0a207c368831909fa125a368c1631481190e5578a49155a0c6468b86311c6e2b0441786450a56160c5a48aa48bf309045398a6d1032190a29ac6d10a6a29d418989b48a6b1b442fc86d10a7e09044598313062226ac4d8882b0d22207c4d48535157922ce5398a6d13321dec410831514d63d544f746d184821b4453a83111416204e29b8f8c8da317f412086d1102613645238319092d204e1888537155a2d4c4598a43102628025a9c685103e0c4429b8abd8d82058c31e89fe955b14dc45c8a49140e204e18c8e370dba19142a191b702aa04642a946d194e629b4321c6d1146e1a2c40f850382c629aa120c5030482292c53a89b506320c4c5df42418bfa190c2818241232a204c55e8b99174a2d4c55689ab0c5a05345be4b5389d60c64120862d0fda1d2c17c894d029a2d4a5d2caaf09d6253a5ccc5030c86291c4094abd94e618b466548138482204c3458a051e9e1aa418c87dd0e9a0be43168b98940b44bc53946438a0617e428186430ef60c4c4d5882b89d62d4a3bdca6d0da313ac49b46438a0614fc34586430f820c4c4d589b1103e36ec4d446438a0614fc34586a30ef61f7229fca370626262a281c5fd232a14fc2818ab31586292c53a8abf0d2218b41548319092a14943f686d11b561d2c2b786c705ee191411086230c76190a281c53f0a0613648948543148e2f5c1ca481394922e945d44503a32a281434586a317c2204c18c868b0d461f743a6919505f2) (ReplayFast.packedGroup 6 0x461415582e305c244b40f685ff20a50e2e805838a9ae30c4c59544e1864a13826b5ce391c760ce26b1d18509ce36026adc3c71da636626acc56d0ace34b4869846b21c20cf2248c2bd092135565b38315122d354e2e491889aa30c4c48b4d399d760aac6564cd98556251e34e82df06520aac34e8946981b183c0f380611a5930166968563067d300e88a8cb119b1253615f8aaa8773241c4a4894b1232253418a86811a7106be06c81ae824b04941dc41c5838a0f1c1e98c04838b30341e68c02825b04b40e24d4b866a43746a4c46b0acd09e62b28279025134f65b58293067909961748eb904c920c633a86711061307660e8d469a5b03dc7904bcb85d23b745e591bd0d3e423a695c69f1be1349e23a85649a4b0a7c5174cb395fa15145814b979ab232cc7f18b969a2f0bbc85782ab0d360c9c1948fa9128d3456616869d2065343e0958a6699d72b9c0958a5a99c314b429289d899673f4c1d78b929963032c7304cad8586013c6f24aad86fa2ab44b34c5386fa18041608f869897191c6b08d090b6a35b2538c5a114e12fb675d8be51675206e3168681062a077c8cc881b17d930fe6298c4b0caa30fa652c33f22d60cea224c5e70ae21122650cdad0d49320e4be852f141931be637852f0a4e2602637c97b0a52284253eca7d0a5e149c4d04a7d94f614a44cd49a394fa14bc4d14a6f94de2634293899098d70c646664c698a8638aa42bc7b30f12215a62ec4dd103d24de35b893686ff079c5a58f8505860dcc1bf886884570ae41158c59861e32a46744c558a2a067c7254c1b86fa306a627c869058529c653882c2989338ec1468f46988f077c4f8487b9696190443d4c458a5626e24ffc52d13fd30ae75d8c6e90f7046443d4c1b822e04744584a0581a230aa432c531140902ae35080aa8da72194369446781a2119a557c0e118351dd60708aae8b2703643ba40258b0e0092087c19d021d12ee3168592869b0d3425d46178d7e185a61cc67d1a5530de16c910498631a3c8bb488390de220a3e2c6950f8930b6155914e8d9f17d43674c2b807a3c02613c0df22ad30960c28f0691173cb444544cd8c7a13324b0c96121f1306e22a90c2955f06140d644a39066128a458cb4b11612256796889491033cb4440487390e62aba607c0511dd524c660783131261303e4ce831112f925d618989749817302c26e84eb1279302e49d84e51505302648284e5133d177e1ad86710bbd2f266c48d97076a2f225ffcd7317420ed46b84bfb8fee2f86028838c97af2e9458c4bbf9ff214ac5288ad10256255a5d8c4d90ad92ea618c919c974b0dc4425497f92fe46744804ba389862e7e250884a97333aac7004b7d837214f4082817c96a72d4c4d1831513f12d4e18883131305271e50e8315138d1246248867a968f040457a4b3392a6139456348bb84ba22ea597c6af07da44a2596ce090afe212a595c4990a8a3f82536c1eb1f9905167ab8144949329b42978a4893ff14ac484493796aa24dc2978529159127ee4fd914713fd24de35d8b55126e2caa594ca510a5e264a562c3130bf12b064e39145139d2afe344868b14b92ab62508b18936b2ab42f989b4955b17cc5564abd82b62af428e867919ed2af60ad851e957717a44b24ab79cae2b2c2938ae8956b2a1c2958a7c95672ab44dac9b5138d27ee8a389c8934b26944c2831313f5269618a831113492ac6017801f023d0e3e0ce838e8cdb0d943364aaf858604644344aad8a5a14ac4de4a0583662812481c90312592aae1618b7b229920c67d6883095530c947a34aa395462934297898e954714b4295898c94eb276c2978adc94032804133438387060ddc0194a738e6215a2538c37702630abc4254125824a04c45d183c5176129be2978529149d29b64ea8527137929262948ad6948f14c482c45ad83ce16b2522c10320e9290e7c48b3c946f40cc08f4a098c6218bc50a4a079d1a0cf2502c54d0ad1280e7d89042940335ec1344967a15e045c421481990324484571496192ce2b94272896092cf13ac26e896693ff14ac4df49ef86ca3d8a4f1c031003e07b24dac52f159526ce477847112f126c663c82dc935f201466d49ab85560ba485790c705bd2666857918503d9262e1558e8092f3127c299894fa0b2041428f49479e320b8a49bc527138924ae24f867a91cb33ac201432b85be0b8c1958f048057007c01548dd98522d7a425c11d1095235e159917f061522e641c88dd0199135e082816482430e4409084d691670acc1908d151b01228631b8dbc9097045c019482b89262fb2411c5310ada159c2a688389033139426e895e8b7f07ec839453f84ea334229ac8c71141141e08182e2815717f405544e7820a047a164c317109502ae5f480aa84ab2f1c8368c1d1cfa351a055c53f21aa02ac66580b31d720ab473a87e30dae1f742df88191056191412a860f0592127c08e8117086e19ec273853517023b541c483490c520a3428345358e721ecc26c85350a5e29044a38aa1053e077c24d816f04a114d64d48bb9084e2f52273c9790a5e27fa164caa3166626ba12ac82323622a7a055c0b31d7239d43f186d70a7e435440c882b0c8a191c30780ab0a7209545f2811d022e02b421b82c91bf244c46008ead1a5218a4121906714110b2615682c105920c5c7a38235051a0854153833501ee)) (q (ReplayFast.packedGroup 6 0x7142fe82e9002e080c5cf85b5048e434c698855717920a0c2eb832f17fe085e36182168507080c10a424783ea030c15e82ef179604920e2c11d0b51005e06181f505d20bbc1bb8117026e167c7c3805b17d2005a02dc5fd05c602ac5258ab9025630bc5f682130412310c73e8c3a802f167c0fa82ef06ee030c1328b9f05d2045c09b85b509b2170c29c83351cfa0cbc360811d057a212c2c288cb0c7a18ac7c385fd00b60a6469685c70ad237bc1488543048e005c21c8b59042e177c14185c90306071403680810c9235d221cc67f14aa265c4f683cf83be228200bcadf12e201b400b424780b6091c5ac82170bbe0a0c2e48183038a01b41e78081087235d422f8d1a879f31b41e38c60848f091c0e2806d1205091e00b8b2516ae2f045b289e5131a091c0b783ce8bbf335468582091741172659d82c716f116d606184c30d7e16d22e1c1f5018609945cf859f03ea0ddc06182e9057a16d435f84c30b862ddc10a45c78bbe184c2ee45c38ac604942e782148b6b030c28584bd818612f4360459f86ee13f60fa82ef166a183a21cc903058e1b721bbc2c103e90d5653982a683eb2f940fa42559b020c8461482dc83eb07d416186730cf242bc12a85b50415095606182550c1e20cc5388b3484ab030c27b8f2a83eb030c0fa83550b8e16cc21c825486ab0ddc06181f51d763a5c2e188350b662dec4f18be91ad6047442584fd161210dc1aa859f0b922e042ff80b31c062aa467445ff824a34b464e45c9897234aa2cfc5391d2e17f441884c3180a04942cf82e28b870ddc77680c286ef030c1bb84a30c1d16c614690bf213d0dde06183770c16128e31c873c86ef13dc8df41f5818607d42e3825510660ddc4b3425597d240320fac0c30b86128c8c281dd1d2e17f42e389e3218e33641d38be90a7216c405686c1180a18ac092825503e9171e41a80c289470aac307860d094623f22e1c2ab1c4e1a6c25e84b90cf637c47c6857d133116d688691150671038e0718b6c8b673ae45bf45b18a1619c42508675170214e415f8117023a44445f981c9065237dc2a790f700c207b22cfc255135a31422cdc7cf1f5e0ce22aac9690a8a25b227ece5d1cc910e60f183bb86ee212a1dccd03028230ca1aacdef187a18a2171c0ab12a10a5614a85b30b6a358214accfd0b62342212acd691aae10a460041ff88522f7a0facaa700462a9205fc48f08da227405f8b1e81872f9406190af225a07d427e84db03fe2dc42fe825483ff07fc06181f50c1e2cd431c86c1087241fa0ffc1f50186183c59a86070c1a2f142e18d2683eb030c89690af05de3cac65e82c31bf2303c35586790cee3bac59a8019003e182c0fa855f037606cc7c6864f03fe300c6f7833920c618a20ffcd3f03fe39f419c41f5818632f41778c0f166a182c7758049003e3cac5f482c30cee19e43558df9215e406467a8289180619142e291690c9a32941968f8d10ca148c20d8b97232a07d45528a6b135243b452040e399fa0eec68040c38186038c156804f023e2fa4082907f20e20c3a148c3551f2d08368b7862281c70b04071413382662372071c20d0b3e166c2d081eb03ce030c071860d1a7213f426d8d63146e31242e4829119620a02148c4db09fa17945a78281181a1b045d3852312a2252c7f5894881c7030c106859f0b3616840f581e703c617fc3608a030a460a4411082351a72047c51b802f020a042435583a716be0c5c14a8cb11c9a374c5d383b90c3e0b8c2aa82810b8e2e6c5c38b93167e2e54071829d0d59171e0a08c3e85c7148c29882e2877332c48c9844b1ace0b8c0fa8a9f1542137c14042e3923218c41dc429583ba33d45a78f1d174e246448389490c620c545ec8f7085233d1c84f832322dd0836307860b0b061a640278a3681870b8c06181e303ce15f431c88f504720a443108be9110d030e17185c70186136c4a6833505d213f42fe80b3178e351c1068d2316ea0a345c68583052a18a45f48def070a0eca061c2e3129a1ac406181e30afa18e46588e0f11e932c6079907893170a4411c494d8582253247ace970c7215f447a494d8d620cfc1718e970c7215f47c888f59db62fa48a446b18d620b8c2e384db11e922963128dd722de16246fb46b185c6171c27e46258c46189404784368b8f0bbc35a86b1114a3f44337804f0b8e047c5f4855f1c0a3e3474b8b7a8b8f0bbc80c8cf5194a32c47c8863d1b050b8e16082e3129a13f4307859f03ce078c303860d1316136c2e38e0f0c45171e2e38280929b0b8c4c582ef0672065c4a68e270d6619c4339866f0d3232c41968ddd1d8e0a3c2cf8622929b0b8c4a6859f1d6d2536177855f1f1a25324c5c33501e63e4468a860f0c161a6469c898b0d6534560f38d1493170ccc07986ab0abe262c3608f8d1c7218e477b860b0b0634fc6f786289a2b3bdc84f42e385c633d430686071a2a0b0467a84db09fa0cdc71d828099eb0bbc19f42e39f220b8c307860d0c0e07ac84f85c3146d0b8e17782e31c4e1acc33886730cde32940f38ddc85c70bbc69c86ab19ea0b8c6524cf58d56079c0f2860b199f160c51b4cbd85de44d43584b779cfa381c19e4b6396ee3f2c5b1820d199d2dde67a8b771979349e0288a368ba3349c1d14355987a17441aa438b8b420e2a6bac0d31c7d35ce17786b49a2b0ba468a42e385de) (ReplayFast.packedGroup 6 0x29e24bbc6012211259e4738ba51701254652f899718ee24d24a7c20316ea442a4a6c8390ad9225652c915d131d1e1e4a08bad12710dde1bb8af113ba2c1c57e8a6712e207cc1548c77112a1e1c3a182ce88932a44545894509be11224a5ca85151a317453d49498586078442548779452024c56a45b18c72080c2d88bf48d57348c673906d040e39b46a34439822e04743558fd9087210dc43b491983be240e6498c2f027a2d923c6c36515a917ae508881f143512e633688310972399c258878d0f6e240c5ea85eb19a5240e4ee8b031536225448145cf9c6a173c6f34907853e3cca481c14d183119b6336897091fb18c43178a1691eb08bc62c48dd95f204ac4b648a584fa16aa44ece670969165e3f987d70f1e1edc2cb86690ae212d4579435b86b600ca135c2ad04d61332224ca9d15022a2c2248a9a8d2b28845678093139519b649a8945055224d44ad897312d2258c34a8571092619b244acd0f15f9221e1ae8b1890ef186c0ed46db822e047436d4831942e28d451084491465181e1568eb90c0d1fde156826b9eea05e413544cd899a0124135427d8fee09f240ac049023d0d6e463835a8eef45145a346dd822e047401987f7174510e621c884a8db7239c30546638cc61302369c5710b791ac623c91928d5b25dc29689f28d57127c299811b129d1a664a08a870d4e2a4a332c6a71271189652c852b14a116a62d48bea8c2318444ce852f14ed1846296881f133516a635086650b5118364af8ed912c916a64178beb1eba1a2c2d4460b886e24aa303c117023a2e7c2a845ff8c8e27ea2fec3651a6a461a289c0510092144a169ca9b12e2299c8ce8afc849b14bc049824c82b7056c1698abc8bbf17cc40c45d78a861b4a2e8c6310c5a28ca2e7c48d0ad9162e08e84da865b162c19645cd986a462a17cc2f90fb50cb621b832d011a18922e4c5631485171e32389728b87055c29b84a50832147a196c4370c3a184405e832c8b6b1a4436391a11001167e2cf86330c6a28321adc41906b516a62fd8a5a873f0d441cf91928b3f287431b8aca8b033384576852913950e0e01783828aff25cc61089708a271224228c63b08a113f631a8e8489ef18bc3168ade89b720dc5eb44c18cfe350225ec8e11bf60c2a25cc9cb151628845678aed19d6024c0a68bcc887310644bc43bb9f2222921d9c23904190e0e20c8a4686ef1a4481d436189d62cca1aac9b1066d0cb62c486251bee1942171c4131df90b4e30d830e8523272418a8a1e851305441324283973a329c09e8c5084f318c4317862d142509961928b5e84af0c541888904848f2fe458b8d3a847b3514690820719c908ae2098eda842f36448c689a683eb27745818a9b158a299a0e8c4bf20fd071618a812d812640e2094cc910412326a036cbe5002e372400b812905de01b40dc853d1cb23db41448119038a04b40f388bb180a05f42b481a505a6345c0e88ca4825b0464857812c838b005c09482ef1cb2305c0368115023207d485782ab1fa222ec0e285850c1507d600b8119025201b41778f6d1cb20a2429e81b9025a22ec0be819d0d82097c19681d182ae30141aa41c589ee1aac72c853d037205f4360867b04be30144f185690a2612a2096c2ef1eda39640dc8df909da232c7348b3c8253005c40a806d802e01b4177882681872f6c5918be6816716042bf80c080db005c709806d002e06e429e882722520ba423580610f4a434c24780eb02fa44a429e81b90a9e055c6ac406d80da372400b406d802e046c26d81b92252384c235848f0c1e17f407b8bc721e2307200bcbe5002d016e5a98cca802f07d4160806d0166016c06181f505d2005c016813705de12fc5b885fd05c602ac5258ab9025630bc5f68c2b0426050c0e2406d816607d403680c28167016c00b81f502520b040fa82e9005a04dc018801d04ca0bbc2d485fd01660b8c0558a4b15862ae40958c2f17da084c0ef8c4314160cbc44a822a825307d400b82ef0c1e078c59a40bf862a332a02dc1f50582005c02d8129017e0b5c2208db8817f02fc5b84129817e030c02d84bf098209e205fc0c303ea016c036c4c105de183c2ce86c080b7005c018802d003a07d413282ef018613f42d485fd00b601b409685391da61744094406d9b0e0ecc6ad8bc680b72fa427e81f505de005c00e8265005a16a42fe803105d2016c1d382470ac6155c8698bc91a7a0cbc14385d7042e177a02dc4fd03ea0bbc00b801d04ca00b42d485fd018612f425c84d905d204dc15781bd0b0e423c341805b03a207e42e685cf024a441c66085630aae2f248d9863d21a617f469680bf0c5208f419e80cf08160cb4178828300da249c3bb825685072e145db8b9108c2088a12bc92312362404297836080b7005c15784fd0b0e00c425e81db042a095c14282a71a5a02e41d18124802f07d400b82830582016a0e2cc1f066a310a02dc0c303ea071413282ef05d2045c09b838300b50a0e0fa82c1018607d4132884b03ea005c14182e905de0af434f87f68507030c08e8283018607d41328b9f022e005c0e282e910ee00cc2c2834913c204a42608d4b042a0a342e686288507030c25f8016838b099417783bb0c1d005e0fa826505de0ba40618377022e04dc2cf81c500b607d40618265173e005c36d863b0979005e2cf81f505de030c1328377022e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a848798040833f27ac85c89f88083067c34280b30082136427e82031c261dec24b420389b216cc03680b30d42005c8968df9040618240b3821508123a3474c848d1105059e156806d1ca6010c05b84e7080901062d9806d033e02cc350823d0372182402082871d1a3a6412384ed069e04641ff82bd022a232c21b81670d3e3fdc466840303b60a1441c434f80da0ab44418e6d091a100c34f8ff6848f37e465240418a7a06e47358e59069e0c5c1498041092e336c5be817d16d6150c08c83ff057a0c14270423d8a6616cc036819f01661a8400b912d04062ac4304869f0b3e08f47368e8d1d320eac441848d080508f63558ab1221e02cc10a8b6b222638d4021823d0ade0cf42738d4f062e077c6d78655048d167e73a87dd0f121f7c33e8ab30b522b0430689c7233231dc5124533816609e21a7ce6b0526085214bc297067909f6045808f0a39067e05986a10d3e167c43a8385165e14cc3988be10b9a0d3c0cf8e31055a09f2299c5c30a660af45fd45c38b862f822cfc0b315622f8227ec59f09d640fc27e8ca28c231cc45a8460b81ae319a20bc54b082e3be22fccd490ad917a661190f518890b9e0fd82e68bc313d44a641d38cea074a2a8c8a71b023ec42a845dfa2fa0fcc84c45cd837214f445445519a260b720b3c1b902cd07de0fb820c89bb2ccc1b084dd12a914ce0dc8ca489730fbc1f98564887302d4646439d8c6218bc4f241418c023e1a059c14116960e7443d80b322fa01b41f983ef1c250e761ce8b34880b0c2c82d8265062e20e480f8394873b05040368c1b06f642bc350839c85a744a41fc86ae846308c435141f580da059631c8fec8283031485786a102822cd4036837b073905060a08df9055a16cc3508117023a01b4444837d18a616ac35f869f211e24ac36e8c59046205941928331129905965058b5e828316cc3508017015b01b41bd8b34802f05040568165002e085c61c91a71ade1fcc3c782d30cee19e410b8c39234e35bc3f9878f0d7a1d4c0ea901b03ea14cc4a8831921fa398c6e287fb0442052c2a1864523550b4e4d38a8b152231dc4a242b18a62146a0a0c0ad02ca050413c82b105a627ec5518d952172077c35642d38d0a0b4c498843912e90b4e5f58e7b0bd22582158cb53156620646114165802e01b433c82af17ad02b600b82b1055e01b442c8b34802f005c0b28405003602b4081839d05a510160b2839d028210121ffce771bd2394c73680b7191905060a083fe887326942f08d9521720d9462344058d3e005c00d8165020a0e74342802d07fe10e446685230c2e1b021cecb3514862dc483f86010d3d059608b801782ca0e74202910f026e047c00b82d38972469c61c8d6f042e1af43cd87d303aa1ffc3d785330aa2409c497831905520b4c61885f50f1a2f522a8c43f1ec61e3457e453392c62b9c5d48a5a802f3f3400b4405873a059408f840500da29b40a0c06d0d0a10e45518ab3136a43ec3ee87e30fb61ecc3a6872b1b561d0c299902718160a7c0ef8bd505520c643f3821f095a30c40a0895c8a67160c29186bb0c220aa418c8c1121fa398c43382cb0c8a08840a5854303de46b46d985db07c60f9c2b2443984f210e44988b530be631ec7f587dd10ae0d944aa83611372206c50744399996177c6114405823e01b453683ff926e1a1413c8b69126225d45a985f318f63fac3ee87db10ae06d41b2840512aa0d845b389b8873b05941ce806d0a66127c1ff90ad0b9a41f21ffc9b311de01b4299811d09b613d42a6843903f222e21cec137221e0e741ff8217234e07d425cca3f134e251454d8a9113fa2a0409581df01262f3a0fac97903ea27744ec899713a6270433f8319206107d680d81f50cfe1fb43a184b914be2cac53144b985520c642fc88dd059907d60fa8a67160632cc3308319029a357a1ffc165073a04742c283fe889337542ee43ff84f21a1403683ff089225d463d87db0e8606d42028313062225fa224c2790d0a2da45378a4914fa0aa42f986a50fba1f6c3a6874305ee0b2c11081ef03b6162a1ffc2790d0a0ffc4ba8c7b0fb606d418c8405880a302418a891709ca27d2202c6bb080a355418a89f71c2227d2202c905133e38444d043ff84f22da4537831914f90e760b2806d18a60b0a1bbd09f178a08e40658732869b18c431789f082cb1a7c0b2834d073a2fec03682c3225a04dc08f8ab10406010c1ff8d6f0c1243cc2248bf706ee136410a88310cda0cd448c43ff8d0a44b4101806d0d3e1824879827908090e7634f816514860d3608e860a82cb0594887839d069a01b4896813709710d36036811d073a1a7c30484370aa2423c250834d07fd12e608f8ab10406010c02889370c1243cc5fb84d9097243cc30482790d3e1a14202c21505323a647fb8404873b1a7c452839d00d9229631c857d1149291e3448c7e948715f46938b3487ff0ffc5fb4a418b9e2f9250fc83310862cd21ffcde7017203c47fb83fe941733a464a80b51989278631889b1853e092a483c631120d04961568c58815737547418125080602aa4d6c115026d22ee02588ba931318c43178a0c905f1a9c49946a98d5220bc3ee8313112a26345d689928fcf1a2c15487e692eb26241888974935307cc54a478d8f1a2b9a4ccc5f5153525e64bc89d90a4e27024bcc52f0a522b6a410ca831042) (q (ReplayFast.packedGroup 6 0xd742dd856f00da01ac29c883509ea278c0278b810b9e3d141608b0902b718a4322908880d7003c0ee863304fa1a2c35287dd0f66166418d804106ca0d9c1ae87db036a16ec2ba85730cd619a42b7806b0c7a3dbc0ad8017855a08bc7ba8017195200bc0b0415b82b60c4c49d8a8518163844410415b921626748ba89c2829327241898a8880d7003c0ee8d8516f624c4156868b0d4a01ac18a814914363b0c50c4149923a0ab42d9806d0a623dbc0ad813b143245cc09583171e8e08d430d883910c101ae34586a50fc61cac41f897d1216241c14f86490c96087c03589c3024613940a4917286370d74345806d001e148c2178423084e1b0431e8d8513c6015427a804f0b9e2e041608f4517f9015602a828684fb01b4319800f03ba100c02083ff106a079431e863303ba1a1473a85bb0fba1f6c3d98dab0b320d9418d822f059209f21ffc06d03ba1a147bc835d06ca101427a8b8105820ffa202c9e7062a263a201c00f03ba2a8c53784f517021a1459c427f901609fc3d843ff92ea0f3e898812487571a2462e434f86ca12d218dc6bb112a28e2171c29f079d0b4e4ff91a912150af623d854317550a1e641852b0a5a25ea13ec1e72231059e31c816684cf162417141278942049a124c67911a5008e3168022844f137c41542098a5a190a101c27d0aa5059e0658c70828f041486b40a38116028a094c6bf04c202ae5d9817c80c70a7c45040179e1a11f420d400f802e17dc00b800f1cea1f8c36b80630c8a3a8418b80ab05323442055d02b0c7a1b040368fa72286099c19e8b210c3e18740d981bb1d6e15847eb84770801018e007902b02520a94645800f215e02cc09482990c7a1b04291902b099a3dbc41a8e750fba018c31681470eaa102c26e80ab22ba1aa44849175137102ae342894b0cca02aa0a3ce750fba1a14799864714fe45744df4063801e18f48db90af016604a473e86c10a4640ac2668f6f106a39d43ee86851562018c2c187550816375474190bb0bc619cc16183350ad6136440f80ab22ba22544e19175121502ae73a87dd0f421a1454190351b3e252a031c0b317c20a64350860900c639b405540638c661ecc310856f0cba018c84a4129a056133431e90af1f4e099c1148c8f0872322a061c63d045e3d44654864f0419005e2fd90af001e030c815883501662acc5658e750fba1e2400b40c3801e20d4007902b001e02cc317863d099a3dbc06190b11326243c8ba89ce81871a1434c40418cc639ea007d0af0bf6003a00bd14515a1003e02086a1001e01b408d85b3022e13d400b82ad1bf204742c58585046e46440928e7903f2208a007ce750fc61cac3ee87390f661a1403683ad0a66003c06181df17aa370c2b98129028e05a40b386bb0f820a7c10f8251040613645b04203884e03743b04167801e39d43ee87b317aa051c342853303be370c2ba85730cd21f8c39582411996059c44d8a77127628e41b3829f21061f043249095043e192c26c847b01ba080c4104167801e39d429987e30e561a1414f90830f82192484a8167043e192c26c847b01ba230c526895300d22b1c101c6af0246150c52341679cea1f7439c8685053e425423d84290d5e27842a182211fe20e520a3c6851cea1f74299800f03be370c2ba866b0cd21ecc5ea85b30d42005c178910f028e0c54281852f09ba080a0a3c2ad097a39d43ed8743121620f44c7883f028e13644e1812b11b6126c5e78a4706360c7406981ad0a8e39120a3c90b028e13944e141298166003c06186851cea1f7429981df1b8615d42b787b317aa01b439c8365025206e429e81670d7612b44d68209044e04641ff890309da0b4c2a1839519ae0c5c3228e6b05323a3474c88cb0492153c0be82211715089e73a87dd0f0e24b4433880d1fc9082625686bb05e2080e73a87e30e561f7439c829f21063f947b8821f0c92192c11387d90f0a1cda0b3ce750fba1a140ef8dc30cd21e243e084d9096104a673a87dd0f662f541b286850a66077c6e1866b0cd21f6c3a181290d762a8c4ff84ad0bd2420c09588db02931b0c5234147855a12f46fc816704063242094c7890a06350c25840c39cea14cc3ed81b50166030c52c895f02521f0426c8ae31c2245d45748a871ede35340ab8119062e17244d74129938e2acc66540c38a6602cc0618129156e14ac3128f6f12ae13ac3e08ad1177e45d42498ab5148e04640ab85430b921aba094c0410b6639d43ee87890a66030c0598ccb06221f0426c81291fd62a3a094c53d1bf21b0445584910eee19c40ab8f810c36440a061ce750fba1e240598ab319960c54560400f9cea1f743c48685050e003c15e89e5123613ac06181290a4a17ac50791750256124c4f885d7148d04a68498a0e8187246c4bd8c77141d003e73a85330b661f6c0da89e7123a030c3e084d9143238448ba8a1b13e63dbc0ab8df90232440c007861b1f01030e48e89e71cea14cc2d987e50e121a8400b912d12fa320c1568ccb097a443c06184d9143204ac24d8147034e05b45bb8bcf04122f42061c2ad097a37e44be912d123a16cc73a87e50e12059c48f820316ee030c094816d02910af6342891f103d0a1e0598a1d142614ac7f58a24848f0d942cc404180821a842d9811b002e046c15686a10d3e181c36d823d846e0492101c3351cf20a345b140418166) (ReplayFast.packedGroup 6 0x2db401a83cb22c61b94390814308be31f40b5817f0351117e37086eb0dbe12f467d80f719de09dc0788b6d00ae03ac5f78035010203d464b80cf08be309c37a8cf9030230cc0858463084a33fc28a90a11c8205a4233830519d9118e04c8097047e05a47cf8cec88bf02d405b80b108c6117c67e8cff091636c225ec0f719de09dc0788b6d00ae03ac5f78035010203d464b80cf0eda33f423184bd1a060efc8b186df0dea15460bf818118fa30a461944bd8eda33f423180f719de09dc0788b6d00ae03ac5f78081019e0fb425e86f70dd63f04270c0351f4a168489c89e30476026420e84bf096912f607a8c9708e70614213c5571a09106e5fa8faa873f0ba420d43758bea0a7c0ef8b5a861b0dd47b8426d85de180c03641558c7a09b474a80a102a90bde463888e85af18140364293a0ca2802133d0f30981028e7a6822f210a1eac133830d08e6375c05142158c7a08bc84287ab08e6454c6eb8a00826718f47a6822f0cee0832039c1330c7a0bdc54e82ad02663d3416b8293073e2c1c17b8a9d026617d4304897305060cbc160826d00e60852141c2ad1bf22e6425e8c9d06660a0a1cfc2f7153a138c09942f785ee2c1416b8a6905520c644b9850115fd0bde09982eb8c7a3dba171c67f05c504ce57f806d146a0bac4ef831505ae29a434f8133153a0aa418c897311b61d143a6878920a20bdc63b814b029a08845798b0509ea127c7ec89670c2e42ac1578df103b504ce1568133058601b41cf81dd05d6277c51a8be900c62b821cfc8ff0cfe1a045838af303c6162a099ca3505d6277c18a82d714d204cc4b9812b17d22b8431b8093044e2bcc29c910f0d822c2c31c806303be2c1a175ca3505d61ae435d8be912e6046c57980c5160e43cc0ef8b45073e1ee43c788c115fd0bae51a8be902362b8457986370d0214ac0628b0703be2d142cb42d785ae095454e82eb15e61a0417490af02523db472c9023146a0c5c1938f1d09da2fa418886af0c562b842a1885c85d7046c16bcbe915c2095454e89df062642bc0ee82d703ce2c1c31990f3106a109a16bd0af03ba0ba45f48ae113be28d48878093161e018a100c2eb0d3601b430184e10401071e21a81c705ae433470d44b58b420e12190c2c116d50ace28a90ba834b1fac0d24255914e08dc1598321096a0952190c69d06420ba446b42df86420ba416f454f9d1a337212ac2e904a9151e29e81b91cd623540be45418d764312169c6311fd108ae32284e483d315f40f4822f04560aec169453783ce02ca241c6351ffd0b9e2fd8906858f19e433882e684232f4c1638bee841f34cc1078219042233c2107cb89041e2dba201c4fb00d905660ac8264873f202c5a2859886f7100c66f415b82b636fa0b3c97700d9012e76d81671f1d00561bd8b350afa1eb431f91931db62f1405c8483073e112c0258014885f1a046f642518cfe18dc3d987390f362f54217825084c744041318dd08a6717147cb40d581aa12da0fbcfb103ee280a230c453083e1f620dfc7010ec613442308b5d037d141e01c806f0fa2036464c450398822d8a27ec0b51e4d11b62368650881319c420444f999fa118468244e58bf63a821adc36706b5074e33781d289c313e471344b59f62414c18444ad8c0a3f42052c4890a7613d45d59045014a153a254c5390bc1126e1be8b18892f15f410641018f26040223bc6310bde191c23b44858c6211de7d98fe88873072450144279ade37d426085711689108e16e8c7906750b7e2a8869d1165080615582df0402078478742df8556106c16f42e196f61f543e78fa905c2031c09a441b85563c3c08c81151d5a1f52208c56f1c310b7e89682018402414c28387d484030b8416f82011e31029631d80b90822121405244098cea19e48884381870212ea202c5310a96357474f44039cbe12ea12bc67f0e4d080e12b8d51120105561168154825314f472c8f6d0372080c09486c086474474313864d1e3d0c763588620839f010481581ce840706e47b7825f21e1055629b81550405073e3508be9001e01042c684030b66278c027886916120c3c0ab828903da073c08d8b7b00da0c74191883909521abc76490bb0a9e1a7c3268628880706e41608ca487ff178c1f385da873f18ec208846d0a810d9e1d0839e86c313a4437431d90fa08dc440431b855a0b4e1178f4d08fa23c443742c9845e3d2438c869680832fa4020427d893e2d247b486452079056e32282211c3101ae00b830f0832057401940418b1a010202ac63d055a3d3411782c8808317dc036806b001e19f402081e103ca18b402a84f509b6259c75c8879119220ec562889680ab01ac00781dd0c5a01043428dc31cea15bc3ee86850cfa18f43608f6f0a46005c02a90b314f6199453b40559cea1f6c6d5898d1376266c18c8e210a8a26e2020c00f008214e403684f5009e07b40e789e31612077413c8e750fba1ecc2cc835d17020b045208f4502b50106035800f03ba09e43428dc30cd2010435d8055062a2834104891a80ab39d43ee8789136e45144dc4041801e077413c8e750fba1ecc2cc87db0e861f8c395873900d61a146e185750ae619ac036804100aa100c14382d32182241c14f8f710c92192c128821f010a00f406b87d902461df41b08fb9063a1bd2035c5f7001e0774319827d0d161a943ee87b30b32))) (q (q (ReplayFast.packedGroup 6 0x6141218c250df21bdc3be82771cb612045b6841d084210a40778cff19f633bc02386571a0e0fdc0754243801a0264680845701e2090c5b680ef19de09d41388cf919da0ebc3c0877f0ece1dc430f8cff068e10848538cbf081a134463e84ff18660c1472043af81e2026468080cf090210841d2c61f19fd090e0c2800d0c8a0264680845701e2033c05c8b11006a09dc37687810f52120420e8421085610b42148cff19f61ccc30f84ff19da09ec2a4868f0ff6090c0b6809484ef019c0d380f1016a0b54245400d9a12003467780ef01e601743258c970102026468080f1016a309436f8552801b026432a8d008007043c67e8d05013234040748cef0006003412dc6551a11003667f80e516da02646808d0504b6003467d425b88c21dfc3b89016801b33fc0738c97030a03a467780e516da0264680800d19da09c412d87e0801b013407480e51f82096458485a11939000e0738c97030a03a4677805d0132340422b80cf00060b5425b8655075d000e0738c97030a03a4677805d0132340422b80f1019e000c24086570caa10746838d090c3e33b413884b7001a1d9c13b400d81ce325c0748cef01ca2db402e80f1019e003400483430dee458c67d8e5b1a0601341f980ea84ef026468080e919de195468480e516da1f1c12dc5af22a5000e0738c9701ca2db402e80991a02115c07880cf0efa09dc001410f9a0a096c0878cff074a2fbc13bc0e904ed0e96682825b021e33fc1d28b6d01de09de13b8cee874b043c67f827719de03cc1d2427784ee09c41d7c4bd1a110e960878cff0132340422b80f1019e02e464b83890dca1b9c3908785090210742148dd519f6192c8648f3b1a12172c6818517214605ac63e438980ce03c405a848a821f0264680845701e202d40e387810efe0b543b886eb021e33bc07480f301de154c5f7410f8132340413a827704e233e46848ced07122fbc0878cfb177a3e941d28b6c821f1c9462f84ff0a0a05a40878c7c874b02e41a483df07450e2614c80e5193a342404c8d01177a405c67d41c781e2026468080cf0902108420f8bef19f603a46778277038d096e0058bef01d20e24677400380061fc412d8f3c8007015c3c0877d05aa3094001806e8713026468086550cae342468385c522a5002e04c8d011a0a115c07880cf017202040058c3300b2063c37a86ff0efa1d5c240841d0852108467d8cff1baa13fc2a484c703533cec681400b813234046828457019e02e405b80b10016325c0768eaf16da33bc02b81a905031fc412dcc2918f9071e32b8d09177a341a0d4c0f101323404067877d090219547d284291a122ef467d40f796da00d402b8cef01020264680845701e2033c05b84210c16120411d823f0efa3f0467687f119a23e3c63e830519f1002e04080991a02341422b81a701ee1d64612800b035233fc210840e8353015c5b680991bde0fa42b540f781e2026468080cf01721b7c3be84810852108467d8cff1e7637bc68183df16da00d48b040f18132340405c83ad01e2340c1e183b719f6438c67e40f585ca33fa078c0991a0202e407880f51a0e0f1407b40f581e20eb429980f10172342407a80f79e7633ea07ac0991a020f1c5b680ef0caa33ba078c3ad013234040718cfd075e418467d40eb8696187c1c48ced0b4223ac65c4099819e03dc07580f501e233bc5f78c9716da020401a805708be34242ba8099042601bc65c83ad084e11cc7d28281035233f447984e10b42096c3758ced038e09c467f845b0ded06a622f8d0901ee33bc0788b6d01d62fbc2ba80991f4a00d4067806f075a14ca04cc45f1a1203c45b680f5192e03ac5f780f719de033c36f86e105aa1d6437581a9075a109c2398d030aa2341404c876d19f60f3468385c5074a1e8c1a08cff084a11742074099875a2db402b8035010233f447984f9078212fc0288c2701aa341c67c8ced013232e424e8eb5083a05a40b58e051f3e31f204cc4b50b421074584823b013115465b684730aae340a239c3cb07aa0efc67d8d07177a33f2213c18508e6341468183cb077e109c67d41a981ea325c2a881a8884f429467e42e582d205ac63e810505c906a607b8cef01d62fbc0788b6d08be34242ba84270b3e06a468186e50e4203d464b8b11193a11ec2f2862f18c605b40b78fc28b5330d463e459f996e165e11f84bd8c3e33b2213ccff097a109c67e44bd8352340c36f876308be34240788b6d00ae03ac5f7808101ea325c07b8cef08b6429c86c8c27098a16bc67c8edf1a09109e67f86e10dd6117c68480f116da03ac5f780f719de3e945de84bd19f506a62cb8cff0352109a2cbc0f701e2117c684859707c20d441d28c9c835303d464b8473019e03dc67780eb17de03c45b685750dca1c8436f8057016a395413a827119f233b40d4816902d631f40828f9c8b2f33f42ba80b50dbe155c68281bf0b0b3c64619457581e203d42b0c0b508c5119678a8f3c88bf117c6818465084d12f614f8f3688cb03d464b818501d62fbc0788b6d08ca03dc677845f1a0612f402b8c6505aa086468383f9016a154c4798fc122ce34c41a982bf0b81154e5b6848b9e82118e78c8f3c88bf12f467d80f719de09dc0788b6d00ae03ac5f78035010203d464b80cf0796458c36f845f1a0a11940c286f488bf033c07880eb17de03d464b84bd19f6) (ReplayFast.packedGroup 6 0x2db407880cf017230cc79e918f0e3e1c6c16a81bf0a0e003467e865519f63c242e28d088003000c0788079192e01140008cfb000e2db406a8039212e1cc40298bef00f20124001800119f6001c06a801301e202645b685070dbe1d6468080b109fe1c9467f835110d1014e0008cfb01e2026403c800701aa2db428386df0eb2014c64b80031a0202d40b582e518fa33fc088816109fe1c92003c05300f2325c00180b501ca2fbc003800119f6026468080e517de014c0018079192e011462f86e90e1a027c61b83030e6230cc8e28c7c813f03bc03c833680a701e404c8d0100a603bc67786551a12069419b405382d2000467d800300f2325c02280f116da035458d400581fa30ca000c00516da000401dc3f51a05008600180b502d2001e0b58f2718f900060028b6d01ca2fbc0778cef000601e464b804501e2026468080cf016a00840b4816b05ca31f467f804706be114c30582f1060e0004003822319d90086010800516da03945f7800300f2325c02280991a02432c391878500a600ec1a4834b19fa33fc2108aae80a70264680802100f2325c001804521961c74375800516da03945f780ef19de033c655809700a610841a58cfe808b060c0c08cf9186e30ca01dc0e517de000c3398679016200ec65c81070089008603c8c97000619dc33980b5027e0084619400580f2325c04c8d01017202d4033805701aa03dc6198181013e340c09d8cfd06920e8c1ee800d0dbe1b9437387210f0a318c0a78cff05ca00120a7c0991a02033c0438453038e1bd209dc4c90b25027e0338079192e2ed467e809f01d2019c00182bf1f8103de00180b501eb0434155813a81ab158403cc0030cee19cc05a80ed16da01e406a8cfb016202e405b884f19de02d44268bef01da2db400186730cf203c404c8d011e821b7c39780f5084233fc1a5810700a200cc45f81d7197223ac6764053800602dc058823b048a08fc65c8ced039a014c15d823881eb03c47a086e10dd6000c05b8cb7093a08ec11f8cb919da0734156823881ab02c405c80b7109e33bc05a884d17de03b45b680030ce619e407880991a02033c21480d5196e08ec1228cb9020e013c45f8ec9068216347ea40d5816a03b45b680030cee19cc03cc0210ab20ee2023c0030cee19cc33c80b7047608fc0ec8cec801b2db40788f41000b011c5f74003813200345f7800501ce000c39885310ad900360068b6d000a02d407b80d519f603d405880b9000602dc03c8c97109e33bc0068b6d01e202646808f41196e1b7c11f875919da1954684861f202e33fa06ac0f5016202e400180b700f2325c4278cef001a2db407880d5196e08ec122823f197233b40298b090b423e9207bcf19077103d605880b9000602dc03c8c97109e33bc04c8d0101ea096a06ac00d16da001406a40f580060264680842119fe10a467d850f0c261b0206ac3b9016a3c6203cc00d16da00d40028d03000603c404c8d0122c6050c37086e50dce1bac39087851bfa31f403c8cfb01aa107421080f681ab03c404c8d01019e02d404b848108a603d203cc00d16da0014681803501e2458c37387850dc21bac04c8d01000602d462f846101e9003604c8d01001a33f40778cef0caa195c68480791a0d00360728bef01da325c0028d030006026468080cf001a33ec06a841d084233fc1a590e7056613fc63e816b02fe05b40a780fb01fa3a1c619416d8e1a1c6c0d640d58132340422a80ed192e0014681800301e202d455787810efe1d9c3b886eb01aa00241cb84c90b0903560728bef01da035464b404d82d613fc6748c7c801b03b464b80e517de03c404c8d01019e10a401e8aaf0f021dfc3b3875f0dd642a41b58097186612ac0b48b1c800b000c0068cfd009a2fbc0b6816f000a33ea06ac5d301a9001604c8d01085200120b7c3f502d900160768c970132340422a80f1019e02d439884ff09021dfc38787710dd603547ed800519fe14541728f1518fa304c0a7416d809a003467e8003013e156464b409f97de2db404c8d0108aa136407880cf034e09dc23286ed0e3e1e0404f8cfb090237f420e8421021f31f407bd0e919fd035606780b5012e3f6c07a409f9e821b843ae86df0ec600d42148c571e4a3f9c1b5816d02de18c421f404d801a000c07280e901ce2db46778465002633ec0268fc10432341c1f984bf096a027c1c5401381ce325c0748cef01ca2db404c8d0119fa115402e80f1019e00e4679806f0b5e1b7c16a87590caa342476f8cf90306455480b83a519d9003600180b9001a004c5f780e5008f03a464e40138172000c0068d07176a0264680801319de03cc0778b6d01aa194c6848dd719f6026468084290122000c07880cf0b96011c075ccff08a6120206ac78105aa0e22023c4510a21004e00180991a0202e400686571a0d00361f38d531db9000e04c8d011a0a03c40878cfd00062fbc0238c9701da03cc5b68cef006a003467f80f70536182a006c0ed16da03cc677800d0132340422b80f1019e004c240877f0dd6165c3e1401381e633bc040805d0132340422b80f1019e02d4214861f19f633b413880131cb61cd437b8e9b031630cc63e810b0269004e11f827100ba089447581bd002632e444c80eb01aa062c0c78c7d021630ca075c767072e134463c8c32808f0034040805d0132340422b80f1019e)) (q (ReplayFast.packedGroup 6 0x33f41db8455002300447538c32802306048c784c900221c6a069c03d07e233ea03dc0d707e2340201ec03d01a2034c02b8b6c807b05a4000810b1a06043c619803d07f6331c03d8d0119fa0eb422a8044807b00f41ae8169000600045b68c571a02158c64b810d231d043e0858d03007a0d740b480030002040c7438d051d4e2db462b8d010ac6325c0c281ab021b1c7c38e82d50dd63d04744809711e6341c20e84691ce1023663e800307963d0437287211bfa0232085c4d9104d03de7a080d11dfd03d65b680031e8232741058e5d17dd03ce2108bee80231d8c3808397002204ba004c009081d03c60708003006a3d0437086e50dd61c8404b8f4b1bfa107408740ef8e4206ba076c01316d9039e683839116da000c3b382d51e8201bc5f78009193a082c3e38295051635e2072c001083a10a46458bee81ab35e410540218212041c1a48020819f31cc02887f9069221a442182c28193131c76b8d048177000c7a086e50dce1c843c280bb098a13246828c3318f2325c6fe8aaf18fa10841598cfe8177000c7a086e50f3a13ba058c4c50992341478a8c32815f179c2f68970813f3a1c6824099877e01e67518f4080772aec4b440038006325c04c8b6d00f200ec68080030ac6325a04cc00300af38d464b403b8132015c01d80010a76322a04cc03b0006325c726803b00ae026476786c104c23f0204ccb211bbe393a02bc03b000605ec64b403b807633ec04c809f0192033c5b683b91e762fbc0018c97013e064c63e81991a0a33f4067847b01c6026461984d1016233fc0cb8cf900ae02ec00680d7015e33e463e861f089a33b2067c03b19f602d600083ea81631084227409f813230cc02b803b19f62fbc0018c970002027c68183b916da376c03a8d07075a0f7c058833319f102c667e84c91052003402c80d7010206340588d0510fe342414a91650ece39fa058ccfd01ae02bc7a18cff08423762057c6c31a11027e0018c97007633ec02b8333097e01442af8f6d0d82047c77585a304be2dea04cc003011902563298d08811b31e464b4057800200ec67d83eb16da000c64b80571a0e01b41f9807998f20ee202bc001007633ec1f5902c8077000401d83ad078e014e03d8b6c80772fbc214835d08f6000c64b80130076015c199805280af000c64b800d16da10a402b823b1e4a1bcc3c287d880af000c64b833319f200345b6805701ae0204000807902d2317c3748759054e3a3413782850dea33440c681891a0a405c6198c7d19fe042c64f88e080f3000c64b833319f200345b680570852035c04080010fb21dfc3be8771054e09bc37a8cd1031a06246829017186631f48508cfe80a733e4045808d011e3cb463e8ced08960bd444b403b80262db45f78cef008e1d7c0098b6d19de2fbc01d804788521bb43b987c30caa08fc6848ced0c3e0d1467f403b99de2db4214803d0006325c3b38fa50432084c01d8cfd18f20ee41f386550a66342201dc34308aa0e641b58fe706da1a4c2b891970f7e195436940218b820e9a009c043000d003622c84571a1221fc68240038002000c005ce5316d9001e0008de68007069c03381431e7a340c08184651a0a000c0038137026a30a44a380c918fa3b1486483a919f633fc1f085051aee3402003c00300ce069c0a18d0308ca341479e8cfd09f2001c005800d195a12ac25f8cfb11e600e40d08cf918fa020c0c2810301b2015c5af82c303ba004c72e8e8d1f222fbc11d827b02d63a42009c3430072020c0c280d900ae019c6778275184e1be43ad8767205a0dac1b78397073218cc26584cf026e095c16282f3063d00360d08f6c8017019c0d38462800f019c0d38c291e79000e03381a71e7a0aac75d4001816a000c005800717de0394009800717de03945b680e919de0004682800b192e026468080cf004233b400682591f8100860c2845704e6036a006c00717de03945b6805701d233bc0008d050016325c0c280991a02115c00186770ce619e406780b703ae08e40ec830118fa33e404190de800f0004682800b192e0264680845701e2033c00384810f061c843ba800b0042325a003c0991a0210a467d80070132340405c841d08421ccc67f400b80060afc07680f31f81001e27f8007001631f40068bef02d6325c07680f30076013c7e0403b800613fc003800b000223bc0b486770ce628da006c001000619e427f800b0a4202c4024841910d1002e001800702d213f2003c0991a02000468284570006033c0038bef0102002c64b80ed01e62db46778057006a00ec0068c3300f243ac63e804700a6025467c853f0dd101e601a805701021c4437780af05360252029c00302ee0c0a01dc0011a0a000c0c5818f032231f46198cf905b22382006c10d0329002e0038bef013234040008d0508ae000c07880cf016a069c0c2800b19f20034619804519f6014c2a487570e4606ac79e813f0075014e0008d050172134426381a919f90116214900718bd002e0008d05013234040038bef00161dd2009c0f51e79002e0008d05030a0264680808108ae03c4067871b0e461e1424086c30842342467f861f04f6002c37a805d19f9001e04c8d010002341422b8003019e02d407280e901ce2db46778c9700ae001c0068cf904ea1dd4140871a801b04347d14007813234040008d0501ce325c0748cef01ca) (ReplayFast.packedGroup 6 0x9c68086fb17de00d467f80b516da02c404c4035804e34040048cfd0022340c1f88b6d077e00440138d0107e22db41a58435011e001437d8bef001233f40288d0300063d0436f86e50e021c843ce803509560e1c1c683ef16e2210c0818105186631f42648e32806b004468180050006436c2778c33098a040c63c8d05186a015a013c00919fa00446818005000600041db80270f020b5401a8cff006e2fbc7a0800a806f10f46454027801233f4013803b0022340c1db845508f60144001801316da0374023803709022fbc67f841d1e820e1c1c686e5080e1c843ce85a1001e13c426284c91a0a30cc1598c7900af31f46fe8c9680770014558403781ba011c0798480806b004468183b70ece02c48534027802200140008035005e0d2c0938cff1e722fbc210800d004e2db201ac4ab19fa004468183b7000a000c000802716da037401a878105aa1dbc0738f41006e13cc5f78cb90d42322c2d083790c1d00d606e80111a060edc22a804709022fbc20e80ba804f12ac67e80111a060edc22a8003016201b427783f71bc20df43cc8d070ec600ec1cd4009801200d45b6400980121db4680400980122fbc0138349001a10742108cff011e11bc6ea80571a12194c7688d0680af11ec0008bbd1a0e195c677828b10ca0332006c0030022340c1e88f410dce1e14372872101a20014240845708b2114c6828d0919fe30d4047859f18fa33bc6fe800d192d00260088d03000a000c0008c8b0df610f420e8d0119fe114c01a8b6d01ba0f4402387810efe0b543b8800900dd00d6028800100ed009e1a480111a060014001800101f6040c0828c3318fa01640418187004e2fbc64586fb1a0200d4064812f0e0e1e14023807d16d9011e00286fb1a02000464580111a0603741e88066806b10f467f8453075a0f7c1ee8b6d1a0e0374033877d0dea09bc06a902c804f040c619810518fa061c0418059004e0d240088d030006000401a83ad07be0f741ec8b6d1a0e34040688f4100f61b7c0b58701192e46d4682819908ea2cc40668d0904de3bc201ac1031866041463e81870212041c07d80111a06000c064812f0e061c1438f86e51bfa325c03a8b6d1e820f441ea80219a02341c23487e8802301b401080011ca62db402b8bef006a03440088003075a0f841f383db00de34046838cfb05aa011c3298cef1dee3422010c05717de00440008e5316da000c11d805d1a0200841d683db196e10a467d4021804233fc6f7801080430174680823b000200147298b6d00ae2fbc01a801108a6182c00383ad07a633ec68384bf0042033a02ec001002211a41f08fc50b6d015e0008005007f322c29d8ddf1de500460008e5316da000c67e8011007e3404071845501ba001c67d84bf00ae1074240878105aa3d045f784471b71015e0038cfb01ba001400180011e720e1c5f7834b1e8233fc373842122bd00fe008803f19f6001437d8bef097e01442ab8d050ac6325c2ae800303a2139c08f843518fa40bc67f816b0a0a243201fc563192e155c68281850002394c5b680d919fa000c1da80390dc500f607786e4802333f40008e5316da000c27d80111a02158c1f6855707f2325c67d84f91a0e03646798e97015d004627a800515620eb40008e5316da115406e800719f601441f98d0701ce1e042408657083a194c677838d1a120a2c1bf82a6800f001400180e50fa23a2c3ec4005800605a401e8bef009205ec0bc8c9718fa05fc0088cfb000a340407081ab0e3e0b543e8800716d900160088cfb007a2fbc0bd8c9702f231f40bf8169000600040028b6d007203640d5871f05aa01bc1d683cb11e6340c234848f088a16da002c03d17de01240008ef5007a2fbc024800119fa3c4c0088cfb06860fec681805d007a2fbc0bd8c9702f231f40bf8083009205a400080a900ae301c12e8fa11ba232e46768d05007e070477d87650d963a9c00240578006000467780df03561c7c3b38efb1a0a098c235848f07fa3322008c03d17de05ec64b817918fa05fc02481690002004422180d300ae0fc45b6405799fa000c06c81ab0e3e1c8416a8057197200dc10983bf19de340c60385b680af1ff42218d7f04b2098c6778ced09f2036a008c03d17de05ec64b817918fa05fc04181690006340407081ab0e3e1c8c16a878500ae33f402e84551c8e00445b680e3006e019c14e8cb9117633ba008cd0100ae33f422a803d17de05ec64b800302d2038400083f51a060edc00840578002015c8a88b6c80af00f45f7817b192e05e463e817f000605a468080e103561c7c16a853d0002015c01b8cb90fea1b02033c41d087a03aa02bc067007a2fbc0bd8094807b05a401e8cfb00ae2db40dc8c97012231f404580971a0203c41d680e307a20d246818873227103c606880031e8203c43728d050e42403a04bc09118fa06e464b805716da00f467d80971a0612fc1f685b708820e142ce85a30415025e04580d102d2000c000809701a633f41df8f410dc21b9437587210356428c0c18d0519f211ac45b884719da119c67740d387b23e4a04bc03501a2107422080971ba21bbc6828721214502460dc80910a7a34da04ac53d0ada22bc5da80e280f7061c01a800307a603dc7a0841d08421b7c67f870d21d613fc8d2809480af015c0698d01007a33ec03d800107ea340c0b4800322a2)))) (q (q (q (ReplayFast.packedGroup 6 0x1acc33988270a623e3455540d5a37e035435a806d0c0a12ac79581dd01a22b74340882713b6018c5188e2714ca013c31e8ebb1732047c558896f1ede2d3c43a812b09be3d146e98b2681ab46fc35a85e51e56077471384930c5a035406b8a531d76256409584df1899035e1b28d1f015d035625580d18d6a01b430286b30ce6209c6dd8aaa819f44c47c84037820a1bc40bb803681930aac015894880cb15f4032849722a60a4a054c67f1d25017602e806d1c5a13ec4a191cd125207cc05486051282204436640a980ba01b4051c4fb1ae501764a285fb0152191c4a1858301a21a74051893b0192017449f40c9814624ec06a893c814702a432389430b061914067894101921f743d08789127a25148b88939169245b449f840b0a8a028a06ac545128a03243ed8dab1c520c5c06880a90c8e250c32281b5127a1a1440b849900da036406a80d681b30ad45eb40d7906e013c289800e81ab3b9c09082c681a714e45d28ba281a3251406781cf128102a605480cf128203243f186d7128a1a147bc80d10906245a054c94501921f8c36b80cf128202a423d87db1b5624f478d893f06ba383449c83ab12762e0c03640d1928a03243ee87b3019e25043ed8dab127a3c6c49f87e30dae344414c80a908f63f7c2a180d10ade1e240ee859102aa241400791bb04fa24ea068c62d16e616541ae81dd1c1a003a067c945019e01b406487dd0f12034c4a1864701a1034e31c893d128a019c3d688931276302c49c835d211903464a2823b009603243ed8dab0fbe24f433e8f1b127e10540628939009a2412025c04b0165033e29b8916819339d44a240bd86323e0a05dc527093215147058cdf0ffe1ecc3d0843b0975011e8358046816b1a2c17340b1a17e106a057c52b069d02a62f983d6814b12941c140a38a4a3c42050c5870b7d027e2928f7a813302f411840438086290204bc58906cd025629585fc8123160c196408f955a01b2046c0a3042902261b9889280fb461485782e9106e0724204404d862a0132010c94f004101ee3028b7080f3191c2f68f0280ef21dc4e9404581ae011201fc03f13d901d62fa859880df0ab447a406786fa34ba02ec2ab125501664c5837680af09540e740538b4a169a026c52f0c6e1f4a024c3250679011e4378308807f077c533403d862a024c09681730e2e1cfa01dc16314c500e633f87f3171e1e3c429403589ea1fbc0524027823a162c01881e1189d00860f9800080271a1c65085bc80230284134400d929e0002005c2d719790026322831709c9001e176869b00da42bc155826d095a0b82002c88f1d65000e19f8f29067500060028011001233ec0138cfd000e30cc08180011a0203940018b1d16da003440a8bee80072e0463c856b034638ba000c02719fa0024008800508d200040018539098619c433c84a11b9a46248b383ad01e9000e0038c33001233ec0088d03000a2c745b683cb007d00060138cfd08d200041d1802719fa0024008800506a6142c55840018dc21d740138cfd001233ec008800500020eb41f2848907c62db46458d070d6a00e45f7800306820d441d08cff084a37fc1b64003804e33f41f18d0710520f940038c330206000c33c8673117e082a001c02719fa0004002848919162fbc1f18d0710521b943908469000e30cc0018c79192e37f463e8f2f00162384785869d0655002e0038c330206066c83b801118f2159a003c02719fa0044681800500060004005802f020e04240828c7d0042004c0038d01006a03d436f86e50e021c8471991b501923414244855b1916325c6fe8bee806b11a41f187e8800f004c5b6800b004e33f40048cfb000e11645988d0880430424083802f004e33f40048cfb0022340c1d683c307920082005c00919f60044681800100160eb41e58052801700ec63e800b01da325c0048cfb0022340c0028003000200d437287211bfa2fbc04480491de6322c08f812702622522005c00919f60014000800b1a0a156c68080e51c6a2db4006803c801700ec63e80111a06000c00091b50e0a1b94005803f800a000c0008f41007b00fc5f7403b80120044002803b192a1bc45c08036807700ec682818f0022340c0138cfd001233ec0018001192e15ac0238b6d007a00d2023c0431de900ee0048011000a2f0c404850b006f047c0278df8806b00e48b14027801233ec0088d03000a000c1d88027095614e42618109006a30cc26490db0f321d8c38081bf214e38cc68285a919fd00d60138539001200442618109095633ec1a18d030762000c7ee809e804f009c000801100120e4403684891ca61002013c0111a06002467d83b1000a000c0008c8b17de009c67f8425006a30cc58e8b6d140a3d0404c86df098a1d6463c8d051fb6325c0d1804c806b009c67f8001000a322c5f7800919f6004468183b10006132403c800a804f00040028c8b17de009c68083910022340c00180371866132401a84f90ab6325c01d911718f900ee8938dfc806f0044681800919f60ec40028003163a2db47a086df0ec63bec68290a1011900d6000800519162fbc0138d010022340c0048cfb0762000c2648ee50ed21dac3ce86e709e23d040078b6d1bc617ec68340278022340c0048cfb07620014000845501ca035c003848116da1e047538767215230ca004c0111a060014001800919fa) (ReplayFast.packedGroup 6 0x17c43488d1d0c8e0a7468c8457002604b4335857900a60b3a003c6a104da03b418a8a2f000e03cc0f989e88207040c18a826d145d040e13689d881db28b418a89d680570ba48c2862b1dd200ac2c184370206074a015c2e904aa18ac0988327215e079c100802b20661a7416d820d0c123e445cc8c9c805718ac09890af03c200ac82982e904aa0c9c0f38201041a18247c88c9d1c6a03b2015c62b1dd242bc0f0918500660aac015413184aa3ba485781e105d2461406f813103ee0b741aa810305460eea098ca45086d037e8c282ab0b061a7433d88cd01bd04be2f6919a825b15dc0094127851a446a091c373116104860a9843682230c34169410f85723fd2086c28b052d042e60d806c820f191c2f385710c5a004c03c82071b29041629d87a481ff01b4174800481f719f43cd40a181ea2e7a00bc0171c91014e00b8122804b005c37b400581420014300857b0d3a0e842ea82b71066210c5b840058c0215ec34e85db077a00940fe83a10af618042ed87ad0c7220cc5e28053000a231c6ea40a18c0215ec050869d10663a5c819885881ef446c03940cf819e0ce200ac4130029033e6fc80cf1e8d03d60f081fb045a3d82079c2ef04da0032076c33f054a394a047cc17037201b4144848d090e21bc441833c810b0df408b849b0942287a041c6811dc102065f4895b010225c433f8083124e015c0ef808481072fa44ad808112e218cc036808300ba20b42fa808f126a461417490af03c2136c0948963122635bc1b283130071023e31e8be912b602044b886330cfe020c02e902b1ede244c562896c81032fa44ad808300ba20b404089270c6e0c4407680730b8e17bc16987c90dae36ac2178c6b12c6023c49a40ed80da18045b8806d0c0202044938be912b620b40ee81e301da258c340806312263a5c08a885881db180453684f5106e2cb2040c06d0106020402e408381da2fa404140ef853e056c2424083810625c449381df053e19fc4ad88a100ae244a076c083055a3dd47a6863d02960c5c04381dd0afe160c84e89691e1a1914347840b0d8e1ffc3d0850d1ede25b2043c2ad1e9a08bc74a832f1bf1020e04184e3124d020e5f4895b010607d40ee806d0582021a041c29f17d2256c04182ad105a01cc2e385ef0cb61f246d58f9b062e3d1c185823701da077459a806d020a2162076c6390bde0a7c32d87cb0e7207142768912810f18e441680670112258c4398681010b018c4894083905a18c4317892703d2256a040c37f12ee01cc02482e91269015e49381df12b618dc08d853d0372258c2958365053e17d47fe859908f61ee45d8878f1f9e25a200bc01700ae31ec342801680af015c3ee8081002e073c3a68087110a020c07688a28107020c04282fe81db1f6c6d5822f002e1a2c7a483170d8e029c322911d049d021e00b85370103005c0e78081175e3dbc42f808701061f743d081b70e7a2152040c7dd0e7218c404081dd01d9020600b807f97d2003a02bc7dd0f6603bc3168057002e17ec03f8083010e02048c282e9055642bc0f081dd10161654127856f0d3a19ec0788c8517fa05e412440f18d3a40cc1ab803280af163400b80830102021402b918505d242bc5848bf1190224540bc8e3c81df1f743d08739002e020c04380ef0a6e42bc0ee80f1175e216c2868f6f10bd03c631880ec81df1ce40408085215e07744f090af10c62ebc46f87a10106021c2868f6f11d103b60408085136103ae33f8cba81cf323c47d4017802e038e2018020802f038c424801710d62fa446780e70c720b8c47b40e7802e21ac5f488cf0c6e038c424852f062a020c04386c11ede14e447688d9036e1a046e3401781c620d431e88d901ce1d4407588ad1b763dbc46788490a5a021c0408017099a15bc2be81dd11ee0d9444640eb81c621240418081010a0bc418982fb05fa0c5c15488911ede0ba478784d7067239741298be281cf020c04387a7036e3dbc47640e588fa18f4117836081c740ac43580c511ee18d4040808503be0a7c2fa824b0e76046c5f487af11b2091c46740e1883a282206fcb9f156237aa06dc1710f3e142206cc62322b2189a068cebf219e159a057d1870cd202ba010c2ef0041012618c80a6806f3a340244027862e029a011c3190f89008601180d1237e389c01040239e56077406880230d6a01b43028e2714ba191c35991bf227e17943418671104e264c75d8b9912662d3c01386c50a86151406c8a610a1600dc15840278ffe200c3c486d718ee0b4c52c802713d503662a1854514c214c425c40d58ff61e6c45e40d18d6a17948df80d501b6209c0368f2b0c0a077406f8aef139218b433f80d10b2a19a406c8aeb079e151407f8a8881a3037c8df80d1104e03544e491470d6a01b43028aef0cfe18b43db87d7029203641e740df9e56077435a806d0c0a1acc71391bf227e209c06d85e50d0619c4285853901be2f5c013874906ba12e40e58279221e150c0708a6513b625bc5188b4d15b903861c987b11b56253c364831706723d1c14c89a51ffa37d40708a530a5e2652070ce43042210ac53f40df9c4e3aea06dc0d50d6619c48df86b511c62b94036811b0e9218144e88ad315f60b8c0138a2681ab46fc25580d501b6034456940dba37e1ad4036860515f618b479581dd0956179406b849515ee036635a806d0c0a)) (q (ReplayFast.packedGroup 6 0x202c2b7825503ca0784055805f0f36001c29789fb014a210417b40ab8146003c04181e504aa18b42fd87130fba1ecc0ee85950ade202c0a4869d146d028e6dd8082813b1a7402b89ab06523c6204cc519000d020e0e787130fb636ac2c6806d215e461403d8b7b03da0c5c1948327005220e47be807d85d21abc5d58c2c80f742bc1748339218e2dec16e8e8d1ed501d64778006803301b427a8be901a600640f6800e80d318b42ca40678c66091a02cc06900ce2a6c57e8cb300ea299c1749185010201ec02c89dc80f7001c0b485290626053426b8c8701b61cc478a8de7182a04f459f407580ce2a6c154831900d22bf40038501010101a657e807514ce3dbc315897100ce2a6c03489dd06260d8c1138af080eb01a403382e9215e01d4039859b08460e3c204913d0562432476f8609189501d685782e905563dbc4a3863d218d019e033807512e201a4659800704aa299c57e8c7502362bc2033cafd00ce36ec815800712f201e61568f49200a3dd203ac2ad00ce31641108be914660a7c31889dd062a2b7c8878093049a2c34587832f1d1a33a45af406791f2019c018c49f0a6201b45eb811d09ea359c0188823036622e2018c031016e0262033c08100d22774578806705d628cc18a822715f901be63b84df1b1501a602c8a670d2206e4409811b15fa2bc4040812b09be124c0348a9b02ae09947b98d4d011e101414786af013a150c56f84d50a56400c3ca40698102046c57884ed0c5601645338a3306220c648ce81d501062fa456f40678ba20b2427b4059a05613b402c816322562a6c51983110c562b7c08d82e915e2209c29584d9087e2bf202cc1b90a7a0ba412a8e5900063db407480aa808f08d402340578556461485782e91d5a364a029c2ab05d2251a01cc6390afa00e2020c317025d008631c80b1024d002e3cb888a800f01b40058006802b0c5c7374007802a001c0838020800f008400a81cf0b1a001c02080530d3a0e7a029c0150042073c00382e9215e09540944041804200542fd80070a7a3a3c4b5811b15b2203c575401580a6005201cc0d900b208cc7c74015800e40ac003853d00421a1451580150bf6420c14f86450c8e42545808e8f08f6160c00786af13c6013c85d8b090c510086003804100a62c0c0108adb06ca00e451781df00ce00e40298b030042001c02b8adb06ca14ac3dc878f00dd00e6003806900721fda037c8c115f101a60038041152e01a4531808100a62c0c2fa802115b60d9429583190c66215c3a2919d15f101a6857803980422b6c0298b030c66077401c8aed202a0d9404085f515f220942cc406780422b6c0298b030c6601d2029c0c5000d010608d8aec8073046c00340358c8a191c07b40219b92001a00ac62d0c6228aa003c0e3000d002e27d8020800f002c0368015000e25e42c08dbb0069005600580150c5a2c0a003c00b00823494003800b002a00e45814041801600545818007008200e65f48adb0bea20d45768365007101060058015160628bc0ef867f13b222845f48ada802b0104085804103ce02b4036800b0082079c033801500a5019e317807b15b5014e02081e7001601ec5764015808225dc00a800b000e1a043cd87d30ffe1e2c029860513b201cc57c8cdf044e1552029c64103ce16b41ae8cbd11390106005800700da010451789d9010a18c414f858115da1a043e984770f1601cc3d68adb114207740a0835d113901060368605014500565aa8ac90a5e2712005cbe900161a14003800f03ba00540298c6f16aa0a7c2fd8c7b00f242543ee87e30e721b5c2a0811111922b6456489e31492160c020918500fa223a029c015000e2da200ac00b000e1adc3428cb50c622842005c00b000e2da403686a117d2003c0f281e10c7a3ba426d8936801700ac29b800b000e01045308a9321722c04029806721fa00545b48dbb1491019e18c82a90e9e1d4c3ef8747100e3d6c6188af480a729842fd8c10802b088431586452235004e31e8ee90191002e029867d00da0b7c00980b30a6e002c0ee89e91322018c0308a4e80271a1433e800713aa31ec3ef8eb117d22b5a005ceb90d0a001c059853703ba31ec2fd87dd0fc61ce436b8111130202cc0ee85fb0d0a31ec3ee87390fc61b5c08887bd0fbe078c29b867d1d6228443d68015145a212c3238a1b1ff624843348208800f001c00582ad00ce0c5400988f51455004e03480130016019c18a806f145d01a6029800a80cf004c005800713aa2764029c2df0081004e005800705de0f3a005c00700160c4c0098a97040203cc13689a91475004e0058313000e2a4c44f80130d721a1402085f7215e46140ee81e11b8636542b78a950c7a04c4078831704561882005c013000e1aec35c884513aa002c4ec8685008217dc15590af03ba07846e18d950ade275c34e89cd0cf63fac5cf89c48017001c10080f304da26440f989d6800f001c009853703ce014c189800b13b1014e0058a968027004c4c0831313ed004e18883151341001e271800704aa2644009810313b203b40f980f28027001c271898100da0a7c12a89910d7202cc05a8079189219140768bc50f5a1804224400789c61ae418a82550c7201b44f48007145e02cc0ee801301da019c4498a1b06ba1b6451140138d2207cc03c821d05422484034915b0fb61d0c3f186d703e6) (ReplayFast.packedGroup 6 0x2fe0048216816b00246b740b38012469a058c00911a102b60048ae68157002452f40a580122a42051c009159d02860048a548137002450b408980122b5203fc009138101ae004898680bf002452d405d8012288202dc0091501015600489fc809f002451f404d80122a2a025c00913d9011600489a68083002451440398012274a014c009132d006600489ca802338546d58d0d1c41003e24f8006801b10dc0724009801240ac006400980720044014800f003200240cf8a3080730064014868518f61f6c6d585fb001e0024008800d0c620a7c84a847b1efe2a6453288051c8500a600690af00da17ec0354011818a0032007c00d018a00340088dc9001d0046008800d1d72278c0148237018100a60088255189200a400c86a10c1243cc7a382c1050500a600c8009007225ba008c22f0c7a00340b480190d4243cc3048ee91cea1f8c39587f709d200a400882ad1eea011c09080c280530774117823b05320a8c12e821b043e04cc19781c31a51003600c800d17d2003c01486390afa14dc0f181f704aa0ba41d98327084500a60048be9001e003438987df00da19f412a9185008218ac35f863d16a607b43e980291566292403d84f5082e0ca419388b8808300348c28be9001e3ba40208b7b13c62c2421b8f6f01b10106774800d05d2095400c86a10c122fa400785fb00da04c418b8329064e0e3c6448f6f1072001c1ca85430a0a01f46b2802f1baa2e64472400d97d2006400680b30a6e028c2be88330d4201040258045116a10644349036808b001c0068537008a01b434280b3008201342f881e3014618e441986c109b6148c069404d873a42e41a6404180da006400680b30a6e01142f881e3014615f431c88330d420ab4020803310b20d6c02683171d42191406d8bc4809b2d7c2a78160808300640068045055a15f4350869f0cf6044c0208b5e802f037400b40478196011a022cbe9009a003405981dd00321a1402289bf0bf631ec18a87dd0fc61ce436b8110808b013400685370032038402780b1008a0c545b44045809e0064006853701c2013405981dd0c721a1403683ad0bf627244ca8e75016a0a7c3ee86450c92425439c8789213e08841258f6f008a244400384eb09a5013e251800c809b003429b863900321a1433e898518f61f7c5f48a151d62013439e8290809b006434285370c723dbc0528924801b003431e8ee9009e0034175800d009a1a14003805b03e642e48ad87db1b561f8c3de85f100ba015432385bc80bb002402e405b801220bc52c404d801a18f400c868500123dbc39e800715de1a9c4b7403980123dfc491400d803200243508be904f2003487989db146229d405f400d97d2003c00c803903e60b04006403980321a1400489eb14ca29444c98b290be218dc1684019801200e402f8be904f2016c15682af003201fc5a98ab319961794026405b80b601fe02f806d0bf601fc035c0030159016e01c80090112017c5f485b300b61aec5948ab314921a2c01889a305f231ea02dcbe90072017c13c806b0bf6016a035c03900be3ae4035804d006208f400c404d8072022402f8be9001e2dec09b85fb001220647ad87dd0f121f7c0078d8504f203ec4e3804d01363f3c4de89831326243c5dc812b03fd01ae01c805f17d2022475c800f0bca01ac018803900be2fa400782c11555026e18a80aa809b002433e804d144901ae0048abf0d4a001c09281cb00323b0c4b286a715c5016e004805a809b2b4402689ce80bf160c438805f0636017c11785831e1a21c40078f49055a07940f080e500d5017e6dd863d1ede002401c8089157e001c31e8583013640ac52480a10a8a17ec3528cd70fba19143d0805e8143002433e8a8f139e4494562409b801200e4044867d147a294452e862f1ae240ac4c94089855600e40448be90d3a160c00782e9218e4442044cdbb10e2160c34e867b0072002404d80890142206204dc03910e2160c34e867b0012028406f8ab6811321c431e85830d3a19ec38987db1b561f743c480390012028406f800701121d54322809b1e1e124478d8ae2813718f404487550c9a160c34e867b01be0c8c11480e910e200e471180ed0a7a026c0d8817d058236da076c5830d3a19ec43880a101da0ba461640ed8d3a44ea044c5830d3a19ec438808901ea03c2074c67b08fa3c3478f8f0d045e363a06fc5830d3a19ec253887101ea14d4044c1e5001d00e631c806d0112224c29b80b30f5a037c01c858301b2001c41980a303c603fc010868506ba00cc300902502b203b45cc80e9193903b616080b281d30a6474c88510e6618445e284d90c8a387c3ee87e30f121b5c26989891fdd037e31c8f6e81b71a7c1ac40d39cf624c43538202819313d44b340b1850e17fc84140ad8d5e150c1ca831705823db2001c1b9091a0b0400140ab944a31dc491404f80da2fa4007804f03c2136a02eca870d4e0172052c6a7000d028e0f580b281070ba44a44069910e01b2004c083106a00240e7405fa136367a004c0090e261f743c487b30bf602bc00480a3010618f436887130fba1ecc2fd90af03ba01a438987dd0f1219a426e84b08013020c02f80a30012041c56688c5001e0784174812901bd00260838acd01064244004909c80bf017c815808280bf028c31687130fba1ecc3ef85fb010619f400781dd0b2a))) (q (q (ReplayFast.packedGroup 6 0x7bc5d4805300bd000e00580c5001217d4036806101720034047852b01360a7c00f847b091a000c32f80b7215e1f2c0a5905d0075007e295800b018a008c044800d022a020403080b90d5e3a1c2a1805701fe00ea006c00d230a40ac00f869d199d0036006805f0c7a0254047902b0016006402c8ac5009a01e4056400d815e0034154804f03ce00242fa81dd0476023c34883190c7a01a4013836500ce029c6fa87b10f721eec3258649016a0c4c6d587430ef21cb42058e2121820b342188433031e11fc32a8025043e1bac87740278c7a02546dd808f205601fc5628058801b02bc02781e103ca36ec03e80b100b60ab4006800b045e18f40138f750b06189c01a814b0112199c07a80ed006501f602781dd03ce00242fa80670f721e3c1b2809f00f902be02781e7001217d40ee8dbb0142035c24980aa809f02546dd801f02ce00242fa80c7014209ac027805f011e40ac0578313005102be29587d70fa61edc3c580ae818f0254047902b018e021c31e8059010202ec0528ac50071031e8158019012a36ec047826b0c7a02b40268d7100b1025604a8c38816b191432380b48183448c03240bb89be0404708407782d201dc020831519c502e6026852b00b500ee292852b00760282053c0a700e61a442da86c710061b5c3ff87b300da25dc32d8009040e019a04cc6910fda1fec3a5864521fa08842c7408f811e18b4004809582ce007a047c62b1b72034a046d18b01ed01c615680708117006418a805c80f7461c2ca81df013501c665490e5061d018606284ed0c76018400682ad00e2054404780230d5e160c78b8c5508f23a6431483051cd50196032856680e3003403881190a7a06e40be8f890d5d01c6006806119ee06e429e88a901723c5a030c53d01d2018408782ad20d60302032c5f91e2d018607280f501ed00367bb815301160ab408c800d1e9900be0118061004615f431c91930d8214e407084b300460314558401f8046190402c802f003e01b2017c06d090e02e401181050c8240ac7c6857d00ca00bc2d585df1e7215ac59b833506fd0196238831c805f079c011401f804640ac0828065178a12cc017801f02450196320902900c9008e5f4800921e601c4815807b00e615c434686470d9e333418b863d011a04c4011407b80e220d400490f300e201ec03ec0e11f1901ee039857100f601cc05d80ac80f7125404a407180e243cc30480cb001201cc03d868d00fa2d0c025407d80da01cc2b88ffb0f7e1ef43da87b310061f341ba809b230e196436282bd00b901ee857807b05d22dec1938d6d08da3b7c03e40718c8e01ca037c43f00bd01ae80d80a5015602b418c900080a302fc022806b00a200a2018c10303f22dda003c0e1018e06cc07885690ace0fec746806d0d820fe41f080c9000e03ec33886750c26176410280d8802b095401b806d0b660ab400a80471071005607086c1006218e45f4801480630ab42d9806d01c21b0427a8bbb008e03cc45c401580120ab42d98031010201bc00580290072006409580e110da005426f87910a861c2c0a2406f855a038436080e9061e186c11b80c101ca03da00ac49309be04ac661836500fe03a400a830a807b020404d806b0096017402090270d5e0d94095901280630384040825500da16cc1568047006e20e40388f47046e162c0188315009601740208107103a01ba018c25501c23a3c360863900da16cc01b80711e8e08dc2c581690012002c315803103be026c02e902713dd00de0d98036806309540708e8f0d8218e415680470b6601b43158081107201c41858f4702960a3430d8615046e18642c580990a8603cc08380cd03760cf414c803d0062028a04cc00902d2002c07085690aca02640d3867102e20ffc38a807321e637ca038c25501c23a3c360863900da0ab402385b3107205a4067910f065e0cc42b484a901e6033407c807109ce047c18781090c3603da067c2ad00da03843608aab019e13d419288b9107203cc5dd41078096017462d804081271bf4049817481ff0aa418c80fe8127024c02a41038ad2159c657848e8127024c02d40ff82561b52028c00b0c621f4c3a38ba90071006e00f801b00a2287a003c51b000d03ee28e800681ef147c00340f58832001a079c54b000d03c62a6800681db057400340e982ae001a072c4a5000d0386298800680fb01f403640838556020a06bc63301ad02de81585cc808f02dc0234021804216c206fc63d1dd103661908c9c819306742a7403d8a5e00f2061d02b0a8d01a629280599ede001a013c073004e0232018c08901360c54113808080172fa4034852f0112036402c88e700161aec064808101420d8c01880c280d32fa406c800b00b21aec01c8081019200a41b180690089032624f806d056a0322034cbe900b20364473803080172fa4005805901b2127c24d806c801701cc0048be901b2016429180df00da127c034831711ce13d458c90ff06e20aec00540df97d2002402c80d9093e01cc03684f516320d741bd8b410a8611ec0a388ee80d301a41c040c380b614bc02240b58eaa01ca02cc0b502c6030a011c0a10046016a004c00900b100d600480348077002401d40dd80121a52040c009010100fe004803e80ef002403b4073801201ca06dc00913310366004897881a7002447e40cb801213da061c0090b01) (ReplayFast.packedGroup 5 0x2fc08b858309ea14e40058be9001e001c58c815f06ba01d407b8471117207e40ed81dd01a617d46fa400d8006045c29c86c1000a046c30d800d001e0232006c00300da20d42d9858b003a0214584828d000a020408d80090cfe014427a853901a2000c29c806d09ea010c08d8005017e2fa4069800b010a002433f8081001a069c7b38092801b01947468502800b000c08d806d1d72162c0168005002a08dc038400580063ae42c581e1010d000e036800d002e0ba400c800500e6191c0018681162a01748a98ef7053e2c4a001c01f002e01b41748019000a01cc323868d00220bc4006801b017e000c04780d4803f005c03682e9003200142f780728033005c15582e9001a006c555401780220bc4006801b017e000c0478021001230e405480eb0f961d0400b804b005200fc2418f7100c617d4260864504421044050401780220bc4006801b017e000c010800918720094039808f0632026400b801105e2003400d80bf003e006200bc01106321a4400182f1001a006c05f800901521d1415482cb03e2023c61c919f059a03f486085f50ffe390c0c580bd0c92192c3e9878b0f5e01ec2b980170082026c61884ae802f17d40548729053e077c5ea821f1f160da400b4021804a01cc00882f100da00343008027063200bc322802116e2427c74b85dd1f1e0a3c7c883df041d00be00880270632003417880812036006c05f8003011e02f43fd88010d021d1c5d480ac804f003400882f10102006c05f808f0052017c11380aa804b191c0088003001a17bc024804b00be0c4434084848037006c0dc806d182e0034244848d016e032441c810d090e14f4062802f0b06027401881b900da305c244848d016e032441c810d090e14f42ab8c550c52046407388510466030a00dc00d010206e429e816900220bc4001808f0d5e2ec42a18dc9018a0024011809d007a0904188874500d62ea4037401197d2006c008802500c2016c0018081018a002406d836500ce1ee43c788c101490096006806100aa077c06280088023006c340800300da00340088045017e015402d82e308ee018c004807303ba0592008c2ad04aa011c0068eb900da020401b80151072004401480bb007100460068025092a0ab43408003011e0c543f68f5d044e136452b807718d20042012c0410176012a00dc00d009a018405680190116095402f80810256007c004801b0c7215f45f4910f01ba00dc00a81390a8a28dc5ee869f20d23c5a00fc00d00ba000c047867f05c6077c2fa84c1014615bc077400397d2002c040806101721aec00680c50012008c2fa800300ba028c14f81df04a21ca43a2821b015a)) (q (ReplayFast.packedGroup 2 0x46c8c2806d010a0024015863d0026037c0488439026201cc87986090106000418b80970b7209fa002c005000601b40428022800b0014001811b001601b427a8539010a002433f8be9010220d406980bf00a2001c3f987170126069c03280c1140d001e006800300da20d42d9858b055e001408d80850012) (ReplayFast.packedGroup 1 0xe3000601b40428009000a000404e80730ae2046c12a80bf17d202cc00590af03ba099a000c003000a045c85781dd05d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26906 : (runProg 6 (evenMask 217) (s26906,get4 s26906 0) p26906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h56 h63 h64 h74 h76 h84 h90 h94 h96 h107 h112 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u112 (R u96 Z3306 96) 112) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26906 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z966 u84 84),Z5248,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1866,(R Z6999 u28 28),Z1866,Z1866⟩,Z2695⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4338,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z5540,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2052 u48 48),(R Z7333 u28 28),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u1 Z402 1),(R Z4734 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1484,Z5823,Z1484,Z1484⟩,⟨Z2299,(R Z7592 u28 28),Z2299,Z2299⟩,Z3422⟩,⟨⟨(R u7 Z710 7),Z4929,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1757,Z6822,Z1757,Z1757⟩,⟨(R u121 Z2542 121),Z7809,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4018 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5275,Z1023,Z1023⟩,⟨Z1928,Z7202,Z1928,Z1928⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨Z290,Z4398,Z290,Z290⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5654 u107 107),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u121 Z2117 121),(R Z7446 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3071⟩,⟨⟨Z493,(R Z4776 u76 76),Z493,Z493⟩,⟨(R u96 Z1580 96),Z6726,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2347 u125 125),Z7625,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3472⟩,⟨⟨(R u71 Z748 71),Z4971,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1794,Z6854,Z1794,Z1794⟩,Z2602,Z3735⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4084,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,Z5443,Z1082,Z1082⟩,⟨Z1962,Z7244,Z1962,Z1962⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z327 71),Z4514,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5693,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u74 Z2180 74),Z7500,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z555,(R Z4820 u76 76),Z555,Z555⟩,⟨Z1659,Z6770,Z1659,Z1659⟩,⟨(R u126 Z2394 126),Z7716,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3534⟩,⟨⟨(R u1 Z817 1),Z5010,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1828,Z6876,Z1828,Z1828⟩,Z2642,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4224,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,Z5482,Z1118,Z1118⟩,⟨(R u7 Z1995 7),Z7270,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u7 Z343 7),(R Z4603 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1390,Z5745,Z1390,Z1390⟩,⟨Z2250,Z7550,Z2250,Z2250⟩,Z3352⟩,⟨⟨Z647,(R Z4863 u76 76),Z647,Z647⟩,⟨Z1724,Z6801,Z1724,Z1724⟩,⟨(R u112 Z2495 112),(R Z7753 u28 28),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3641⟩,⟨⟨(R u90 Z895 90),Z5208,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1849,Z6918,Z1849,Z1849⟩,Z2664,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3895 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z973 20),Z5253,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1870,Z7023,Z1870,Z1870⟩,(R (R Z2714 u84 84) u120 120)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4350,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),Z5546,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u112 Z2067 112),(R Z7360 u28 28),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4740 u76 76),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6001,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2318 u61 61),(R Z7596 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3437⟩,⟨⟨(R u7 Z719 7),Z4952,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1761,Z6830,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7815,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4032 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1053 117),(R Z5283 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1937,Z7207,Z1937,Z1937⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨Z296,Z4404,Z296,Z296⟩,⟨(R u57 Z1248 57),Z5661,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2131 u107 107),Z7459,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z500,(R Z4799 u76 76),Z500,Z500⟩,⟨(R u96 Z1585 96),Z6751,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 Z2358 62),(R Z7650 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3509⟩,⟨⟨(R Z779 u32 32),Z4991,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1816 u107 107),Z6859,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R Z2610 u122 122),Z3753⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4115,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1098,Z5448,Z1098,Z1098⟩,⟨Z1971,(R Z7250 u28 28),Z1971,Z1971⟩,(R u63 (R u56 Z2833 56) 63)⟩,⟨⟨(R u71 Z331 71),Z4524,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1362 u28 28),Z5709,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2198,(R Z7512 u28 28),Z2198,Z2198⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z4839 u76 76),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R u65 Z1689 65),Z6780,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2423 u48 48),Z7730,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3579⟩,⟨⟨(R u65 Z840 65),Z5016,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,Z6881,Z1832,Z1832⟩,Z2647,Z3826⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4246,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R Z1126 u94 94),Z5501,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2010 71),Z7279,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z363 71),Z4627,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5762,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2257,Z7566,Z2257,Z2257⟩,Z3372⟩,⟨⟨Z652,(R (R Z4874 u76 76) u107 107),Z652,Z652⟩,⟨Z1732,Z6806,Z1732,Z1732⟩,⟨(R (R u112 Z2504 112) u128 128),(R Z7761 u28 28),(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,Z3647⟩,⟨⟨Z909,Z5214,Z909,Z909⟩,⟨Z1853,Z6947,Z1853,Z1853⟩,Z2668,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3984 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z980 20),Z5260,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u117 Z1900 117),Z7174,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2746 117)⟩,⟨⟨Z247,Z4363,Z247,Z247⟩,⟨(R u71 Z1171 71),(R Z5557 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z7407,Z2083,Z2083⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u65 Z430 65),(R Z4746 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1509 62),(R Z6409 u28 28),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2332,Z7609,Z2332,Z2332⟩,Z3446⟩,⟨⟨(R u7 Z725 7),Z4958,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,Z6837,Z1765,Z1765⟩,⟨Z2570,Z7825,Z2570,Z2570⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4062,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1060,Z5298,Z1060,Z1060⟩,⟨Z1945,Z7216,Z1945,Z1945⟩,(R u62 (R u56 Z2787 56) 62)⟩,⟨⟨(R u71 Z318 71),Z4474,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5667,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2159 u10 10),Z7471,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R (R Z3119 u122 122) u128 128)⟩,⟨⟨Z519,(R (R Z4804 u76 76) u107 107),Z519,Z519⟩,⟨(R u96 Z1638 96),Z6756,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z7695 u28 28),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3519⟩,⟨⟨(R u112 Z788 112),Z4996,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1820,Z6864,Z1820,Z1820⟩,Z2619,Z3775⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4200,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1102,Z5458,Z1102,Z1102⟩,⟨Z1976,(R Z7255 u28 28),Z1976,Z1976⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u7 Z335 7),Z4548,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1366 u28 28),(R Z5719 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2207,Z7520,Z2207,Z2207⟩,Z3327⟩,⟨⟨Z628,(R Z4847 u76 76),Z628,Z628⟩,⟨(R u65 Z1698 65),Z6785,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2481 112),(R Z7742 u28 28),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3595⟩,⟨⟨(R u65 Z849 65),(R Z5024 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,Z6904,Z1836,Z1836⟩,Z2656,Z3830⟩⟩,⟨⟨⟨Z180,Z4316,Z180,Z180⟩,⟨(R u7 Z1132 7),Z5524,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z7294,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z367 71),Z4675,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1447,Z5777,Z1447,Z1447⟩,⟨(R Z2267 u48 48),Z7579,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3378⟩,⟨⟨(R Z675 u10 10),(R Z4892 u76 76),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1740,Z6810,Z1740,Z1740⟩,⟨(R u57 Z2509 57),Z7774,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩,⟨⟨(R u20 Z919 20),Z5224,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1857,(R Z6972 u28 28),Z1857,Z1857⟩,(R u20 Z2675 20),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4002 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z989 20),(R Z5268 u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u117 Z1914 117),Z7186,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2752 117)⟩,⟨⟨Z270,Z4382,Z270,Z270⟩,⟨Z1182,Z5572,Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z7418,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4772 u76 76),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u63 Z1566 63),Z6719,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2342 u125 125),Z7616,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3458⟩,⟨⟨(R u71 Z740 71),Z4967,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1788,(R Z6844 u28 28),Z1788,Z1788⟩,⟨Z2586,Z7844,Z2586,Z2586⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4078,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1070,Z5421,Z1070,Z1070⟩,⟨Z1955,Z7224,Z1955,Z1955⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u71 Z322 71),Z4492,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),(R Z5678 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u74 Z2166 74),(R Z7491 u28 28),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u62 Z3192 62)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4815 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6761,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7709,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3528⟩,⟨⟨(R u112 (R u96 Z800 96) 112),(R Z5003 u107 107),(R u112 (R u96 Z800 96) 112),(R u112 (R u96 Z800 96) 112)⟩,⟨Z1824,Z6868,Z1824,Z1824⟩,Z2632,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4218 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,Z5467,Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z7266,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u56 Z2899 56) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4583,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1379,Z5727,Z1379,Z1379⟩,⟨Z2242,Z7541,Z2242,Z2242⟩,Z3337⟩,⟨⟨Z637,(R Z4854 u76 76),Z637,Z637⟩,⟨(R u65 Z1704 65),Z6793,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u112 Z2487 112),(R Z7749 u28 28),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3620⟩,⟨⟨(R u65 Z856 65),Z5034,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1845,Z6912,Z1845,Z1845⟩,Z2660,Z3854⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4328,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R Z5533 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z7309,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z386,Z4688,Z386,Z386⟩,⟨(R Z1470 u61 61),(R Z5794 u107 107),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2282,(R Z7588 u28 28),Z2282,Z2282⟩,Z3385⟩,⟨⟨(R u74 Z683 74),Z4925,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1749,Z6816,Z1749,Z1749⟩,⟨(R u57 Z2522 57),Z7799,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3677⟩,⟨⟨Z956,Z5229,Z956,Z956⟩,⟨Z1861,Z6990,Z1861,Z1861⟩,(R u56 Z2683 56),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),(R Z5249 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1867,Z7011,Z1867,Z1867⟩,Z2700⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4346,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5542 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2057,Z7351,Z2057,Z2057⟩,Z3018⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4736 u76 76),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1485,Z5826,Z1485,Z1485⟩,⟨Z2308,(R Z7593 u28 28),Z2308,Z2308⟩,Z3425⟩,⟨⟨(R u7 Z713 7),Z4931,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1758,Z6824,Z1758,Z1758⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7810,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4026 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,(R Z5277 u107 107),Z1044,Z1044⟩,⟨Z1929,Z7203,Z1929,Z1929⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨Z292,Z4399,Z292,Z292⟩,⟨(R u96 Z1210 96),Z5655,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2119 121),(R Z7449 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3092 u64 64)⟩,⟨⟨Z496,(R Z4778 u76 76),Z496,Z496⟩,⟨(R u96 Z1581 96),Z6727,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2348,Z7628,Z2348,Z2348⟩,Z3475⟩,⟨⟨(R u71 Z749 71),Z4973,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1813 u107 107),Z6856,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2605,Z3737⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4086 u107 107),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1084,Z5444,Z1084,Z1084⟩,⟨Z1963,Z7246,Z1963,Z1963⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z328 71),Z4515,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5696,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2183 u122 122),Z7501,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u63 Z3231 63)⟩,⟨⟨Z564,(R Z4821 u76 76),Z564,Z564⟩,⟨(R u1 Z1663 1),Z6772,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,Z7723,Z2401,Z2401⟩,Z3572⟩,⟨⟨(R u1 Z823 1),(R Z5012 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,Z6877,Z1829,Z1829⟩,Z2644,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4231,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,Z5486,Z1121,Z1121⟩,⟨(R u7 Z1996 7),Z7274,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z344 7),(R Z4604 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1391,(R Z5755 u107 107),Z1391,Z1391⟩,⟨Z2251,Z7558,Z2251,Z2251⟩,Z3353⟩,⟨⟨Z649,(R Z4866 u76 76),Z649,Z649⟩,⟨Z1726,Z6802,Z1726,Z1726⟩,⟨(R u112 Z2498 112),(R Z7754 u28 28),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3642⟩,⟨⟨(R u90 Z899 90),Z5210,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1850,Z6920,Z1850,Z1850⟩,Z2665,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3955,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z974 20),Z5256,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1871,Z7025,Z1871,Z1871⟩,(R (R Z2715 u84 84) u120 120)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4351,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),Z5549,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u112 Z2071 112),Z7398,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z424 65),(R Z4741 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6033,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2320 u61 61),Z7603,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3439⟩,⟨⟨(R u7 Z720 7),Z4954,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1762,Z6832,Z1762,Z1762⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7819,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4042 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1054,Z5286,Z1054,Z1054⟩,⟨Z1939,Z7210,Z1939,Z1939⟩,Z2772⟩,⟨⟨Z297,Z4414,Z297,Z297⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5663 u107 107),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2136,Z7461,Z2136,Z2136⟩,Z3105⟩,⟨⟨Z503,(R Z4801 u76 76),Z503,Z503⟩,⟨Z1590,Z6752,Z1590,Z1590⟩,⟨(R u62 Z2365 62),(R Z7690 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3512⟩,⟨⟨(R Z780 u48 48),Z4992,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1817 u107 107),Z6860,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R Z2611 u122 122),Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1099,Z5452,Z1099,Z1099⟩,⟨Z1972,(R Z7252 u28 28),Z1972,Z1972⟩,(R u63 (R u56 Z2834 56) 63)⟩,⟨⟨(R u71 Z332 71),Z4535,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),Z5711,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2200,Z7513,Z2200,Z2200⟩,Z3319⟩,⟨⟨Z599,(R (R Z4840 u76 76) u107 107),Z599,Z599⟩,⟨(R u65 Z1692 65),Z6781,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2429 112),(R Z7734 u28 28),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3589⟩,⟨⟨(R u65 Z843 65),Z5019,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,Z6883,Z1833,Z1833⟩,Z2651,Z3827⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4247,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1127 u94 94),Z5521,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2012 71),Z7283,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z364 71),Z4631,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1424 90),Z5763,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2258,Z7567,Z2258,Z2258⟩,Z3373⟩,⟨⟨Z654,(R Z4878 u76 76),Z654,Z654⟩,⟨Z1734,Z6807,Z1734,Z1734⟩,⟨(R (R u112 Z2505 112) u128 128),(R Z7764 u28 28),(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,Z3651⟩,⟨⟨(R u90 Z910 90),Z5216,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1854,Z6950,Z1854,Z1854⟩,(R u20 Z2670 20),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3990 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z982 20),Z5262,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u117 Z1903 117),Z7175,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2748 117)⟩,⟨⟨Z267,Z4364,Z267,Z267⟩,⟨(R u71 Z1172 71),Z5560,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z7409,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z431 65),(R Z4749 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1510 62),(R Z6493 u28 28),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2334,Z7613,Z2334,Z2334⟩,Z3451⟩,⟨⟨(R u71 Z733 71),Z4960,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1770,(R Z6840 u28 28),Z1770,Z1770⟩,⟨Z2581,Z7827,Z2581,Z2581⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4064,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),Z5301,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1949,(R Z7217 u28 28),Z1949,Z1949⟩,(R u62 Z2789 62)⟩,⟨⟨(R u71 Z319 71),Z4476,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1274 121),Z5670,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2160 u10 10),Z7484,(R Z2160 u10 10),(R Z2160 u10 10)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R Z540 u76 76),(R Z4807 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 Z1640 96),Z6757,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u126 Z2380 126),Z7703,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3521⟩,⟨⟨(R u112 (R u96 Z794 96) 112),Z4997,(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨Z1821,Z6865,Z1821,Z1821⟩,Z2620,Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4212,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,Z5459,Z1103,Z1103⟩,⟨(R u7 Z1981 7),(R Z7256 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u56 Z2884 56)⟩,⟨⟨(R u7 Z336 7),(R Z4554 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1372,(R Z5720 u107 107),Z1372,Z1372⟩,⟨Z2210,(R Z7529 u28 28),Z2210,Z2210⟩,Z3328⟩,⟨⟨Z631,(R Z4849 u76 76),Z631,Z631⟩,⟨(R u65 Z1700 65),Z6786,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2482 112),(R Z7743 u28 28),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3596⟩,⟨⟨(R u65 Z851 65),(R Z5027 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,(R Z6907 u28 28),Z1837,Z1837⟩,Z2657,Z3833⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4322,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),Z5526,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z7296,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z368 71),Z4676,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1459,Z5781,Z1459,Z1459⟩,⟨(R Z2268 u48 48),Z7581,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3380⟩,⟨⟨(R Z677 u10 10),(R Z4896 u76 76),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1741,Z6811,Z1741,Z1741⟩,⟨(R u57 Z2515 57),Z7780,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3665⟩,⟨⟨(R u20 Z926 20),Z5225,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1858,Z6980,Z1858,Z1858⟩,(R u56 Z2677 56),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4006 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5269,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1919,Z7189,Z1919,Z1919⟩,(R u117 Z2755 117)⟩,⟨⟨Z287,Z4383,Z287,Z287⟩,⟨(R u20 Z1183 20),Z5575,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2097 57),Z7419,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4773 u76 76),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u63 Z1571 63),Z6723,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2344 u125 125),Z7621,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3469⟩,⟨⟨(R u71 Z742 71),Z4968,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1790,(R Z6845 u28 28),Z1790,Z1790⟩,⟨Z2590,Z7846,Z2590,Z2590⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4080,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,Z5423,Z1076,Z1076⟩,⟨Z1956,Z7225,Z1956,Z1956⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u71 Z324 71),Z4495,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),Z5681,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u74 Z2171 74),Z7494,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u62 Z3193 62)⟩,⟨⟨(R Z545 u107 107),(R Z4816 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6762,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7710,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3530⟩,⟨⟨(R u112 (R u96 Z804 96) 112),Z5004,(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1825,Z6869,Z1825,Z1825⟩,Z2634,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4219 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1109,Z5471,Z1109,Z1109⟩,⟨(R u7 Z1990 7),Z7267,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u56 Z2900 56) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4584,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1385,Z5730,Z1385,Z1385⟩,⟨Z2244,Z7547,Z2244,Z2244⟩,Z3339⟩,⟨⟨Z641,(R Z4857 u76 76),Z641,Z641⟩,⟨Z1706,Z6795,Z1706,Z1706⟩,⟨(R u112 Z2489 112),(R Z7750 u28 28),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3632⟩,⟨⟨Z859,Z5042,Z859,Z859⟩,⟨Z1846,Z6913,Z1846,Z1846⟩,Z2661,Z3858⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4330,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z5534,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z7311,Z2030,Z2030⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z387,Z4702,Z387,Z387⟩,⟨(R Z1471 u61 61),(R Z5802 u107 107),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u112 Z2285 112),(R Z7589 u28 28),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3386⟩,⟨⟨(R u74 Z689 74),Z4926,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1750,Z6817,Z1750,Z1750⟩,⟨(R u121 Z2535 121),Z7800,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3679⟩,⟨⟨Z958,Z5230,Z958,Z958⟩,⟨Z1862,(R Z6993 u28 28),Z1862,Z1862⟩,(R u56 (R u20 Z2684 20) 56),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z968 u84 84),Z5250,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1868,Z7014,Z1868,Z1868⟩,Z2706⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4347,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z5543,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u112 Z2058 112),(R Z7356 u28 28),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4737 u76 76),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1487,Z5830,Z1487,Z1487⟩,⟨Z2310,(R Z7594 u28 28),Z2310,Z2310⟩,Z3427⟩,⟨⟨(R u7 Z714 7),Z4932,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1759,Z6827,Z1759,Z1759⟩,⟨(R u121 Z2547 121),Z7812,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4030 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1046 u53 53),(R Z5279 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1931,Z7204,Z1931,Z1931⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨Z294,Z4400,Z294,Z294⟩,⟨(R u96 Z1222 96),Z5657,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2126 121),(R Z7450 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z497,(R Z4779 u76 76),Z497,Z497⟩,⟨(R u96 Z1582 96),Z6729,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u62 Z2354 62),Z7632,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3501⟩,⟨⟨(R u71 Z751 71),Z4974,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1814,Z6857,Z1814,Z1814⟩,(R Z2607 u122 122),Z3738⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4092,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,(R Z5445 u107 107),Z1088,Z1088⟩,⟨Z1966,(R Z7248 u28 28),Z1966,Z1966⟩,Z2825⟩,⟨⟨(R u71 Z329 71),Z4516,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,Z5700,Z1341,Z1341⟩,⟨Z2194,Z7503,Z2194,Z2194⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R Z4824 u76 76),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u1 Z1666 1),Z6774,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2413 63),Z7725,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3574⟩,⟨⟨(R u1 Z825 1),Z5013,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1830,Z6878,Z1830,Z1830⟩,Z2645,Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4232,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1123 u94 94),Z5494,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1997 7),Z7275,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z361 71),(R Z4614 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1392,(R Z5756 u107 107),Z1392,Z1392⟩,⟨Z2252,Z7559,Z2252,Z2252⟩,Z3355⟩,⟨⟨Z650,(R (R Z4870 u76 76) u107 107),Z650,Z650⟩,⟨Z1729,Z6804,Z1729,Z1729⟩,⟨(R (R u112 Z2501 112) u128 128),(R Z7757 u28 28),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3644⟩,⟨⟨(R u90 Z907 90),Z5211,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1851,Z6921,Z1851,Z1851⟩,Z2666,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3974 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z976 20),Z5258,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1893,Z7029,Z1893,Z1893⟩,(R (R Z2717 u84 84) u120 120)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4352,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5551 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u112 Z2074 112),Z7399,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z427 65),(R Z4743 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6057,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2321 u61 61),Z7605,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3441⟩,⟨⟨(R u7 Z722 7),Z4955,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,Z6834,Z1763,Z1763⟩,⟨Z2560,Z7823,Z2560,Z2560⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4044 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),Z5287,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1940,Z7211,Z1940,Z1940⟩,(R u62 (R u56 Z2783 56) 62)⟩,⟨⟨Z298,Z4415,Z298,Z298⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5664,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2147,Z7463,Z2147,Z2147⟩,Z3117⟩,⟨⟨Z514,(R Z4802 u76 76),Z514,Z514⟩,⟨(R Z1605 u127 127),Z6753,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2367 62),(R Z7692 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3515⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R Z4993 u107 107),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1818,Z6861,Z1818,Z1818⟩,(R Z2612 u122 122),Z3757⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4194,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1100,Z5454,Z1100,Z1100⟩,⟨Z1973,(R Z7253 u28 28),Z1973,Z1973⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z333 71),Z4546,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),Z5712,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2204,Z7515,Z2204,Z2204⟩,Z3321⟩,⟨⟨Z609,(R Z4841 u76 76),Z609,Z609⟩,⟨(R u65 Z1694 65),Z6782,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2431 112),(R Z7737 u28 28),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3591⟩,⟨⟨(R u65 Z845 65),(R Z5021 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,Z6901,Z1834,Z1834⟩,Z2652,Z3828⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4248,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1128 u94 94),Z5522,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2013 71),Z7285,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z365 71),Z4643,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1427 96),Z5766,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2262,(R Z7568 u28 28),Z2262,Z2262⟩,Z3375⟩,⟨⟨Z666,(R Z4881 u76 76),Z666,Z666⟩,⟨Z1735,(R Z6808 u28 28),Z1735,Z1735⟩,⟨(R (R u112 Z2506 112) u128 128),(R Z7768 u28 28),(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3656⟩,⟨⟨(R Z913 u84 84),Z5220,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1855,Z6957,Z1855,Z1855⟩,(R u56 Z2671 56),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3994 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z983 20),Z5263,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u117 Z1905 117),(R Z7178 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2749 117)⟩,⟨⟨Z268,Z4378,Z268,Z268⟩,⟨(R u71 Z1174 71),Z5561,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z7412,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4769 u76 76),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u62 Z1520 62),(R Z6565 u28 28),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2336,Z7614,Z2336,Z2336⟩,Z3454⟩,⟨⟨(R u71 Z736 71),Z4961,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,(R Z6841 u28 28),Z1773,Z1773⟩,⟨Z2582,Z7828,Z2582,Z2582⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4068,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1064 117),Z5305,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1951,Z7219,Z1951,Z1951⟩,(R u62 Z2790 62)⟩,⟨⟨(R u71 Z320 71),(R Z4478 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),(R Z5672 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2161 u10 10),Z7489,(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R (R Z3123 u122 122) u128 128)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4811 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u96 Z1649 96),Z6759,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u126 Z2382 126),Z7705,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3524⟩,⟨⟨(R u96 Z798 96),Z5000,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1822,Z6866,Z1822,Z1822⟩,Z2623,Z3778⟩⟩,⟨⟨⟨Z88,Z4215,Z88,Z88⟩,⟨Z1105,Z5462,Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z7258,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u56 Z2888 56)⟩,⟨⟨(R u7 Z337 7),Z4571,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1373,(R Z5723 u107 107),Z1373,Z1373⟩,⟨Z2212,Z7537,Z2212,Z2212⟩,Z3333⟩,⟨⟨Z632,(R (R Z4850 u76 76) u107 107),Z632,Z632⟩,⟨(R u65 Z1701 65),Z6788,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u112 Z2484 112),(R Z7745 u28 28),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3611⟩,⟨⟨(R u65 Z853 65),Z5030,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,Z6909,Z1838,Z1838⟩,Z2658,Z3835⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4324,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1137 7),Z5530,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z7298,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z369 71),Z4686,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1461,(R Z5790 u107 107),Z1461,Z1461⟩,⟨(R u112 Z2279 112),Z7584,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3382⟩,⟨⟨(R Z678 u10 10),Z4922,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1743,Z6813,Z1743,Z1743⟩,⟨(R u57 Z2516 57),Z7792,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3670⟩,⟨⟨Z943,(R Z5226 u107 107),Z943,Z943⟩,⟨Z1859,(R Z6982 u28 28),Z1859,Z1859⟩,(R u56 (R u20 Z2679 20) 56),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4010 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u20 Z994 20) u28 28),Z5271,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1924,(R Z7192 u28 28),Z1924,Z1924⟩,(R u117 Z2758 117)⟩,⟨⟨Z288,(R Z4386 u107 107),Z288,Z288⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5579,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u57 Z2099 57),Z7421,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4774 u76 76),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R u63 Z1572 63),Z6724,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2345 u125 125),Z7623,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3470⟩,⟨⟨(R u71 Z745 71),Z4969,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1791,(R Z6846 u28 28),Z1791,Z1791⟩,Z2598,Z3729⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4081,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,Z5425,Z1077,Z1077⟩,⟨Z1957,(R Z7228 u28 28),Z1957,Z1957⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u71 Z325 71),Z4496,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5682,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u74 Z2175 74),Z7497,(R u74 Z2175 74),(R u74 Z2175 74)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z551,(R (R Z4817 u76 76) u107 107),Z551,Z551⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6765,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7713,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3531⟩,⟨⟨Z811,Z5006,Z811,Z811⟩,⟨Z1826,Z6874,Z1826,Z1826⟩,Z2635,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4220 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R Z5475 u107 107),Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z7268,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u56 Z2901 56)⟩,⟨⟨(R u7 Z341 7),(R Z4598 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1388,Z5738,Z1388,Z1388⟩,⟨Z2245,Z7548,Z2245,Z2245⟩,Z3341⟩,⟨⟨Z644,(R (R Z4859 u76 76) u107 107),Z644,Z644⟩,⟨Z1712,(R Z6796 u28 28),Z1712,Z1712⟩,⟨(R u112 Z2491 112),(R Z7751 u28 28),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3633⟩,⟨⟨Z864,Z5045,Z864,Z864⟩,⟨Z1847,Z6914,Z1847,Z1847⟩,Z2662,Z3859⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4332,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),Z5536,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2042 56),(R Z7322 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u1 Z398 1),Z4703,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1472 u61 61),(R Z5805 u107 107),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7590 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3388⟩,⟨⟨(R Z702 u94 94),Z4927,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1752,Z6818,Z1752,Z1752⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7801,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3689⟩,⟨⟨Z961,Z5233,Z961,Z961⟩,⟨Z1863,(R Z6995 u28 28),Z1863,Z1863⟩,(R u56 (R u20 Z2685 20) 56),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z971 20),Z5252,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1869,Z7018,Z1869,Z1869⟩,(R Z2713 u120 120)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4348,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z5545,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u112 Z2061 112),(R Z7359 u28 28),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4739 u76 76),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1490,Z5855,Z1490,Z1490⟩,⟨(R Z2316 u61 61),(R Z7595 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3430⟩,⟨⟨(R u7 Z716 7),Z4935,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1760,(R Z6829 u28 28),Z1760,Z1760⟩,⟨(R u121 Z2548 121),Z7813,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4031 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1049 u53 53),(R Z5280 u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1935,(R Z7205 u28 28),Z1935,Z1935⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨Z295,Z4403,Z295,Z295⟩,⟨(R (R Z1231 u84 84) u120 120),Z5658,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),(R Z7451 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z499,(R Z4782 u76 76),Z499,Z499⟩,⟨(R u96 Z1584 96),Z6750,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u62 Z2356 62),Z7641,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3505⟩,⟨⟨Z758,Z4977,Z758,Z758⟩,⟨(R Z1815 u107 107),Z6858,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R Z2608 u122 122),Z3739⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4103,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1093,Z5446,Z1093,Z1093⟩,⟨Z1969,(R Z7249 u28 28),Z1969,Z1969⟩,(R u63 (R u56 Z2830 56) 63)⟩,⟨⟨(R u71 Z330 71),(R Z4518 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R Z5708 u107 107),Z1358,Z1358⟩,⟨Z2196,Z7510,Z2196,Z2196⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R Z4838 u76 76),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨(R u1 Z1672 1),Z6779,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2418 63),Z7728,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3575⟩,⟨⟨(R u1 Z827 1),Z5015,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1831,Z6879,Z1831,Z1831⟩,Z2646,Z3823⟩⟩,⟨⟨⟨Z141,Z4235,Z141,Z141⟩,⟨(R Z1124 u94 94),Z5497,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2007 71),Z7278,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z362 71),(R Z4616 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1393,(R Z5759 u107 107),Z1393,Z1393⟩,⟨Z2256,Z7562,Z2256,Z2256⟩,Z3359⟩,⟨⟨Z651,(R (R Z4871 u76 76) u107 107),Z651,Z651⟩,⟨Z1731,Z6805,Z1731,Z1731⟩,⟨(R (R u112 Z2503 112) u128 128),(R Z7759 u28 28),(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3645⟩,⟨⟨(R u90 Z908 90),Z5212,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1852,Z6942,Z1852,Z1852⟩,(R u56 Z2667 56),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3982 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z977 20),(R Z5259 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1894 u53 53),Z7032,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R Z2718 u84 84) u120 120)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4362,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5553 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2079 u120 120),Z7400,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u65 Z428 65),(R Z4745 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6061 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2323,Z7607,Z2323,Z2323⟩,Z3443⟩,⟨⟨(R u7 Z723 7),Z4956,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1764,Z6835,Z1764,Z1764⟩,⟨Z2566,Z7824,Z2566,Z2566⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),Z5290,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1942,Z7213,Z1942,Z1942⟩,(R u62 (R u56 Z2786 56) 62)⟩,⟨⟨(R u7 Z317 7),Z4416,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5666,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2157,Z7465,Z2157,Z2157⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨Z515,(R Z4803 u76 76),Z515,Z515⟩,⟨(R u96 Z1637 96),(R Z6754 u28 28),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u62 Z2368 62),(R Z7693 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3517⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z4994,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1819,Z6863,Z1819,Z1819⟩,Z2613,Z3763⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4196,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1101,Z5456,Z1101,Z1101⟩,⟨Z1974,(R Z7254 u28 28),Z1974,Z1974⟩,(R u117 Z2864 117)⟩,⟨⟨Z334,Z4547,Z334,Z334⟩,⟨(R Z1365 u28 28),Z5715,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2206,Z7518,Z2206,Z2206⟩,Z3326⟩,⟨⟨Z621,(R Z4843 u76 76),Z621,Z621⟩,⟨(R u65 Z1695 65),(R Z6783 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7741 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3593⟩,⟨⟨(R u65 Z847 65),(R Z5023 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1835,Z6903,Z1835,Z1835⟩,Z2655,Z3829⟩⟩,⟨⟨⟨Z163,Z4314,Z163,Z163⟩,⟨Z1129,(R Z5523 u107 107),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z7288,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z366 71),Z4644,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5774,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R Z2264 u48 48),(R Z7578 u28 28),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3376⟩,⟨⟨Z667,(R Z4889 u76 76),Z667,Z667⟩,⟨Z1736,Z6809,Z1736,Z1736⟩,⟨Z2507,Z7773,Z2507,Z2507⟩,Z3661⟩,⟨⟨Z917,Z5223,Z917,Z917⟩,⟨Z1856,(R Z6961 u28 28),Z1856,Z1856⟩,(R u56 (R u20 Z2673 20) 56),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3996 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z986 20),Z5266,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u117 Z1911 117),Z7179,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2751 117)⟩,⟨⟨Z269,Z4380,Z269,Z269⟩,⟨(R u71 Z1175 71),Z5564,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2091 57),(R Z7413 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4770 u76 76),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1553,Z6617,Z1553,Z1553⟩,⟨Z2339,Z7615,Z2339,Z2339⟩,Z3456⟩,⟨⟨(R u71 Z739 71),Z4964,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1787,(R Z6843 u28 28),Z1787,Z1787⟩,⟨Z2585,Z7830,Z2585,Z2585⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4074,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1067 117),Z5419,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1953,Z7223,Z1953,Z1953⟩,(R u62 Z2792 62)⟩,⟨⟨(R u71 Z321 71),Z4482,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R Z5674 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2162 u10 10),Z7490,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u62 Z3191 62)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4814 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6760,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u126 Z2384 126),Z7708,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3525⟩,⟨⟨(R u112 Z799 112),Z5002,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1823,Z6867,Z1823,Z1823⟩,Z2626,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4216,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1106,(R Z5464 u107 107),Z1106,Z1106⟩,⟨(R u7 Z1986 7),Z7265,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u56 Z2897 56)⟩,⟨⟨(R u7 Z338 7),Z4582,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1378,Z5726,Z1378,Z1378⟩,⟨Z2215,Z7539,Z2215,Z2215⟩,Z3335⟩,⟨⟨Z635,(R Z4853 u76 76),Z635,Z635⟩,⟨(R u65 Z1703 65),Z6791,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 Z2485 112),(R Z7746 u28 28),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3613⟩,⟨⟨(R u65 Z854 65),Z5031,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1839,Z6911,Z1839,Z1839⟩,Z2659,Z3840⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4326,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),Z5532,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z7308,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z370 71),Z4687,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1469 u61 61),(R Z5791 u107 107),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u112 Z2280 112),Z7586,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3384⟩,⟨⟨(R u74 Z679 74),Z4923,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1746,Z6814,Z1746,Z1746⟩,⟨(R u57 Z2521 57),Z7798,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3674⟩,⟨⟨Z954,Z5227,Z954,Z954⟩,⟨Z1860,Z6983,Z1860,Z1860⟩,(R u20 Z2681 20),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4014 u76 76) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z5272,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1925,Z7200,Z1925,Z1925⟩,(R u117 Z2761 117)⟩,⟨⟨Z289,Z4392,Z289,Z289⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5653,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u121 Z2115 121),Z7442,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z4775 u76 76) u107 107),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R Z1574 u32 32),Z6725,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2346 u125 125),Z7624,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3471⟩,⟨⟨(R u71 Z746 71),(R Z4970 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1792,Z6852,Z1792,Z1792⟩,Z2599,Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4083,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,Z5429,Z1079,Z1079⟩,⟨Z1961,(R Z7238 u28 28),Z1961,Z1961⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z326 71),Z4506,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5685,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u74 Z2177 74),Z7499,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u126 Z3207 126)⟩,⟨⟨Z553,(R Z4818 u76 76),Z553,Z553⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z6769 u28 28),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u126 Z2391 126),Z7714,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3533⟩,⟨⟨(R u1 Z814 1),Z5007,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,Z6875,Z1827,Z1827⟩,Z2640,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4223,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1115,(R Z5479 u107 107),Z1115,Z1115⟩,⟨(R u7 Z1993 7),Z7269,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u56 Z2904 56) u64 64)⟩,⟨⟨(R u7 Z342 7),(R Z4599 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1389,Z5741,Z1389,Z1389⟩,⟨Z2246,Z7549,Z2246,Z2246⟩,Z3351⟩,⟨⟨Z646,(R Z4862 u76 76),Z646,Z646⟩,⟨Z1723,Z6799,Z1723,Z1723⟩,⟨(R u112 Z2493 112),(R Z7752 u28 28),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3635⟩,⟨⟨(R u20 Z877 20),Z5049,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1848,Z6915,Z1848,Z1848⟩,Z2663,Z3860⟩⟩,⟨⟨⟨Z194,(R Z4334 u107 107),Z194,Z194⟩,⟨(R u7 Z1146 7),Z5537,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2046 56),Z7332,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u1 Z401 1),Z4704,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1473 u61 61),(R Z5809 u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2295,(R Z7591 u28 28),Z2295,Z2295⟩,Z3390⟩,⟨⟨(R u7 Z707 7),(R Z4928 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1754,Z6820,Z1754,Z1754⟩,⟨(R u121 Z2541 121),Z7808,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3690⟩,⟨⟨(R Z964 u84 84),Z5247,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1865,(R Z6996 u28 28),Z1865,Z1865⟩,Z2694,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26906 ok26906)
