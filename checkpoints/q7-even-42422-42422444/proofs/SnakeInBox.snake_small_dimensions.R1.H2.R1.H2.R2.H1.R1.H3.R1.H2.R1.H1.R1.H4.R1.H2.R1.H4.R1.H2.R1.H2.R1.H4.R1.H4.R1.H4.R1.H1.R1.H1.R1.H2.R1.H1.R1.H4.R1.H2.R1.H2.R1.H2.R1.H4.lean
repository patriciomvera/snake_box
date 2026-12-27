import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s33557 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 954863182198259752) (lf 1368227) (lf 1368227)) (node (lf 925769) (lf 101165808132128) (lf 925769) (lf 925769)) (node (lf 16175177901) (lf 127555698294832) (lf 16175177901) (lf 16175177901))) (node (node (lf 1400971) (lf 123154362794024) (lf 1400971) (lf 1400971)) (node (lf 15906218125) (lf 1080958476085690412) (lf 15906218125) (lf 15906218125)) (node (lf 9076798002144061472918) (lf 7969885227341442498568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974935) (lf 8191327255104513048646) (lf 974935) (lf 974935))) (node (node (lf 1243008891726479364) (lf 1117009264881107028) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 855785096552431766) (lf 8855419040162426601526) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6510338139) (lf 891813891221798932) (lf 6510338139) (lf 6510338139)) (lf 3244303)) (node (node (lf 1286173) (lf 8264916049926136627228) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 8634085149367948017748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 8781442900588476366880) (lf 61029808136231) (lf 61029808136231)) (lf 3162439))) (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 963886874261880872) (lf 56628003282983) (lf 56628003282983)) (node (lf 14430134419) (lf 7453115184498247565320) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058063) (lf 8781560002974881234992) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187979) (lf 1035922479140667403) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 9150548925446248644652) (lf 16040468655) (lf 16040468655)) (node (lf 14564384981) (lf 7305604284502109274124) (lf 14564384981) (lf 14564384981)) (lf 136905775456473)) (node (node (lf 117108525670533) (lf 1117012562409111563) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094009373) (lf 1026937269984591944) (lf 4094009373) (lf 4094009373)) (node (lf 1008928926708908190) (lf 7010555464011580047382) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244315)) (node (node (lf 121506840682651) (lf 963856087936204828) (lf 121506840682651) (lf 121506840682651)) (node (lf 48933166964745) (lf 9150566962934502342742) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266394278) (lf 1044942876427452448) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375445))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 162730942472200) (lf 1080983764853276712) (lf 162730942472200) (lf 162730942472200)) (node (lf 990910679573217476) (lf 828750301493461000) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 141303419363505) (lf 127556503666756) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1140957193) (lf 1116992771199516683) (lf 1140957193) (lf 1140957193)) (node (lf 3288670225) (lf 8634112148975479734316) (lf 3288670225) (lf 3288670225)) (node (lf 12765570287405265141786) (lf 828759097855049740) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 17181802716)) (node (node (lf 14563860629) (lf 1053967666459263076) (lf 14563860629) (lf 14563860629)) (node (lf 4765294659) (lf 1080983764853276744) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564942040) (lf 7453367393773962166294) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309863)) (node (node (lf 6375612447) (lf 8412679153700431380508) (lf 6375612447) (lf 6375612447)) (node (lf 981897982089117834) (lf 8634085152666482901082) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13355938164705535475786) (lf 882806693175001126) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3539291))) (node (node (node (lf 1368199) (lf 1008892087498440732) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 7822239236948668891180) (lf 26941055131661) (lf 26941055131661)) (node (lf 122610110881991) (lf 891813890416492552) (lf 122610110881991) (lf 122610110881991)) (node (lf 811059) (lf 1044946176975650878) (lf 811059) (lf 811059))) (node (node (lf 792721505079361672) (lf 131948912115719) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1499191) (lf 8043735279319965663286) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 8781541968785162420236) (lf 6241869853) (lf 6241869853)) (lf 3350935)) (node (node (lf 972878685320429716) (lf 774704900767809564) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 6778593349) (lf 1117024657037197384) (lf 6778593349) (lf 6778593349)) (node (lf 15504007363) (lf 999900282681540634) (lf 15504007363) (lf 15504007363)) (lf 3244337)) (node (node (lf 14966841503) (lf 9150611967044938924060) (lf 14966841503) (lf 14966841503)) (node (lf 778319) (lf 9150666047623862812768) (lf 778319) (lf 778319)) (node (lf 1071985919098699946) (lf 828759099868315690) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3539301)))) (node (node (node (node (lf 155659) (lf 3539313) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 1026920777309929512) (lf 15235080355) (lf 15235080355)) (node (lf 12396716473472877395984) (lf 891809491094913072) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 7584211051) (lf 1044939578966261808) (lf 7584211051) (lf 7584211051))) (node (node (lf 80999653353768227677749252) (lf 128649974317067) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 8265096202707324796972) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603593) (lf 8191327221019652587528) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130775) (lf 8191327257303536304202) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220755) (lf 1008923970718318603) (lf 1220755) (lf 1220755)) (node (lf 1107989974220062870) (lf 8634085132875273601078) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6376087583) (lf 7969885233938512265236) (lf 6376087583) (lf 6376087583)) (lf 3178773)) (node (node (lf 33537051025421) (lf 8855211860285916020764) (lf 33537051025421) (lf 33537051025421)) (node (lf 127008023044291) (lf 8634103163766457532500) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400242012120989734) (lf 972878685319921696) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3342663))) (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1053958868151468072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1744981) (lf 828743704423596040) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796782) (lf 1044957171152568368) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1695889) (lf 1116987273641295883) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 8634058105779951190060) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930389) (lf 828750301761896460) (lf 136904298930389) (lf 136904298930389)) (lf 1153058410315186392)) (node (node (lf 10256777031044682629126) (lf 1026943867054456843) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 516143) (lf 1117009263874179144) (lf 516143) (lf 516143)) (node (lf 53332690051105) (lf 1044931880639922198) (lf 53332690051105) (lf 53332690051105)) (lf 3391773)) (node (node (lf 88521223348365) (lf 1035913683047874588) (lf 88521223348365) (lf 88521223348365)) (node (lf 5973286921) (lf 9150593984532266614870) (lf 5973286921) (lf 5973286921)) (node (lf 9076870067985174806694) (lf 1044943975939096608) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490133))) (node (node (node (lf 1155205) (lf 123154362793995) (lf 1155205) (lf 1155205)) (node (lf 10994736874783114616842) (lf 1053965465221333032) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 990910679573102740) (lf 7231871349203642138632) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 9445818464107210014896) (lf 1071965575314260038) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2214731785) (lf 117653516124167) (lf 2214731785) (lf 2214731785)) (node (lf 132503030849709) (lf 9150638997438796218412) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245066907) (lf 8781442889593360089100) (lf 122610245066907) (lf 122610245066907)) (lf 210014640521278)) (node (node (lf 14563860617) (lf 1117018061242564708) (lf 14563860617) (lf 14563860617)) (node (lf 13624713411) (lf 1053965465221333064) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564909216) (lf 7969885235038023893014) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3522857)) (node (node (lf 4228112407) (lf 8412697168098940895260) (lf 4228112407) (lf 4228112407)) (node (lf 8634058124478159274122) (lf 8634103167064992415834) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13355938164155175485482) (lf 999900283486847014) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3318163))) (node (node (node (lf 9740205138888510980100) (lf 1053928081825431563) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11068316686594672508940) (lf 8412535047308448284716) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 119311441649815) (lf 1071957875511640072) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023635) (lf 1071984267414585406) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 136348502523976) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 8634031089679745056822) (lf 34638307581975) (lf 34638307581975)) (node (lf 761941) (lf 8781623033578455236620) (lf 761941) (lf 761941)) (lf 3383707)) (node (node (lf 1269787) (lf 981870486713860124) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 8486466160781729382484) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 1044943975536443418) (lf 1876069) (lf 1876069)) (lf 3522871)) (node (node (lf 6509830173) (lf 9150666010240467468316) (lf 6509830173) (lf 6509830173)) (node (lf 6375989319) (lf 8855491123045232099428) (lf 6375989319) (lf 6375989319)) (node (lf 893035) (lf 7969786166841337839658) (lf 893035) (lf 893035)) (lf 3457383)))) (node (node (node (node (lf 548883) (lf 3473779) (lf 548883) (lf 548883)) (node (lf 1876131) (lf 117653516124200) (lf 1876131) (lf 1876131)) (node (lf 6107619411) (lf 130854232694894) (lf 6107619411) (lf 6107619411)) (node (lf 7449960551) (lf 8781532981377116962864) (lf 7449960551) (lf 7449960551))) (node (node (lf 702640716170477700) (lf 819749693805658123) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4228243499) (lf 8855392013067104190508) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882121) (lf 7305577262904345001996) (lf 66526426882121) (lf 66526426882121)) (lf 16577650871)) (node (node (lf 14295408787) (lf 1117010363385823243) (lf 14295408787) (lf 14295408787)) (node (lf 2039993) (lf 8855464076158700388406) (lf 2039993) (lf 2039993)) (node (lf 123710025195679) (lf 828747003898052630) (lf 123710025195679) (lf 123710025195679)) (lf 3162391)) (node (node (lf 85835946946058649289785356) (lf 7896026204447548293148) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1035945575395639430) (lf 9150621005030519259220) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805726957799) (lf 7231979448788838760480) (lf 135805726957799) (lf 135805726957799)) (lf 3391821))) (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 819750800901554310) (lf 1008923970718318632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102762974708232082422267924) (lf 1044916486537379848) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1076488969238724782) (lf 972881985465417790) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302663) (lf 981884780365135883) (lf 1302663) (lf 1302663)) (node (lf 3288719405) (lf 8486511174787770613804) (lf 3288719405) (lf 3288719405)) (node (lf 1117015867454570708) (lf 8781370831999322030092) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 1153058409375531192)) (node (node (lf 14429708439) (lf 1053965465221333003) (lf 14429708439) (lf 14429708439)) (node (lf 4228358193) (lf 1035945568885194824) (lf 4228358193) (lf 4228358193)) (node (lf 6510288929) (lf 972878684648833046) (lf 6510288929) (lf 6510288929)) (lf 3522845)) (node (node (lf 990879889489084564) (lf 7896161312436369653788) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6107521091) (lf 8634112172065223917654) (lf 6107521091) (lf 6107521091)) (node (lf 136905372803301) (lf 1044953871543894048) (lf 136905372803301) (lf 136905372803301)) (lf 3178841))) (node (node (node (lf 1613957) (lf 819740897712504843) (lf 1613957) (lf 1613957)) (node (lf 129204227498147) (lf 1053967664244621352) (lf 129204227498147) (lf 129204227498147)) (node (lf 48934106488855) (lf 7305676339897124077576) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153054011597586608) (lf 1071975470918910040) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 270353) (lf 123151745351687) (lf 270353) (lf 270353)) (node (lf 1080961229026328720) (lf 981884780365283382) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 999920078253867162) (lf 972878683977744396) (lf 999920078253867162) (lf 999920078253867162)) (lf 17248952545)) (node (node (lf 14563942549) (lf 1117019159478976523) (lf 14563942549) (lf 14563942549)) (node (lf 14161600707) (lf 1053967664244621384) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 1044953870872805398) (lf 7181475939) (lf 7181475939)) (lf 3309867)) (node (node (lf 10805829783) (lf 9150566931048665137180) (lf 10805829783) (lf 10805829783)) (node (lf 761869) (lf 8855491117547673960538) (lf 761869) (lf 761869)) (node (lf 131407411962059) (lf 1044939578295173158) (lf 131407411962059) (lf 131407411962059)) (lf 3440993))) (node (node (node (lf 79174032212100) (lf 94560953106443) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068532865974057410572) (lf 9150404810258172526636) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 135804653068487) (lf 1044939576281907208) (lf 135804653068487) (lf 135804653068487)) (node (lf 958565) (lf 1044943978355015748) (lf 958565) (lf 958565))) (node (node (lf 14161191059) (lf 1008922874092453972) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 8265105215404137693238) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853205) (lf 828753600833699860) (lf 14832853205) (lf 14832853205)) (lf 3260681)) (node (node (lf 10671595675) (lf 1053928081825529884) (lf 10671595675) (lf 10671595675)) (node (lf 125357547602052) (lf 8265123246295321624660) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638241507) (lf 7305676353091263610912) (lf 15638241507) (lf 15638241507)) (lf 3440961)) (node (node (lf 15100813471) (lf 963864884028997672) (lf 15100813471) (lf 15100813471)) (node (lf 14966972619) (lf 9150639029324633423974) (lf 14966972619) (lf 14966972619)) (node (lf 7584194605) (lf 8781559999676346351658) (lf 7584194605) (lf 7584194605)) (lf 3457387)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 1876101) (lf 126450682888232) (lf 1876101) (lf 1876101)) (node (lf 14295916739) (lf 5903588682303826657288) (lf 14295916739) (lf 14295916739)) (node (lf 110620845065368920025317422) (lf 1044943977012838448) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 253969) (lf 981879282806915079) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 8412679162496524402732) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769417) (lf 7305586270103599759372) (lf 66526963769417) (lf 66526963769417)) (lf 206716307161204)) (node (node (lf 1220741) (lf 1035947767908483083) (lf 1220741) (lf 1220741)) (node (lf 12752076954) (lf 9150666024534118629430) (lf 12752076954) (lf 12752076954)) (node (lf 122610245099679) (lf 828753600967917590) (lf 122610245099679) (lf 122610245099679)) (lf 3293463)) (node (node (lf 85837127663780156267462668) (lf 8486322014807327686684) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933166964805) (lf 8265123247394833252438) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805324288167) (lf 1044939577892519968) (lf 135805324288167) (lf 135805324288167)) (lf 3539277))) (node (node (node (lf 1409392645) (lf 3408255) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 1117010363385823272) (lf 26940786663433) (lf 26940786663433)) (node (lf 117112149942421) (lf 5903651732698609958920) (lf 117112149942421) (lf 117112149942421)) (node (lf 1657386792662171696) (lf 891820490707484740) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1695903) (lf 1035927976698888203) (lf 1695903) (lf 1695903)) (node (lf 3288703017) (lf 8486529189186280128556) (lf 3288703017) (lf 3288703017)) (node (lf 12765570287955625001034) (lf 6494019602851450667020) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 1711431637323710524)) (node (node (lf 7896026205551422750854) (lf 1117015860944044043) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441185969645944864) (lf 1008926169741606984) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 123710025179297) (lf 7305766419586253045782) (lf 123710025179297) (lf 123710025179297)) (lf 3277089)) (node (node (lf 1302559) (lf 8634031075386093895708) (lf 1302559) (lf 1302559)) (node (lf 120410416439491) (lf 9150639020528540401750) (lf 120410416439491) (lf 120410416439491)) (node (lf 136355080093924) (lf 1044928583178731558) (lf 136355080093924) (lf 136355080093924)) (lf 3391835))) (node (node (node (lf 319495) (lf 954848888546885643) (lf 319495) (lf 319495)) (node (lf 15771984035) (lf 1117019159478976552) (lf 15771984035) (lf 15771984035)) (node (lf 103367511432038939215151126) (lf 7969786148149640167432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974947) (lf 7305793463174249873470) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 125353654517832) (lf 11879456909) (lf 11879456909)) (node (lf 3691405347) (lf 1053942375476953142) (lf 3691405347) (lf 3691405347)) (node (lf 1810525) (lf 7453340366678639755276) (lf 1810525) (lf 1810525)) (lf 3227907)) (node (node (lf 14564139169) (lf 1117021358502264843) (lf 14564139169) (lf 14564139169)) (node (lf 8338874188302428700867) (lf 1080990361923141704) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772459235) (lf 828759098794573850) (lf 15772459235) (lf 15772459235)) (lf 3457325)) (node (node (lf 12819095707) (lf 9150593952646429409308) (lf 12819095707) (lf 12819095707)) (node (lf 12249124504285399777292) (lf 8634103170363527299168) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1071986469458690250) (lf 1044946175365038118) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3391845))) (node (node (node (lf 352267) (lf 4832165899) (lf 352267) (lf 352267)) (node (lf 15906218155) (lf 1008900880974020652) (lf 15906218155) (lf 15906218155)) (node (lf 9076798002144061571270) (lf 8191237149027105013768) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 1044957172494745668) (lf 8121147495) (lf 8121147495))) (node (node (lf 945840594210685075) (lf 1053958868151468043) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 135802102669463) (lf 9150548930943806783542) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803997) (lf 7305703368091958116372) (lf 14832803997) (lf 14832803997)) (lf 3195149)) (node (node (lf 10671579283) (lf 774704902646890524) (lf 10671579283) (lf 10671579283)) (node (lf 47834058006599) (lf 8855419056655101018196) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676933) (lf 7231916398394055458848) (lf 15906676933) (lf 15906676933)) (lf 3547567)) (node (node (lf 15100813457) (lf 1035922479140667432) (lf 15100813457) (lf 15100813457)) (node (lf 16040845519) (lf 792710508083281932) (lf 16040845519) (lf 16040845519)) (node (lf 16175177963) (lf 891813893100847152) (lf 16175177963) (lf 16175177963)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 963870381587218472) (lf 1400995) (lf 1400995)) (node (lf 598033) (lf 101166210785318) (lf 598033) (lf 598033)) (node (lf 15906676909) (lf 1071957878195994672) (lf 15906676909) (lf 15906676909))) (node (node (lf 1663115) (lf 123151745089547) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907596) (lf 1116987273641525292) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798001593970114710) (lf 8191246156226359771144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974903) (lf 1044953874094030918) (lf 974903) (lf 974903))) (node (node (lf 10182981046450943836164) (lf 1117009263874179083) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107989974287311014) (lf 9150566945342316298294) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6510338135) (lf 972878684514615316) (lf 6510338135) (lf 6510338135)) (lf 3260687)) (node (node (lf 18143888236565) (lf 8412490002516081475612) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768226848774) (lf 8855446078252865290324) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400242012121219142) (lf 855785095008075808) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3227975))) (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 981901273039798312) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698569923) (lf 7969624018563054534664) (lf 14698569923) (lf 14698569923)) (node (lf 132507192058031) (lf 8191327243009885143088) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187975) (lf 1053936877918584839) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 8265123224305089069100) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930391) (lf 7453178237092054122508) (lf 136904298930391) (lf 136904298930391)) (lf 136905775325369)) (node (node (lf 14295474325) (lf 1117012563684425818) (lf 14295474325) (lf 14295474325)) (node (lf 1564735) (lf 1035944469373550664) (lf 1564735) (lf 1564735)) (node (lf 1008928926440472734) (lf 7231916392896497319958) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277083)) (node (node (lf 86322065875085) (lf 981870486714122268) (lf 86322065875085) (lf 86322065875085)) (node (lf 5973286981) (lf 8412724221582542372950) (lf 5973286981) (lf 5973286981)) (node (lf 8781695141208057757862) (lf 8781532972581023940640) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391829))) (node (node (node (lf 1122437) (lf 85770966892555) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 1117012562409111592) (lf 1400875) (lf 1400875)) (node (lf 990910679573217428) (lf 7231844327605877866504) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507057856689) (lf 972886383511928902) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214731789) (lf 116553870278663) (lf 2214731789) (lf 2214731789)) (node (lf 7583703081) (lf 8855473077860397006892) (lf 7583703081) (lf 7583703081)) (node (lf 122610379350171) (lf 7010555458514021908492) (lf 122610379350171) (lf 122610379350171)) (lf 7449862207)) (node (node (lf 12416458903) (lf 1080989262411497479) (lf 12416458903) (lf 12416458903)) (node (lf 5033746499) (lf 1117012562409111624) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976714764448) (lf 8191237156723686408214) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3408169)) (node (node (lf 2080595991) (lf 8486466129995403804700) (lf 2080595991) (lf 2080595991)) (node (lf 1053955576127045770) (lf 8855446081551400173658) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13355938164705535475754) (lf 891813892429758502) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3162463))) (node (node (node (lf 1630343) (lf 1008892084880637963) (lf 1630343) (lf 1630343)) (node (lf 33538124898317) (lf 7896026213243641315372) (lf 33538124898317) (lf 33538124898317)) (node (lf 135804653084887) (lf 972878683709308936) (lf 135804653084887) (lf 135804653084887)) (node (lf 679987) (lf 8191327250706466537534) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 131950455947336) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680295) (lf 8265096208204882935862) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321749) (lf 8191264172823892541452) (lf 6510321749) (lf 6510321749)) (lf 3449251)) (node (node (lf 972878684649324680) (lf 819740897712603164) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 55531042054213) (lf 8043744303011894837332) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 127555698114586) (lf 15504007331) (lf 15504007331)) (lf 3359031)) (node (node (lf 1318945) (lf 8634112140179386712092) (lf 1318945) (lf 1318945)) (node (lf 909391) (lf 8634112179761805312100) (lf 909391) (lf 909391)) (node (lf 1941613) (lf 7010555475006696325162) (lf 1941613) (lf 1941613)) (lf 3359079)))) (node (node (node (node (lf 286731) (lf 3359091) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 1080963973643681832) (lf 15235113123) (lf 15235113123)) (node (lf 1728595) (lf 972874284387729456) (lf 1728595) (lf 1728595)) (node (lf 7584211047) (lf 7305793455477668479024) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293082253) (lf 131950455947304) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 8412670155297269645356) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882133) (lf 1044953869933281288) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130743) (lf 1044957172897398858) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408787) (lf 1026938369496236043) (lf 14295408787) (lf 14295408787)) (node (lf 1515703) (lf 8855446061760190873654) (lf 1515703) (lf 1515703)) (node (lf 105784551419033653416149022) (lf 1044943975133790228) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195157)) (node (node (lf 18143888187405) (lf 9150359765465805717532) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023109831) (lf 8855464092651374805076) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777123) (lf 999900283084193824) (lf 131407277777123) (lf 131407277777123)) (lf 3490121))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1080980466318344232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933972254741) (lf 7231790284410349322248) (lf 48933972254741) (lf 48933972254741)) (node (lf 8855513644349823500462) (lf 1071984266475061296) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1302667) (lf 1116987274916986924) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 8855419034664868462636) (lf 16040452263) (lf 16040452263)) (node (lf 15101272277) (lf 7010483400919983849484) (lf 15101272277) (lf 15101272277)) (lf 1153058410315186360)) (node (node (lf 10256777044239291965446) (lf 1026943869671735392) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819292335) (lf 981902372551442504) (lf 12819292335) (lf 12819292335)) (node (lf 6510338137) (lf 8781442895090918227990) (lf 6510338137) (lf 6510338137)) (lf 3440925)) (node (node (lf 121506840682637) (lf 1053928081825792028) (lf 121506840682637) (lf 121506840682637)) (node (lf 12101460469257547055112) (lf 8486529212276024311894) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 132506789404901) (lf 8781541979780278698016) (lf 132506789404901) (lf 132506789404901)) (lf 3359063))) (node (node (node (lf 13221601413) (lf 85764591550475) (lf 13221601413) (lf 13221601413)) (node (lf 10994736874783047434250) (lf 1080987063388209192) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1761367) (lf 7305658325498614562824) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587504) (lf 127556906319946) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288473609) (lf 117656804573256) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 9150666019036560490540) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245001371) (lf 882806691430170636) (lf 122610245001371) (lf 122610245001371)) (lf 210014103650366)) (node (node (lf 14564139159) (lf 1053968763756265483) (lf 14564139159) (lf 14564139159)) (node (lf 14161584323) (lf 1080987063388209224) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214430691488) (lf 1044943975268007958) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3162411)) (node (node (lf 6375596055) (lf 8486484144393913319452) (lf 6375596055) (lf 6375596055)) (node (lf 614469) (lf 8855464095949909688410) (lf 614469) (lf 614469)) (node (lf 131407546245347) (lf 127555698212902) (lf 131407546245347) (lf 131407546245347)) (lf 3342687))) (node (node (node (lf 79791760605864921497911300) (lf 1080949679992307723) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532865974057410602) (lf 8486322023603420708908) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 122609976631495) (lf 7231979435594699227144) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859795) (lf 7453376426261984362564) (lf 1859795) (lf 1859795))) (node (node (lf 5570224147) (lf 963886877550231636) (lf 5570224147) (lf 5570224147)) (node (lf 65424633159703) (lf 8855392018564662329398) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820701) (lf 7305604288900155785236) (lf 6241820701) (lf 6241820701)) (lf 3178761)) (node (node (lf 10404098780955983101962) (lf 1008892084880736284) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 125908377182341) (lf 8634040113371674230868) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604257418382426180) (lf 828753601639006240) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3350935)) (node (node (lf 10625756950164884652048) (lf 819749693805658152) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7449731143) (lf 9150639028225121796196) (lf 7449731143) (lf 7449731143)) (node (lf 7315742765) (lf 127555698245674) (lf 7315742765) (lf 7315742765)) (lf 3359083)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 1417349) (lf 119852807815208) (lf 1417349) (lf 1417349)) (node (lf 5839151171) (lf 882809988421550142) (lf 5839151171) (lf 5839151171)) (node (lf 7449960527) (lf 7453376415266868084784) (lf 7449960527) (lf 7449960527))) (node (node (lf 774698310208405636) (lf 94567060275244) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468971) (lf 9150539918246993887276) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332425) (lf 5903633720499123699724) (lf 53332287332425) (lf 53332287332425)) (lf 1117028512710705334)) (node (node (lf 10537312389) (lf 1008926169741606923) (lf 10537312389) (lf 10537312389)) (node (lf 12819194011) (lf 9150611981338590085174) (lf 12819194011) (lf 12819194011)) (node (lf 123710025162959) (lf 828750302432985110) (lf 123710025162959) (lf 123710025162959)) (lf 3211543)) (node (node (lf 85837127537679366701088780) (lf 8043600157037493141532) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1035945575865442438) (lf 8855491114249139077204) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407277777095) (lf 7305766425083811184672) (lf 131407277777095) (lf 131407277777095)) (lf 3440973))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 1035945568885194792) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102762974726246480931749908) (lf 7231799291609604079624) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1974385) (lf 999903583229689918) (lf 1974385) (lf 1974385))) (node (node (lf 1433735) (lf 1008906381149601846) (lf 1433735) (lf 1433735)) (node (lf 3288719401) (lf 8634085127377715462188) (lf 3288719401) (lf 3288719401)) (node (lf 1794139) (lf 828753600296828940) (lf 1794139) (lf 1794139)) (lf 893021)) (node (node (lf 14429905047) (lf 1080987064931844192) (lf 14429905047) (lf 14429905047)) (node (lf 4228259873) (lf 1053959967663112264) (lf 4228259873) (lf 4228259873)) (node (lf 12986944728738600517664) (lf 999900282413105174) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3178785)) (node (node (lf 990879889489084556) (lf 8043735265026314502172) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7181393995) (lf 8855473100950141190230) (lf 7181393995) (lf 7181393995)) (node (lf 1117024664621465828) (lf 8781623044573571514400) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277145))) (node (node (node (lf 1105927) (lf 85770967253020) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 1080989262411497512) (lf 15772000427) (lf 15772000427)) (node (lf 52232641372183) (lf 828759097586614280) (lf 52232641372183) (lf 52232641372183)) (node (lf 974965) (lf 127558248497246) (lf 974965) (lf 974965))) (node (node (lf 401425) (lf 123154362794056) (lf 401425) (lf 401425)) (node (lf 1080961229026328720) (lf 1008906378532159542) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 999920078253801626) (lf 999900281742016524) (lf 999920078253801626) (lf 999920078253801626)) (lf 141303889133792)) (node (node (lf 12416360585) (lf 1117019160754192486) (lf 12416360585) (lf 12416360585)) (node (lf 15235342531) (lf 1080989262411497544) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 1044957169407737878) (lf 7181492323) (lf 7181492323)) (lf 3375405)) (node (node (lf 12819112095) (lf 8412724189696705167388) (lf 12819112095) (lf 12819112095)) (node (lf 892941) (lf 9150639022727563657306) (lf 892941) (lf 892941)) (node (lf 131407411962027) (lf 7305793449980110340134) (lf 131407411962027) (lf 131407411962027)) (lf 3490145))) (node (node (node (lf 1138699) (lf 100059182333963) (lf 1138699) (lf 1138699)) (node (lf 11879686315) (lf 954857684640268332) (lf 11879686315) (lf 11879686315)) (node (lf 122609976533143) (lf 7305793433487435923464) (lf 122609976533143) (lf 122609976533143)) (node (lf 958549) (lf 8781541999571487998020) (lf 958549) (lf 958549))) (node (node (lf 10403111059) (lf 1026937269984591883) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503480342) (lf 8412679167994082541622) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832853149) (lf 6494019607249497178132) (lf 14832853149) (lf 14832853149)) (lf 3293449)) (node (node (lf 10537361555) (lf 1080949679992406044) (lf 10537361555) (lf 10537361555)) (node (lf 1026937276495052932) (lf 8412697198885266473044) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789637) (lf 8781415878990712094752) (lf 15369789637) (lf 15369789637)) (lf 3473729)) (node (node (lf 10805813393) (lf 981879282806915112) (lf 10805813393) (lf 10805813393)) (node (lf 16040714443) (lf 9150666050922397696102) (lf 16040714443) (lf 16040714443)) (node (lf 893029) (lf 8781623050071129653290) (lf 893029) (lf 893029)) (lf 3506539)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 125355869618308) (lf 128649974579240) (lf 125355869618308) (lf 125355869618308)) (node (lf 14295916691) (lf 828739306377019400) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090855) (lf 8781541988576371720240) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 385055) (lf 981879282806915083) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 8486466138791496826924) (lf 11879702699) (lf 11879702699)) (node (lf 12691900407449987498056) (lf 7453160222693544607756) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 1693419988264583256)) (node (node (lf 14295408773) (lf 1053962166686400523) (lf 14295408773) (lf 14295408773)) (node (lf 1392794) (lf 963886874261880904) (lf 1392794) (lf 1392794)) (node (lf 1008928926708973774) (lf 7305658333195195957270) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3326231)) (node (node (lf 85837127663781805736230924) (lf 8633895967397272535068) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 40136939708425) (lf 8412697199984778100822) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608413863) (lf 7305793446681575456800) (lf 128108608413863) (lf 128108608413863)) (lf 3178833))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 162730942472230) (lf 1008926169741606952) (lf 162730942472230) (lf 162730942472230)) (node (lf 121510599237829) (lf 7231817306008113594376) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192107241) (lf 909834889216999492) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1695919) (lf 1053942375476805643) (lf 1695919) (lf 1695919)) (node (lf 62125695672361) (lf 8634103141776224976940) (lf 62125695672361) (lf 62125695672361)) (node (lf 12765570287955625000986) (lf 7305676342096147333132) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 2105581)) (node (node (lf 10805764245) (lf 1035953265466703883) (lf 10805764245) (lf 10805764245)) (node (lf 175926021586976) (lf 1026940568519524424) (lf 175926021586976) (lf 175926021586976)) (node (lf 141302345490593) (lf 7969849206241004863510) (lf 141302345490593) (lf 141302345490593)) (lf 3326241)) (node (node (lf 2214846491) (lf 8855392004271011168284) (lf 2214846491) (lf 2214846491)) (node (lf 129206509461699) (lf 9150666042126304673878) (lf 129206509461699) (lf 129206509461699)) (node (lf 136355549880550) (lf 828759099599880230) (lf 136355549880550) (lf 136355549880550)) (lf 3440987))) (node (node (node (lf 581639) (lf 963856091224653852) (lf 581639) (lf 581639)) (node (lf 8633859947400709554314) (lf 1117021358502264872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103367511405016791359471638) (lf 1044931879700398088) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974931) (lf 7969876249829001691198) (lf 974931) (lf 974931))) (node (node (lf 10805715081) (lf 126452897726536) (lf 10805715081) (lf 10805715081)) (node (lf 3691405331) (lf 1080963973643829302) (lf 3691405331) (lf 3691405331)) (node (lf 6510321755) (lf 7305793435686459179020) (lf 6510321755) (lf 6510321755)) (lf 3252619)) (node (node (lf 14564139145) (lf 1117021359777448042) (lf 14564139145) (lf 14564139145)) (node (lf 1613893) (lf 1117019159478976584) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 7305703371390492999706) (lf 15369789635) (lf 15369789635)) (lf 3506477)) (node (node (lf 14966579355) (lf 8486529180390187106332) (lf 14966579355) (lf 14966579355)) (node (lf 1695823) (lf 9150612004428334268512) (lf 1695823) (lf 1695823)) (node (lf 1071986469458690218) (lf 8781559997477323096102) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3424613))) (node (node (node (lf 614411) (lf 9328721960) (lf 614411) (lf 614411)) (node (lf 130303739125901) (lf 1026915279751938092) (lf 130303739125901) (lf 130303739125901)) (node (lf 8191327264458147414166) (lf 1044942874816839688) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 8191264204709729747014) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 1053958870366240852) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 8265123229802647207990) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008927827197329564) (lf 7969786154746709934100) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3244301)) (node (node (lf 14698143899) (lf 7822194192156302082076) (lf 14698143899) (lf 14698143899)) (node (lf 56630687899719) (lf 9150566961834990714964) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062977070778040516) (lf 7305703374689027883040) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3457347)) (node (node (lf 1008894837821505680) (lf 1080958476085461032) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6510207049) (lf 101164465954828) (lf 6510207049) (lf 6510207049)) (node (lf 15906726117) (lf 909828291610361904) (lf 15906726117) (lf 15906726117)) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 286725) (lf 286725)) (node (lf 1859747) (lf 981884780365135912) (lf 1859747) (lf 1859747)) (node (lf 925793) (lf 101166881873968) (lf 925793) (lf 925793)) (node (lf 1080994218402152620) (lf 7305766433879904206896) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1155085) (lf 125351036780555) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 7896161321232462676012) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 1044943974328483848) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 8781623065464292442182) (lf 7986798647) (lf 7986798647))) (node (node (lf 1243039678052057092) (lf 1008923970718318599) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1107989974287310998) (lf 8412724203990356328502) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6376087639) (lf 7305793440084505690132) (lf 6376087639) (lf 6376087639)) (lf 3293455)) (node (node (lf 18143888236557) (lf 8486276978811053899804) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821735768159698950) (lf 9150593983432754987092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219110) (lf 882806692772347936) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3260743))) (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 1008922871206674472) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698569875) (lf 5682263782215928414216) (lf 14698569875) (lf 14698569875)) (node (lf 131407411994799) (lf 1044953872617635888) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302673) (lf 1053936877918584843) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 8412697176895033917484) (lf 12819226795) (lf 12819226795)) (node (lf 15101272279) (lf 8781343810401557757964) (lf 15101272279) (lf 15101272279)) (lf 141303956185305)) (node (node (lf 1237015) (lf 1026943867054456839) (lf 1237015) (lf 1237015)) (node (lf 4228309023) (lf 1053958868151468104) (lf 4228309023) (lf 4228309023)) (node (lf 1004422578034032798) (lf 7305703369191469744150) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3326235)) (node (node (lf 121506572230805) (lf 1008892084880998428) (lf 121506572230805) (lf 121506572230805)) (node (lf 4899512329) (lf 8486511197877514797142) (lf 4899512329) (lf 4899512329)) (node (lf 9076843046387410583718) (lf 7453376406470775062560) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424597))) (node (node (node (lf 13221568645) (lf 9060024331) (lf 13221568645) (lf 13221568645)) (node (lf 10994466657705893576714) (lf 1026943867054456872) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 972894631594852500) (lf 7305631303900850290696) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419314353) (lf 999907981276201030) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3288473613) (lf 116557292929096) (lf 3288473613) (lf 3288473613)) (node (lf 7583703057) (lf 9150620983040286703660) (lf 7583703057) (lf 7583703057)) (node (lf 121510733373595) (lf 7305703363693911605260) (lf 121510733373595) (lf 121510733373595)) (lf 210014640652382)) (node (node (lf 14563942551) (lf 1080989262411497483) (lf 14563942551) (lf 14563942551)) (node (lf 97322144410151951708749891) (lf 1026943867054456904) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9445746397716005191840) (lf 1044942875756363798) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3424553)) (node (node (lf 4228112411) (lf 9150548916650155622428) (lf 4228112411) (lf 4228112411)) (node (lf 1053962173398212746) (lf 9150593986731289870426) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13355938164705535279146) (lf 909828290939273254) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3244383))) (node (node (node (lf 1122313) (lf 1026906483658555403) (lf 1122313) (lf 1122313)) (node (lf 33538393350157) (lf 8043600165833586163756) (lf 33538393350157) (lf 33538393350157)) (node (lf 122610110881943) (lf 999900281473581064) (lf 122610110881943) (lf 122610110881943)) (node (lf 13651122103079349665842) (lf 1044953873557159998) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1812111379) (lf 131948912115723) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680279) (lf 8412670160794827784246) (lf 34638307680279) (lf 34638307680279)) (node (lf 794717) (lf 1044946173620207628) (lf 794717) (lf 794717)) (lf 3482023)) (node (node (lf 972878685320429704) (lf 85766739132444) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 6778691653) (lf 8265105231896812109908) (lf 6778691653) (lf 6778691653)) (node (lf 15772442819) (lf 7305793443383040573466) (lf 15772442819) (lf 15772442819)) (lf 3408183)) (node (node (lf 2214846493) (lf 9150620974244193681436) (lf 2214846493) (lf 2214846493)) (node (lf 5302214727) (lf 8855473108646722584676) (lf 5302214727) (lf 5302214727)) (node (lf 7584194667) (lf 7231916403891613597738) (lf 7584194667) (lf 7584194667)) (lf 3408231)))) (node (node (node (node (lf 548875) (lf 3391859) (lf 548875) (lf 548875)) (node (lf 1417379) (lf 1116992771199516712) (lf 1417379) (lf 1417379)) (node (lf 5839167571) (lf 127555160940592) (lf 5839167571) (lf 5839167571)) (node (lf 7584211023) (lf 7969876242132420296752) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293049477) (lf 131950724382760) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 8486457131592242069548) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348809) (lf 8781623031379431981064) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781975) (lf 1044957173836922968) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312403) (lf 1035945568885194763) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 9150593966940080570422) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195735) (lf 8781541973183208931348) (lf 123710025195735) (lf 123710025195735)) (lf 3227925)) (node (node (lf 33537319477261) (lf 819740898920677404) (lf 33537319477261) (lf 33537319477261)) (node (lf 963883583311200390) (lf 9150611997831264501844) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 128108608643271) (lf 127555698163744) (lf 128108608643271) (lf 128108608643271)) (lf 3342667))) (node (node (node (lf 1597603) (lf 3441021) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 1117009263874179112) (lf 127005875298467) (lf 127005875298467)) (node (lf 102762974726248130400632900) (lf 7305577260705321746440) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1080995317913600174) (lf 882809992917844030) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1433739) (lf 100064618414134) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 9150566939844758159404) (lf 16040583343) (lf 16040583343)) (node (lf 16711885013) (lf 7305631306099873546252) (lf 16711885013) (lf 16711885013)) (lf 1153058410315055288)) (node (node (lf 14429642899) (lf 1035951068658057312) (lf 14429642899) (lf 14429642899)) (node (lf 12819292319) (lf 1008923970718318664) (lf 12819292319) (lf 12819292319)) (node (lf 53332690018337) (lf 882806692101259286) (lf 53332690018337) (lf 53332690018337)) (lf 3473693)) (node (node (lf 121506572181645) (lf 1080949679992668188) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663051) (lf 8634103164865969160278) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 1044946174962384928) (lf 136904835916005) (lf 136904835916005)) (lf 3424599))) (node (node (node (lf 1220741) (lf 774704900767711243) (lf 1220741) (lf 1220741)) (node (lf 11745468587) (lf 1117015860944044072) (lf 11745468587) (lf 11745468587)) (node (lf 52232775721031) (lf 7969741112153366380552) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153054011731837104) (lf 999917876880851032) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 139273) (lf 117657073008712) (lf 139273) (lf 139273)) (node (lf 97318457409680) (lf 954863182198407222) (lf 97318457409680) (lf 97318457409680)) (node (lf 120410684874907) (lf 891813890684928012) (lf 120410684874907) (lf 120410684874907)) (lf 17249018097)) (node (node (lf 10805747849) (lf 1080990363466727526) (lf 10805747849) (lf 10805747849)) (node (lf 15235326147) (lf 1117015860944044104) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 8781541974282720559126) (lf 1859683) (lf 1859683)) (lf 3195179)) (node (node (lf 6375858207) (lf 8634058096983858167836) (lf 6375858207) (lf 6375858207)) (node (lf 614413) (lf 9150612001129799385178) (lf 614413) (lf 614413)) (node (lf 130307900334251) (lf 1071957877524906022) (lf 130307900334251) (lf 130307900334251)) (lf 3375457))) (node (node (node (lf 9740205152083120300038) (lf 1116978478555529244) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 90673421238059478307651596) (lf 8633895976193365557292) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122609976631447) (lf 7305766411889671651336) (lf 122609976631447) (lf 122609976631447)) (node (lf 16510632146) (lf 7969885260326791331908) (lf 16510632146) (lf 16510632146))) (node (node (lf 10134659219) (lf 981901273039798283) (lf 10134659219) (lf 10134659219)) (node (lf 11437260579116744491030) (lf 9150539923744552026166) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761885) (lf 7231844334202947633172) (lf 761885) (lf 761885)) (lf 3211529)) (node (node (lf 85232590831888008332066826) (lf 1026906483658653724) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125358554259650) (lf 8855401042256591503444) (lf 125358554259650) (lf 125358554259650)) (node (lf 1603345246266892386) (lf 7305658338692754096160) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3375425)) (node (node (lf 10805829789) (lf 94562832187432) (lf 10805829789) (lf 10805829789)) (node (lf 7449862223) (lf 9150666049822886068324) (lf 7449862223) (lf 7449862223)) (node (lf 7584194661) (lf 8781541985277836836906) (lf 7584194661) (lf 7584194661)) (lf 3391851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1876141) (lf 123151745351720) (lf 1876141) (lf 1876141)) (node (lf 14430150867) (lf 5460866824533992112136) (lf 14430150867) (lf 14430150867)) (node (lf 7449960495) (lf 7969885249331675054128) (lf 7449960495) (lf 7449960495))) (node (node (lf 774704907479523466) (lf 954857684640038923) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4228243495) (lf 8043744281021662281772) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 6493929530858903093260) (lf 66526963769429) (lf 66526963769429)) (lf 2039929)) (node (node (lf 1286293) (lf 1008926172627337306) (lf 1286293) (lf 1286293)) (node (lf 1556650) (lf 9150620988537844842550) (lf 1556650) (lf 1556650)) (node (lf 123710025162911) (lf 7231844335302459260950) (lf 123710025162911) (lf 123710025162911)) (lf 3227927)) (node (node (lf 85837127663781805736280084) (lf 8264961085922410414108) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489704943750) (lf 9150639019429028773972) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777063) (lf 7969849211738563002400) (lf 131407277777063) (lf 131407277777063)) (lf 3457357))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 1053959967663112232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102762974726248130400518164) (lf 7305586267904576503816) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856946225) (lf 127556101013566) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1695879) (lf 1008906378532012043) (lf 1695879) (lf 1695879)) (node (lf 62125695688745) (lf 8855446056262632734764) (lf 62125695688745) (lf 62125695688745)) (node (lf 52233044189259) (lf 7305658327697637818380) (lf 52233044189259) (lf 52233044189259)) (lf 892989)) (node (node (lf 118208171532435) (lf 1080987063388209163) (lf 118208171532435) (lf 118208171532435)) (node (lf 175926021685296) (lf 1080981565829988424) (lf 175926021685296) (lf 175926021685296)) (node (lf 123710025212121) (lf 127555698081814) (lf 123710025212121) (lf 123710025212121)) (lf 3211553)) (node (node (lf 990878240020267148) (lf 8265096193911231774748) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829174300739) (lf 9150621006130030886998) (lf 58829174300739) (lf 58829174300739)) (node (lf 1117024664621465828) (lf 1044957170078826528) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342681))) (node (node (node (lf 73735) (lf 85766739034123) (lf 73735) (lf 73735)) (node (lf 11745452195) (lf 1117018059967332392) (lf 11745452195) (lf 11745452195)) (node (lf 65427317907479) (lf 7231916385199915925512) (lf 65427317907479) (lf 65427317907479)) (node (lf 958563) (lf 1071978769453793374) (lf 958563) (lf 958563))) (node (node (lf 9731940489) (lf 125353386082376) (lf 9731940489) (lf 9731940489)) (node (lf 131953275027600) (lf 1026920777310076982) (lf 131953275027600) (lf 131953275027600)) (node (lf 990912328639266970) (lf 127555697999884) (lf 990912328639266970) (lf 990912328639266970)) (lf 3187075)) (node (node (lf 14563844233) (lf 1080992560946429959) (lf 14563844233) (lf 14563844233)) (node (lf 14161633475) (lf 1117018059967332424) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 7305631313796454940698) (lf 7181459523) (lf 7181459523)) (lf 3391789)) (node (node (lf 14966595743) (lf 8486511165991677591580) (lf 14966595743) (lf 14966595743)) (node (lf 6241689613) (lf 9150666044325327929434) (lf 6241689613) (lf 6241689613)) (node (lf 131407411765419) (lf 7453376409769309945894) (lf 131407411765419) (lf 131407411765419)) (lf 3514795))) (node (node (node (lf 106507) (lf 4832165895) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 963864884029227052) (lf 97318390292621) (lf 97318390292621)) (node (lf 135804653068439) (lf 7453367386077380771848) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023543) (lf 8191327254005001420868) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 1026937272601968724) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 8486466144289054965814) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305045) (lf 8781415872393642328084) (lf 15101305045) (lf 15101305045)) (lf 3326217)) (node (node (lf 120407060603027) (lf 1116978477548240924) (lf 120407060603027) (lf 120407060603027)) (node (lf 125358554259588) (lf 8486484175180238897236) (lf 125358554259588) (lf 125358554259588)) (node (lf 15906709733) (lf 828759099197227040) (lf 15906709733) (lf 15906709733)) (lf 3506497)) (node (node (lf 15100813469) (lf 1008900880973791272) (lf 15100813469) (lf 15100813469)) (node (lf 14966972615) (lf 9150666053121420951658) (lf 14966972615) (lf 14966972615)) (node (lf 7315693613) (lf 855785096081817648) (lf 7315693613) (lf 7315693613)) (lf 3539307)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 131948912115752) (lf 1368103) (lf 1368103)) (node (lf 14698602707) (lf 7231754255613330292744) (lf 14698602707) (lf 14698602707)) (node (lf 132507192090831) (lf 7969903263730184568880) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 647215) (lf 1008900880973791243) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 8634040091381441675308) (lf 11879702695) (lf 11879702695)) (node (lf 123709622509781) (lf 8781325796003048243212) (lf 123709622509781) (lf 123709622509781)) (lf 206716307144792)) (node (node (lf 1745045) (lf 1053962168901124186) (lf 1745045) (lf 1745045)) (node (lf 499757) (lf 981901273039798344) (lf 499757) (lf 499757)) (node (lf 8265145767599913156766) (lf 6494019608349008805910) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162395)) (node (node (lf 88521223397525) (lf 9150404801462079504412) (lf 88521223397525) (lf 88521223397525)) (node (lf 5973286983) (lf 8486484176279750525014) (lf 5973286983) (lf 5973286983)) (node (lf 131407143526567) (lf 7969876233336327274528) (lf 131407143526567) (lf 131407143526567)) (lf 3244369))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 162730472685576) (lf 1026940568519524392) (lf 162730472685576) (lf 162730472685576)) (node (lf 119311307415701) (lf 7305604282303086018568) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363561) (lf 972885284000301124) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7600842271574581133446) (lf 1080963975187660854) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288702993) (lf 8855464070661142249516) (lf 3288702993) (lf 3288702993)) (node (lf 12765570287955624935450) (lf 7453250294686092181516) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 2105565)) (node (node (lf 10134659209) (lf 1053967664244621319) (lf 10134659209) (lf 10134659209)) (node (lf 175925887369248) (lf 1035947767908483144) (lf 175925887369248) (lf 175925887369248)) (node (lf 123709890961569) (lf 8781505945485701529622) (lf 123709890961569) (lf 123709890961569)) (lf 3162407)) (node (node (lf 2214846487) (lf 9150539909450900865052) (lf 2214846487) (lf 2214846487)) (node (lf 129207314800843) (lf 8412724223781565628506) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355549880548) (lf 1044931881713664038) (lf 136355549880548) (lf 136355549880548)) (lf 3473755))) (node (node (node (lf 1122439) (lf 963856087935844363) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 1117024657037197352) (lf 1417261) (lf 1417261)) (node (lf 122610110882003) (lf 855785093397463048) (lf 122610110882003) (lf 122610110882003)) (node (lf 974899) (lf 7969885257028256448574) (lf 974899) (lf 974899))) (node (node (lf 11879456905) (lf 126450682888203) (lf 11879456905) (lf 11879456905)) (node (lf 1515669) (lf 1116992771199664182) (lf 1515669) (lf 1515669)) (node (lf 6241869909) (lf 7969885229540465754124) (lf 6241869909) (lf 6241869909)) (lf 3285391)) (node (node (lf 828750302433935496) (lf 1117024657037197323) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4899512387) (lf 1080992560946430024) (lf 4899512387) (lf 4899512387)) (node (lf 15369789603) (lf 882806692369694746) (lf 15369789603) (lf 15369789603)) (lf 3522861)) (node (node (lf 12819095703) (lf 8634103132980131954716) (lf 12819095703) (lf 12819095703)) (node (lf 647243) (lf 9150621011627589025888) (lf 647243) (lf 647243)) (node (lf 1071986469458493610) (lf 8191327237512327004198) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3457381))) (node (node (node (lf 1155211) (lf 116553870016523) (lf 1155211) (lf 1155211)) (node (lf 11879686285) (lf 1035922479140896812) (lf 11879686285) (lf 11879686285)) (node (lf 9076798002144061571222) (lf 8781532959386884407304) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 1044946177512521798) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190509587) (lf 1080980466318344203) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802505322663) (lf 8412697182392592056374) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 8781442893991406600212) (lf 1826911) (lf 1826911)) (lf 3162383)) (node (node (lf 14698111123) (lf 7895981168451274506268) (lf 14698111123) (lf 14698111123)) (node (lf 56630687948871) (lf 8412724220483030745172) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 7969786161343779700768) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 1335331) (lf 1116987273641295912) (lf 1335331) (lf 1335331)) (node (lf 7584096335) (lf 891789699885613068) (lf 7584096335) (lf 7584096335)) (node (lf 15906726061) (lf 972878686393663536) (lf 15906726061) (lf 15906726061)) (lf 3342703))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 1008906378532012072) (lf 11476983971) (lf 11476983971)) (node (lf 7584096329) (lf 855780694075883568) (lf 7584096329) (lf 7584096329)) (node (lf 1957999) (lf 7969849220534656024624) (lf 1957999) (lf 1957999))) (node (node (lf 3020136461) (lf 126450682626059) (lf 3020136461) (lf 3020136461)) (node (lf 3288719403) (lf 8043735273822407524396) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348821) (lf 1044946173351772168) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 1044957172628963398) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 1008923973335646294) (lf 10537312403) (lf 10537312403)) (node (lf 1107986675685179542) (lf 8486511180285328752694) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6376087631) (lf 7969876226739257507860) (lf 6376087631) (lf 6376087631)) (lf 3326223)) (node (node (lf 15944730714125) (lf 8633850931400998748188) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393151171) (lf 8486529211176512684116) (lf 118211393151171) (lf 118211393151171)) (node (lf 13208400238163494748198) (lf 891813892027105312) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3293511))) (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 1026937269984591912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8043744303020015894674) (lf 5903624711100845686792) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1080995317913796814) (lf 8781623053369664536624) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1433745) (lf 1080958476085461003) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 8486484153190006341676) (lf 16040452267) (lf 16040452267)) (node (lf 16711885015) (lf 6493974566855176880140) (lf 16711885015) (lf 16711885015)) (lf 136904835801273)) (node (node (lf 10256632915856606773254) (lf 1026943869403299936) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 516151) (lf 1080980466318344264) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 7969786155846221561878) (lf 1843297) (lf 1843297)) (lf 3375389)) (node (node (lf 121506572230797) (lf 1026906483658915868) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933166948361) (lf 8634085150467459645526) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 8191246169420499304480) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473749))) (node (node (node (lf 10000375941) (lf 9060286475) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1035951066443415592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990909030104334484) (lf 828753600028393480) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153054011731837160) (lf 127556637884486) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 139277) (lf 116553870278667) (lf 139277) (lf 139277)) (node (lf 91882494582086001678942224) (lf 8855491092258906521644) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610245066955) (lf 7969786150348663422988) (lf 122610245066955) (lf 122610245066955)) (lf 210014640652350)) (node (node (lf 12416376969) (lf 1117018059967332363) (lf 12416376969) (lf 12416376969)) (node (lf 13356277955) (lf 1035951066443415624) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214564941984) (lf 8781532967083465801750) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3457321)) (node (node (lf 6375596059) (lf 8265123215508996046876) (lf 6375596059) (lf 6375596059)) (node (lf 1053962173196812426) (lf 8486529214475047567450) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13355929156955920744490) (lf 972878685722574886) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3277151))) (node (node (node (lf 9740061023700435124228) (lf 1035913683047514123) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926672416781) (lf 8264961094718503436332) (lf 59926672416781) (lf 59926672416781)) (node (lf 135804250415303) (lf 127555697967112) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023651) (lf 1044957172092092478) (lf 2023651) (lf 2023651))) (node (node (lf 3422724115) (lf 131950724382792) (lf 3422724115) (lf 3422724115)) (node (lf 30239992635415) (lf 8486457137089800208438) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321693) (lf 1044953870201716748) (lf 6510321693) (lf 6510321693)) (lf 3547567)) (node (node (lf 972878685320413320) (lf 954848888546983964) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 97926681115941660810297348) (lf 8412679184486756958292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772442787) (lf 8781532969282489057306) (lf 15772442787) (lf 15772442787)) (lf 3424567)) (node (node (lf 2214830097) (lf 9150638988642703196188) (lf 2214830097) (lf 2214830097)) (node (lf 6375989323) (lf 9150621013826612281444) (lf 6375989323) (lf 6375989323)) (node (lf 7315742821) (lf 7305703380186586021930) (lf 7315742821) (lf 7315742821)) (lf 3424615)))) (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (node (lf 15369347235) (lf 116553870278696) (lf 15369347235) (lf 15369347235)) (node (lf 6107603027) (lf 1071953476190060592) (lf 6107603027) (lf 6107603027)) (node (lf 7584210991) (lf 1044942877501194288) (lf 7584210991) (lf 7584210991))) (node (node (lf 6346382602072256233604) (lf 136347495235595) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 8634031084182186917932) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 1044957168468213768) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781943) (lf 1071984269562069086) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670547) (lf 1053959967663112203) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622839) (lf 8634103147273783115830) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195727) (lf 1044953870738587668) (lf 123710025195727) (lf 123710025195727)) (lf 3277077)) (node (node (lf 51129505521677) (lf 7822239228152575868956) (lf 51129505521677) (lf 51129505521677)) (node (lf 1035941177349128326) (lf 8634112170965712289876) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643239) (lf 1071957877122252832) (lf 128108608643239) (lf 128108608643239)) (lf 3375437))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 981902372551442472) (lf 127005875364007) (lf 127005875364007)) (node (lf 102762974726248130400632852) (lf 7969660047360073564168) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1080995317645164718) (lf 891817192172601406) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695883) (lf 981884780365135879) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 8412724198492798189612) (lf 1450033) (lf 1450033)) (node (lf 16711950553) (lf 8191075021639542636556) (lf 16711950553) (lf 16711950553)) (lf 1121531562716496056)) (node (node (lf 12282224791) (lf 1035951066443415563) (lf 12282224791) (lf 12282224791)) (node (lf 105015575691422) (lf 1026938369496236104) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510338081) (lf 891813891356016662) (lf 6510338081) (lf 6510338081)) (lf 3490077)) (node (node (lf 720662262378037388) (lf 1116978477548503068) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6107553867) (lf 9150611998930776129622) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803303) (lf 8191327234213792120864) (lf 136905372803303) (lf 136905372803303)) (lf 3490135))) (node (node (node (lf 13221666949) (lf 774704907143184412) (lf 13221666949) (lf 13221666949)) (node (lf 11611234467) (lf 1035953265466703912) (lf 11611234467) (lf 11611234467)) (node (lf 52232775720983) (lf 7231889363602151653384) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153054011731804336) (lf 127557845844056) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 3288604689) (lf 119855827861576) (lf 3288604689) (lf 3288604689)) (node (lf 131953275027628) (lf 963870381587365942) (lf 131953275027628) (lf 131953275027628)) (node (lf 999920078253867210) (lf 909828289194442764) (lf 999920078253867210) (lf 999920078253867210)) (lf 17249018081)) (node (node (lf 12416458901) (lf 1080990361923141643) (lf 12416458901) (lf 12416458901)) (node (lf 13624729795) (lf 1035953265466703944) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 1044946174291296278) (lf 6913040483) (lf 6913040483)) (lf 3244331)) (node (node (lf 10805829787) (lf 8855419025868775440412) (lf 10805829787) (lf 10805829787)) (node (lf 565261) (lf 9150621008329054142554) (lf 565261) (lf 565261)) (node (lf 130307900137643) (lf 7969849215037097885734) (lf 130307900137643) (lf 130307900137643)) (lf 3408225))) (node (node (node (lf 9731907717) (lf 1116978477548142603) (lf 9731907717) (lf 9731907717)) (node (lf 11068532865973856059404) (lf 8855256905078282829868) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 118211661586583) (lf 7969849198544423469064) (lf 118211661586583) (lf 118211661586583)) (node (lf 991349) (lf 8191246189211708604484) (lf 991349) (lf 991349))) (node (node (lf 10403094675) (lf 1008922873824018516) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 8043744286519220420662) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305051) (lf 7305631310497920057364) (lf 15101305051) (lf 15101305051)) (lf 3227913)) (node (node (lf 10404368998033204142090) (lf 1035913683047612444) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 116561454579844) (lf 9150548947436481200212) (lf 116561454579844) (lf 116561454579844)) (node (lf 1603345246266892356) (lf 6494019613846566944800) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3408193)) (node (node (lf 123705863954589) (lf 954857684640038952) (lf 123705863954589) (lf 123705863954589)) (node (lf 13893198023) (lf 8855491124144743727206) (lf 13893198023) (lf 13893198023)) (node (lf 925805) (lf 1044946175633473578) (lf 925805) (lf 925805)) (lf 3441003)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 15369347205) (lf 125351037042728) (lf 15369347205) (lf 15369347205)) (node (lf 14698586323) (lf 5682227753418909384712) (lf 14698586323) (lf 14698586323)) (node (lf 7449927759) (lf 8191246178216592326704) (lf 7449927759) (lf 7449927759))) (node (node (lf 774704907278172292) (lf 963864884028997643) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449468967) (lf 8265105209906579554348) (lf 7449468967) (lf 7449468967)) (node (lf 66526426865737) (lf 7231799293808627335180) (lf 66526426865737) (lf 66526426865737)) (lf 1693419988264583256)) (node (node (lf 14295474325) (lf 1026940568519524363) (lf 14295474325) (lf 14295474325)) (node (lf 1556634) (lf 9150639002936354357302) (lf 1556634) (lf 1556634)) (node (lf 122610245099727) (lf 7305631311597431685142) (lf 122610245099727) (lf 122610245099727)) (lf 3277079)) (node (node (lf 85837127663781805736280076) (lf 8412535038512355262492) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4899528773) (lf 9150666041026793046100) (lf 4899528773) (lf 4899528773)) (node (lf 135805324288199) (lf 8191210140623480274976) (lf 135805324288199) (lf 135805324288199)) (lf 3490125))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 1080981565829988392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311307530437) (lf 1044917586049024008) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584210993) (lf 1071961177267748926) (lf 7584210993) (lf 7584210993))) (node (node (lf 1433759) (lf 1026920777309929483) (lf 1433759) (lf 1433759)) (node (lf 7583703087) (lf 9150593961442522431532) (lf 7583703087) (lf 7583703087)) (node (lf 52232909840411) (lf 7969741114352389636108) (lf 52232909840411) (lf 52232909840411)) (lf 761917)) (node (node (lf 118209782145171) (lf 1117015861950873696) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926021685280) (lf 1117010363385823304) (lf 175926021685280) (lf 175926021685280)) (node (lf 123710025212065) (lf 1071957876451164182) (lf 123710025212065) (lf 123710025212065)) (lf 3244321)) (node (node (lf 990879889489035404) (lf 8412670146501176623132) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 99740291233317385788735498) (lf 8855491115348650704982) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957033582820) (lf 828755801064947750) (lf 131957033582820) (lf 131957033582820)) (lf 3359067))) (node (node (node (lf 188423) (lf 954848891969896476) (lf 188423) (lf 188423)) (node (lf 15772016811) (lf 1080990361923141672) (lf 15772016811) (lf 15772016811)) (node (lf 103367511432038939215151174) (lf 7305703361494888349704) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958547) (lf 130857454469230) (lf 958547) (lf 958547))) (node (node (lf 10805715085) (lf 125351037042699) (lf 10805715085) (lf 10805715085)) (node (lf 131953275011216) (lf 1035927976699035702) (lf 131953275011216) (lf 131953275011216)) (node (lf 999919527894007962) (lf 7305766414088694906892) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195139)) (node (node (lf 14564139157) (lf 1080992560946429963) (lf 14564139157) (lf 14564139157)) (node (lf 15235375299) (lf 1053968763756265544) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 828753601236353050) (lf 15504023779) (lf 15504023779)) (lf 3440941)) (node (node (lf 10671579287) (lf 8634085118581622439964) (lf 10671579287) (lf 10671579287)) (node (lf 7315431437) (lf 8486529217773582450784) (lf 7315431437) (lf 7315431437)) (node (lf 129207851638955) (lf 1044943976341749798) (lf 129207851638955) (lf 129207851638955)) (lf 3375461))) (node (node (node (lf 221195) (lf 9060286504) (lf 221195) (lf 221195)) (node (lf 11611234445) (lf 981879282807144492) (lf 11611234445) (lf 11611234445)) (node (lf 135804116066455) (lf 7969876220142187741192) (lf 135804116066455) (lf 135804116066455)) (node (lf 991351) (lf 1044953873959813188) (lf 991351) (lf 991351))) (node (node (lf 14161240211) (lf 1035944469373550603) (lf 14161240211) (lf 14161240211)) (node (lf 135802505339063) (lf 8634040096878999814198) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101304989) (lf 7010555462912068419604) (lf 15101304989) (lf 15101304989)) (lf 3178765)) (node (node (lf 14698127515) (lf 6715389547731715719196) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 8634058127770183745620) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 7010555469509138186272) (lf 15638241477) (lf 15638241477)) (lf 3522881)) (node (node (lf 123705863938193) (lf 1026915279751708712) (lf 123705863938193) (lf 123705863938193)) (node (lf 16040714439) (lf 720652914045222924) (lf 16040714439) (lf 16040714439)) (node (lf 892973) (lf 882806693846089776) (lf 892973) (lf 892973)) (lf 3162479)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 136347495497768) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430134467) (lf 7305541231908302716936) (lf 14430134467) (lf 14430134467)) (node (lf 132507192090799) (lf 1044946176036126768) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81605370723245044590002182) (lf 1026915279751708683) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 8855401020266358947884) (lf 12819243183) (lf 12819243183)) (node (lf 136903762043093) (lf 6272586616372495335436) (lf 136903762043093) (lf 136903762043093)) (lf 141303956300009)) (node (node (lf 10537312389) (lf 1080983764853276683) (lf 10537312389) (lf 10537312389)) (node (lf 499741) (lf 1008922871206674504) (lf 499741) (lf 499741)) (node (lf 1008928926708973726) (lf 8781415873493153955862) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3195163)) (node (node (lf 88521223397517) (lf 954848888547246108) (lf 88521223397517) (lf 88521223397517)) (node (lf 4899528713) (lf 8634058128869695373398) (lf 4899528713) (lf 4899528713)) (node (lf 9076870068535266394310) (lf 8191237162221244547104) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342673))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 1333091880732508168) (lf 1035947767908483112) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 121510330671253) (lf 7969687068957837836296) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074417) (lf 999906881764573252) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1187857) (lf 1080963973643681803) (lf 1187857) (lf 1187857)) (node (lf 7583703085) (lf 9150611975841031946284) (lf 7583703085) (lf 7583703085)) (node (lf 12765561280206010400794) (lf 8781415867995595816972) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 1941725)) (node (node (lf 12416376981) (lf 1053967664244621323) (lf 12416376981) (lf 12416376981)) (node (lf 1597507) (lf 1053962166686400584) (lf 1597507) (lf 1597507)) (node (lf 141302345441441) (lf 7305793441184017317910) (lf 141302345441441) (lf 141302345441441)) (lf 3211559)) (node (node (lf 4228128799) (lf 8043744272225569259548) (lf 4228128799) (lf 4228128799)) (node (lf 129207314768067) (lf 8486511200076538052698) (lf 129207314768067) (lf 129207314768067)) (node (lf 1925227) (lf 855785095410728998) (lf 1925227) (lf 1925227)) (lf 3490139))) (node (node (node (lf 1237127) (lf 981870486713761803) (lf 1237127) (lf 1237127)) (node (lf 33538393350187) (lf 819749695013699628) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311441748167) (lf 882806691161735176) (lf 119311441748167) (lf 119311441748167)) (node (lf 811091) (lf 1044943977952362558) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 128651921014856) (lf 11879587985) (lf 11879587985)) (node (lf 1507476) (lf 7896161326730020814902) (lf 1507476) (lf 1507476)) (node (lf 761947) (lf 1044943974596919308) (lf 761947) (lf 761947)) (lf 3318163)) (node (node (lf 972865490509791368) (lf 1117024658312331376) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 5704851525) (lf 1117021358502264904) (lf 5704851525) (lf 5704851525)) (node (lf 15772475619) (lf 972878684917268506) (lf 15772475619) (lf 15772475619)) (lf 3178801)) (node (node (lf 14966579351) (lf 8855464061865049227292) (lf 14966579351) (lf 14966579351)) (node (lf 647239) (lf 9150639026026098540640) (lf 647239) (lf 647239)) (node (lf 1062978719843958954) (lf 1044957170481479718) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3506533))) (node (node (node (lf 1269899) (lf 119852807553035) (lf 1269899) (lf 1269899)) (node (lf 15906250925) (lf 1053936877918814252) (lf 15906250925) (lf 15906250925)) (node (lf 9076770979996205891734) (lf 7453376393276635529224) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974951) (lf 8781560015069509140550) (lf 974951) (lf 974951))) (node (node (lf 46731190509573) (lf 1117009263874179079) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802505322647) (lf 8634058111277509328950) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034775) (lf 882806691967041556) (lf 53332690034775) (lf 53332690034775)) (lf 3211535)) (node (node (lf 8043492070650799079562) (lf 8043555121041219354652) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98530627489893313900199942) (lf 8486511196778003169364) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 56631493189671) (lf 1044931881311010848) (lf 56631493189671) (lf 56631493189671)) (lf 3260741)) (node (node (lf 2886000675) (lf 100060390408232) (lf 2886000675) (lf 2886000675)) (node (lf 794697) (lf 792721503199559712) (lf 794697) (lf 794697)) (node (lf 16175177957) (lf 999900284157935664) (lf 16175177957) (lf 16175177957)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p33557 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20943be46b990661ae2414c8310d71209e41486b89023209c35c477b905e1ae236cc82d0d7119964088664868b1dec1a240158db2005236bc6d700293cfe3448f3e9e23020478843c181060f0204bc07d012d024e03e80928463018411843c381060f0a1e3c083078d08d6030823484670184119423780c208da12dc08104b50e3e031838e8273017c09c409180fa0242047c07d011d025603e80949d3f01fc74f417f80fe05fa1c8c06307210e4e0318392871b018c1c64f158d0e3c52771c34f1dc501c602180709d7b15940174101806a032c0808ebc8eb3201c3ac4fc581963af27e1c6890d513e6e0e2805905d23e6a7e0c57706e13efe29e853f0d810e5603183949f7b14842918fbb883a13527dcc5fd05052a562818a949f6f04f416f478d8ed61e3238ec8230e393ed6071812683a3074405e4fb38402086a381c2a70c61027e381809e8e1f1fe43874f618f021baa36fc05500f61b7c1a147698cde1da23c1c0551f651c0604f8f6102511bf604f86fd0e02208c40986eb0f063ece034800706fd0f2604183c88fdb1fb44158fb190721b12379c2e90de53eb605482d486870f7402a83431f593ebe02a8fad873e0e02383c707013d3eae02a81289d9b14bc7664fa98dde1e727d3c6fd013d3d267a482289ecf048c223480d9056203433247618dde1d827abc0c904720a24379474186160c1238cc52f08111bce02a86f30f921d04113800f000a3d5a379c0550de61c647b346ff802a027c37f86d68ea31f243a84fa5854218c27d1c63f1d9d1e263b587889d9b027c2048ecd0df91c2e150864682031c2c0804fa19f160cf27cfc0d905991c8e10087229f3b0154060808900d21bbc37d4f9b81d2049a7ccc4db082213fc25d4f4380c23d0a122c07904893e5e7c28f9584763e4e3a3881c9f0b19bc7c24f91863a0ae419e4f8f86160b7a78fcf1f0e893e3606c827d05993db603e80d904fa3db27c5c8190ee13e2634c8f878d72205c41588288e8f201c3a34f43853a3d0a7c2c6770d313e0e2d685a09f0320e43dcc82b0f713dfe16183349033206c40c47058e0a027a7bec7af0faa20fa3d1c82b0f453dee08a82de9ef31a0428186c8906b20dc41a8f3a8e171c2c41286ec9eef0fe42904f5f81aa3d7a3a5c8230e951bbe40986ee9d7b016411c8ebc878b020c1e24ebd806a019a37cc8250df11d7e3af82c69017199435c8ebd10153dd67b886c89ee719bc79d8f718d723af441a46e98fae1ba441a86c89edf3a9c3eb4f6d8092023a3a6c8250e993d7e03e803f011d1cf601f804103691b863048ac28dbf1e2404f86e10e0d1b5639e87410daa1b7c37587871ebd3dae380809e9ebf3d7c0354f6990261e0a7b3c0670006049a7b2c0431da13d8e7b0809e8dbb1b7404f471590261c527b0c71510261c0236ec6dd0e053d7e00383808e23208c3884f4780ce027c7a386ea8e470aa403082f504611c5e3fc87228dbb1b7438b81269ebb208c39e471f904a1c7a3c0c8230f011bfe41286fe9eb71ccc0f54f59814a0b327abc12700ce3d5638888230dd53d4e08087351ea320943854f4f8dbe1d027a6c8391e9720ac3f64f498e82027c36f87048db71b6c38681008ebf027c3af8f4790461bf27a2c06105523d0e10082309e830c343554eab80c20aa41008232900b20f431c86e58dca2012754c6770d8e3aa434b47698cee3aaa373c6e70ed13cfe24f86ac841308243364f3d82660c1a79dc6770d913ce60f981b68dc72064371877106693cde3458f35861a1ab278ac6cd1e293cce772802e9e630b0c55e4f2f8406012410d4f2d8d061b22795c1151e4d1d8e41b87629e5303ec793c31105bd3c9620a84a11e4713e4790c11708853c7e37187709e3b107425084f1023a110a78dc11d05bd203e40786648f4b206c3d24f198f421ede41b87b69e2f1edc41b88149e2b16bc3544f1381be0b323d5c8370f553c46151825a9e1f12a436786a89e1b1a0c19382ee9e1719cc244840d08593c2600d802b06dd3c1e02783749e0b080c18d4f03862e0c6c0408203054a096a763c34f1d8d3c0604183ef069e0f2277fc6cf0d613bf636786d10b793bee05280a90a413be61ce8c849def018c1c7868d07193bd63c28ef38ff21c5a778c38f1ddf16342cb866c9ddb02bc05a802e9dd717b4774c6710ade3b9e35c87db103620b2772c2050cd911ee346847b00c60fbc1c74ee380c60fbc1c64ee18c8e19441508edf87f202f276ec0f1084d3b6e34386ae9db30d2c1a6866c8f87208c3e14ed7814602c40fd4ed5816e07ea769c5bd0b6e1a1c336407180ba03740384ed180ba01c2767c0df05a93b36411879a9d970424106802e9d930a843174ec781060fbc1e04481890219a423d4ec5814a148228fc063068e0e3a28dc51f0172146a761c6b9066a20a4415876e9d830864108802e9d7f137c1d985e909721ae43db8ebd906e209a75dc5e90766171275cc66f0d3215b475bc8170fb320ac3ec4eb589be17dc759c26b1d631ae43ac8807105d3abe26f83b3097d3ab626d84ba9d571a643638ea9902a3a9e41b88349d4b19a4751c6cf061e3a8625786ac9d3f03dc0bf469b8cde19f434d4e9d863a2a4274dc31d13113a6620c841b005d3a5e26d84ff082212e274ace95159e12645784e95891e12445694e93857e17c41354e91844608ea34bc66f0d2d) (ReplayFast.packedGroup 6 0x64c49d85f32126426c49786d10f7240f47a59040a13713943dc87290cde01dc03d87f7205e246418e88a1204a219c84cc253212f05dc18d50958f461f642b5865f0859424e847894ea12313a41b283d8a11f100446e508d80ee01ec2058417082a246448684c18a0a1302835c5e520d5422683686c0a06b105c22341939f0a205c7a5906d0f7240d4497903d0326422426f84ed09d2246443388f7082e110c0bb86c10a7e06c2836c07b00f2178c2ff85fb20da253a844cf85102e1ee481a892f207a206433790670db20c74844508b82ee06d2844c2151141421e3488304888b10542225085864e0bc2841c77b0fe2171a840c66b0af601441a5836ea0fb10542214193832641f483fc4e911ed41f60c9907b824641ce2768866832703ec03b807503261ad4839819920f541de3488133060941ce834872a832741f40c9891901f619bc03b807b00ea204441487b70e5e1e1c0cc9072a0e31b64834c8191f09064e8389069032624bc07d907720fb0c7c83dc11510cd41e6129831aa0ef19bc414872f09de01dc03a819910ce418c0bb8f7309fa134283ac8190d3141ce433812311ed41c607d86770816105c20e88f7121a122c837d05f085d41b64a5906b8c121712834c5e3032624bc27790678bde253c36886c0a0cb15642ec5063864641860bb8316a0b71fac3c741938326047447b5057822e219a817c5010979064e33b8495032640743e8419381f6125482d89190cee01dc03d807500f2064c297905710ce4184217865f0d2e205c40a87291e963a9c0cc86c90d6a0c8c2e3902f1295418633b905f8f52417640f8696a0b701dc03d8787081e1eec82cc7a5085d415e29784950cee05dc34b8677102a3a9c364905586460c5a0c9c4950a66140c48685011232125433b819320a7205c34b4193883a13f407d807700ea1ca40c9886720a313cc827c17709a141363e787d10f462064217865b0d2d412e2ae855b005d40962739024a0931fac408478789ba1e1a823c67b0d2e41167c58336a08707dc0f780bca0831b0480dc5e3203540fe15f826ca07b01dc03d84d909de13d448c878711ed40ee1918336a073094c2ed503789b21b0281ac3ff11b940ce39886b8a0633e1c34b502f86422284816c253062940ae101825aa05301ec03c8f4ea04f20643f7502580ee01d4811c31f204307a40cb501f9f321eec80ec8190d2d406e03d80790bfe17e449d894b1e9f15442e34787881e12fa005c0590f0e3da47a78f6b001608a280cc07d01ae02f280bc3470719405602580909ec30e047b0806a99870a3414c8cc28def00e402b80c3202a208c38886f6a02b062c04450138abe1762808c4f7036d403e01b839b070215267b080688a87152435e85428df3022437c81eaa01b0114768500b83920ba40935009883a13bc28684cea00f0d1c2398fd09fab17ec7ea500583c2148a75ec5671d79400e1f083df1cf5400603e81b49fff13e43604ffd86a60d443364f57808e3d5a7fdced906dd1fe63fc87bb09713fe614f8f129fef103c25c4fe581b23f927fac3e10fa93fce37a879f08113fc632286c09fdf011c0494f5b8e223d6a7f6c5590af53fae15082cc83a3017c0e84fe580923f927f4c01701213f9e02380908db70b84197416b82d61b6c3904fe584fa024a76fc1e11dbd3f8e317862d1fc3157c2ef4fdf86820dfa7eec61d01793f6e07681388df31be439a4fd99db20dca7ebc3f91f55199617f866c868b0d143324edf855a3b7a7eac5590bbd3f4e2fc85de9fa30fd41c64fcf8ae219b27e6c0e902d53f2e1a3836e9f9300b41b84fc79dca086a7a4c1ff050e3d227dac1290e221c227d7c7d51eb53eae156862e9ea73d4c0f54fa7868e0e527a4cf491f893e761fb851e9eaf06a406b80909e931bac3a5824a9df30d041c04ef18eee1ae2765cee70ad53a6e06b80929d2715dc1b948378d721ddc19b428180920a040494833855a0cba418c6cd0d6120be26f87f6905b01647a4482b80c63bc236fc3e50dbd1b5602d86d488f711ec23e482782323b2a38cc3e10e31209603a8f9c904706f47da481b837a3eaa409c1bd1ead203e1ef8fae900f0ea477c406b80aa01aa033c05500cd01a602a806880db0154036416b80ee05aa113c059044d091e03c824682db01dc0b6438180b60e02044c07501110dfe02d837e870b016c1c2438380b60e0a0b7c07702dd08ae02c822a84530164114412980ae04a2095c0570255049e02b8126886319cc21844358ce610d2219c673086510be339842e849701e412543b780f60eda34cc66f0d311a76337869c885b19cc216424980f209223fec31f1d351fee18e8e928adf19c42b7456b8ce215aa2b6c6710ad91fe640d880e8fcf206c3f347ad90361eb23b3c81b0ecd1d1640d87448fb7206c3ed47f79056209a3c8c82b0f211d5641587548e5320ac394401590260052386c8130e191f564118fa68ef3208c3fb47778ef21dda3aec7790eb91d263bc87488e631de439847d38faa1f4a3dfc7d50f7d1ebe3ea87ae8f531f543d447978faa1e5a3c5c7d50f151cbe3ea872e868b201c1a247f1900e1fc23f4c8070fd11e5640387948fbb201c3ee47eb906e1faa3f1c8370fc51dae3b587fc8f971dac3e547b58ed61ed23cfc76b0f3d1f263e487fa8f8f1fe43e347b38ff21eca39cc7f90e711b5e41286d68efb)) (q (ReplayFast.packedGroup 6 0x1794844914a92a3138c4a851538d7e3fbe0d98fef036145463cb87dea29f15ec0289040a29b1a4423c514b89b6140425c51498bea0c7415c8270a28f0c9c86d5145895642728a1c04b012d3f8604180811fc14506308858490071f6c4014deb9bd633541308e00a27f020c03f84f309a544f61e683cb192d44ee34386aaa187430c29951398946442a89bcea70d8d44d63d4842ca26717fc36051318bbe17842fc862ea25f181c363512d8c361922895c7f72253205c34e51278bf21772892c07d00fe13e409181b48dff13d424e907c87631f2438243af875e0ec437f5123815e02ac041807f1f76148c2694f898cde3e22890c5510ad9447e1d984b8a23b103c2175119810601fc2789118a2370ecc2e35119882e135288bc5b10d51162e2c5866ca22b0a0c05680a105a9444e82485c29b73088c6dc4fe39fc61772888cf710d8d1b9e33e82f10d2e1b9c410510f8a0212ea7ddc08300fe3eea886c07d00fe13dc0fa81b2a2171a2435651098dca1dea82cd0590db1441e852842c9abf19bc8184d039a06357c0c38cd0a20b0a8c1038232a2070a7487a51018096024a513ca2706c2283a87fc5eb0c221fdc41c90eaa1fb082c33650fb8cda082c18d50f99d2e123c27f87b90f9e14ca87bc079050e1c1287ac201046543ce1a5841506dd43c629c8522a1df01ec1f387d499b30f2c1e78cd8a1db43b429585311b3d43b673a852f1b3909d606c8275012543ae33f86c6a1d3037c0ea80bca1cf0e9471e50e587ee0e4a871c5ed20cd20d641a8814a1c3154475c50df8ade437675b8698a1b70c7419b42f380be0bca827c41d209d3c8627b849d082a3c8286cc5510ad5435e0288fd8a1ab430405e807f0635434e1b2835f11a943463378f878d360c747c350cf863a0afc76150cd8c721b9440e50cb8f4a1fba2a4c54906fd43267c084ba8f6b0f042f0465d89361ed437a42f380c61202176c2ed0cba0bca7e6c1c31f99431e14f82cca18b0a7c19750c38fa620a2860c081054a02f285fc2a9046142f627981b48e03015c38050bb84c242e60ff8244a16f014401750b58ac242ce347866ca16302a4053862ca15f075c0798138a15b1184855c3f507251e3e1f7878e9ec706f47b1812aa153170c847c323211b090c18a50898f7e20fc3de87f10c12170432c86c485af12741b742cf85ae029c16746138a0e184c362507f8c1618e283dcea70d8941ce2578efea0db088c6df50678a9e15b282dc40d090e10ba3f1c5850fc61f5a4a8c40d12a1415e299903d8fa620fa4a8c4871ef210bc3d2883a925f12bc27b8544923313d4360490d89ea110247bc68b0b62237636686aa86eb18243634193a0ae23dc0c9837491431f0439888679e5206620c9c19312a224bc4508867204a40f40c989510e561e943d684a711ba2434281840d12323c2a82bc19312a212b41ba503d914241ca814c4f7214522864508374923312143408457072e2372450c8a11232064c4a89029125f12bc4975029890a064c4a8807700f6136c280902f0f761e943d684ad094e23dc46e890d081e3c2c340839708ad228608a88a0a0370a94197494f8a1e0f0a49dc417088122860c98951114224ec49784e311ee12b484e493b9142064c4a88ea520fd2286279819312a2423c4a786cd0d82178c30085ff2036228449d87f1063a19c43bd4ea58952427245cc5f90d810dd60c9895111ba0dd436786cd215224ba443c6890cd91e3e1a7838e86eb2374752878f11420c741ba47938c061b023c7c8dd11721b043008401129d0dd646e88b906ea064c4a88887127619c42fa878f11ee13a41b19029214a1e4a3c7c441211a1ef43ac878ea053064c1888950910f237445c819312a201d403c90290d5216c44a788870be20aec13687530fd64222814c8dd11720dd433485f70d82110483688f70fe2252e33984e90ef522e627a903d11ed1e663ed87ee8f273c2c356868912191e3e2fa807500f209ba1bac8b90f2641ec1ba443f8bfe19421bac8b90f26416c21f835b00f601d41ec878f0f321fac398837506d224ec814894b20ae22842fe90aaa0af03ec03b807520ad0dd61ad807500f622e43c9905b07b21e64398843f009e0dc41ba90aaa0af419c1909056a1571b040c989510d9e24bc8129056a0cf066482b505b887e064c4a885e30bde253c783c6cd0d811e4e45c804f06b603ec46e807b00ea23dc783836f207a13a41a483750f260f641ff9067125d1e4e03b807b0f261e3c3d287b71e1610d43c3890d09262464804892e86eb01ec03a85e320da416c1ec436d86da007c1ba50a9880e253a45cc8dd11723a92853c04b20830d241b748b991ba22e447b903d0326254436790410d8142963d48828a083237445c88f7207a01ec03b90410f0e2464274819312a21b3c03a85e306be0f643c987a51e1624342868540a1471b3c3605041917223dc81e867309d21ef43f887bf03262544367807b00f241044a7906b0d82252c2f185fd10520c744505041832625443679040a07b064c4a886bd09b20ffc497903d0f761e941af8f0b121a1a24850c3110d5922e645c84f51d4922e684e891908861054846890d0f7e1a04282883f0d9222e4752c3ff125d22e60c989511d4a0c9c45c509f89b614ca84ec4f1082e110a0c9c1932127205c7c24193832624ec7a590931296426e2f39028a127) (ReplayFast.packedGroup 6 0x30a407d884980be01740ae478b852e0a3c6f646d78166028c166442b830208860518fe880430174031805f186a30a46308221004231140de80e302521c5439b80d107fe07ac0c0818b183e017403180a3002e023c12e86d70856314236bc05d00c6017c61a81bd01c604a4389874d00c2312c14790b88857028c00b8277011d06ae03c81ff0dad0086031805d00420564640402180ba018c0118017004210a4215836f18e5008602e806300be121407d80b100421e2c4248c1f035630f40bf819f02bd06ae02e806301f61e2c4248c1f0146005c048805d00c6017c61a80e3038604a43898f510e3e212460f848501f602d40c0810302da00f4639917318fe12dc641815f01460a0405a80b103561b0429d852090930174031805f186a038c4408c3d03863ed4424488180720174031805f186a038c0308c4b016602c4010817f0302040c384870d0e221bec805812918da02640de831301123114628825d04c23c4c62b478b890a018c02f909d11d6120427e850d1c6623bc24c8900844330a402e806300be30d422582211902113c1d18c830f1631ca424c039030e040a3c5c0fb016a02c48dc8c248d47008c00b84f506dd115663983ab879e307a110cc2900ba018c630822102b23114068805f186a06f429380e300c2312c02983ab03d61cdc38a882320160b8422a43ab80ba018c61480a3002e0eaa22acd0918d90eae0c0818b0122307a110c05d00c6318402f8c3523ce32040ac8c450046005c3c5852f04421a9c35184ad061e478c1b9917f2301088602e80631852318402f8c3523ce32040ac8c450f1614bc1f0845501a206f40718061189624dc1d5835b23c608842008932844321240298361124e16ac496919911020b8411086dc8f17018c02e844b016a02c42918c8287571a5c3c583aaa3cf113c24684911c6624da8f2c06300ba310e62183971889478e031805d23c332148efc39718f5475e1cb8c1c98570e5c62a46438c863b3a614d1d71852018c02e8c2b238231828eec06300c21a342d24c2f80be01741cb8c32985730a461781571855476e6258c49872e31228ecc2e91025475e1d2839f185230bc0318e3902ae3412618c5570af530a66178c2923a60e7c02e8023002e0dbc21e8c30a3ab1b943bb86390d6a0cd2168c2d11fe33fc48e34d0b82b206da614cc2900c6342c8e9c023002e3f02614cc2902ae30ba2c1c60b0b053406305832721d530a6617806300ba309421e8c29073e34028e8c023002e10ec1b751cba39631841d38e38a3970e841cc8c5e985f472c16e8c2e9a1302cc058832e985f018c617839f07523422617c06300ba30bc61651cb80c6472c1cf83a91c85473e1cf839d00ba322a8e6c8351f09472e031805d18c20e7463151c98c021b028e3c0b301460b528e2c4dd2239470e1cf8d9aa3830e5c62f507b8d2e41ec40a51bf990239b61d28e6c86131a4418451bd87523a0a8ddc239110146e684e8524a36f12ac1b74c2f873a30ba8dac7851ed23bcc7b58009025146ce2a885e70ad946c6335866708fd1e2e3c5881e85a302cc05186430b7a180c16845a78a9e15aa2d1c5a70cce168a8d7c0331e8d3a4e01180171d254686267817e994332846aa8187195932860c581831941211642287d4a33b19dc3624f6385d20a547b15195899614827b3c023002e17fc1b84c39865e31ba613c4f91ecd3096011801706dd306627886c0982b305c6138c15030a309260bcc171832061c61c4c178316060c60b4e33a33a46543538e33235e12b405980a300c6018402e8023002e46c46308dc323460dcc2d891a105aa45ea8d8c05d0046005c1cf83971d26317a8d7c6a700c601740118017095a129c48391b10b5e16c48d751b1910202cc051806300ba24cc16a82c318a60e7c6fc51af925a0dcc1bd91ada34631828d5c05d18cd1f3e3d187cf1ec3138c2994005802600147b04e878a463a1a61bc05f00ba30da8c0c92d233246028cace331d0e467405a80b1094e148a719d19d016a02cc0588311232a0cbc4568327094e148c71951a983c605728d3c5ff0af546962fa856e9857018c615839f074a3412615c06300ba30b41cb8c2aa3470e7c1d28e388ec31d848d088809d0f018c02e8e87073e323a644c06300ba32241cf8e80a34316c443b84071115467e206842ca33b017c02e831102ca058c08a8ed6a3371a2c1869182a30b0b0c19e47618b5a16c43b0919b080e22f4111894ca01f0d0480747618b5a4612163c761058d466e459822312594666459892d044622028cbc2391bfd3a3e74385811d1d4656030805f0d160c1a8c9c3271e5a464619a918f8eee21028c6c4f302ee06c28c5c4f906dd462613982cca30f08541665185915a088c46d518380c2017c183518180c601841bd8dd6a2ff018c030917d8aae16928bdc06300ba318411c8df88f071bc43c2839f0f051b56144882c84531b54114517986820e641bf517787ee0e3a8bac0a9014e18c28b9c349078145c614680c51ed545be02b81cb0e0945b620f864f86ae19b2115c28f0455192e32586bb0c9d45ae06a8ed087630ec430c5169a08a1a728b3c66d22cb0fcc2e883570785458e3bd87f10b8145863f887bca2bf205c3ec856aa2bb10548adc6910cd9456620c8370a2af13dc2a350c183a643028aac5e50a02455432f865b0fdb1fb42e051558a02))) (q (q (ReplayFast.packedGroup 6 0x102c20b84bf122530be0bb8712985708041184c299d6209b2612cf4b17fb200431c49338bea419a14ec29d046d1bf637e8001001a1522496c2010469249e2f6856a920f1bac03449019fb6059a114c3f3054e17543154005800a08a2115c1ff045523be1b290d8916717bc2f485f317d1220627a844290db037c2a148618d221a3c1c8485b873e040242bc60b0c122d5a422c31b04e63c0a403c845100e322a422c39f2379210e3488473060d208e1b28b909007200c31c47e3875214c4204476193060d944bd474b8406086a389c41709a11c363368ed90e13158c01746f38cee41ea373c59322ed1b6e2ea83c28c87081c788462987e24652313c6cd0aab0c44355453f859a180416a445b89ee115e36891c88857077419744138c4e02ec31442ef8c161b1c41d87670fce0bbc33085848807153c871860b0fc50ed6333866b04120a7411943798be615aa1aec6790a9e457c34c40e78be63ae2007c00f073e039c007835d23a630da1aec39f185d0d1626e840f08590bae40b84dd081e089a168c6a70b79072619391cc81cf039c0118017039246dc0e480e705a2128461242d38dc61a72168c00f01ce02d40588023002e0ffc483837b08a624b42008371126616ac7434275899605fa0d5c1bd019e1c02073c00f01ce0b4402e827518560a240e481ab02b2479406781bd1852028c00b839707fe0ccc63582d303d606040c5809123ad0b9e122875121ed0b4e0de80e300ba014c169807900ee313c1898c3a85a71cdc39987150faa0de40944275a38e003c02e80e7185206ac0e491e30c7e0b4c1f582d102b247940de80e3002e0b9c06882eb00f201d4627827518390bae14b80b30162017402986dd05c20ba41978c6a85cf0e5c00742d3872e31f2168c06100ba3122113c7a308590726007839f001e0e740e44221a0d21dc20e4cc2901f6017c02e815f001e30a402e91cf072e0f7c63b822703921a8c16982e70442038c02e8053024e1b74389807500023d441688c2285cf017405980d318b2190c7f8422180ba003c1cb8c7703921a8c61480fb016a02c40e5822119110b4e02e8061189a02cc05882e105d230e20e4c0b100ba30a4071800f07be072463780b30db606ac1ff830b1165089e030805d189a02cc144829718b23e8c64641c980ba02c405181fb044e01846268053052a0ba40e484030db9089e03a80771846067c61f4221984a427483e852483570174073800f072e317c8e991aa82070c8c8e640e7873e003a010c05f02c500560e584530251003e0318021002a468c03180151c8e30a402f8063002a34bc0718021006a003c3848226801f0054010805f00c634bc00781ab019a040c29c8e4503960f8429f853d044237e407386c08443018c0308dc300a608e414488448207008400a80631852017c69780cd00c2370c02982d31c8a072c1f081031bf208841448fc5108a1baa081c0151852017c0318d2f01c6003c0d582d31c8a072c0308dc3016602c405180e703f606040818129024e112c17082e708761b0432282d485cf008c00b83730ec212c2081c021002a018c614803500be34bc07187131ea2040c2148e9285a70054031800f00be34bc0d5848500c2370c27e8e3307fe24dc16982e706460ba418088b285cf078c19d8f8b0d390b4e0108063002a0ffc03091bb1b8506ae614805f002a017407d8162802b06ac00a82d300410b460518023002e02441b7818105a10b4e03191d32379089e7498429020906ae0ac800e802b003c010806302b200520aec2bf063a0cf2080c3a51ce1039e05980a30046005c7b382d30c060dc200ac3a91cd9003e0108c2900c6003c0738d7b002a09f40518017012500560318cad00be345c07180350166028c166825d04e635c403080631ada07fc147807500a6008c00b82450e9e00541ae8da91f82366a073cc2900c6017c0078d1701c601846b680211f8a0a24375874b0e22402c6c980e7020232b46508313217635c2080cc290042003c21580e780c6017c68b80e300c204046b6400f9852008401a806300c2017c0d5815d05ce026c0de81bf1a5e346c69283a507520ffc7e282391a7e35246a586eb0dda1a9c7ae8f51184a10a4081800f01ce089c37384ab126d0b9e0108c29019200d4031806100be0e941ff81eb0e6e1bbc38682eb1f8a346c6e982e71bad0bae031805f1c16386469282e79d26038c168c42902050886031806122f6370a0aec88107fe00841d483a502ba06ac61480c9006a088407181bd1ea50886031805f0046005c69f8d491a961a9c8c582d082bb06ac61480fb00be01740ae815f090a210c0108c29019200d402983a510c2149c25584a5095e115c42b885b10da07041f0840d0cf607ac34b87370e66205437787150faa1eac033845b1046087c03180611ba6375c8e886a705a106ae614818b0302018c051805f002e06ac0488c9883570604614818b00c6028c03080170356024465a41ab837a30a4071818100420e9447783a90316032401a806300a608845fe8ccd19b6337c66e86a723a20b4466289011f8a08e440986f30dd61bb417582e719ae1c44189881b197601e47a481ab0faa104c1da8555068924060318289052a0a3c70283131bcd23be0c080630146005c0488ca088af121425584a5095e215c42d886d081a19ec22b87af20b921861ff88609103) (ReplayFast.packedGroup 6 0x154c30890a921d54af695e85eb0bca2b2a96dc5e90bee2b2296cc5ad0d5d4b5e2fb8aa8a32346443634f8b8766137c7c5877b1022090c3f88ea7062a0c8c96252d58a0a4672969d0cd1f094b462d285a1259f0fdc1c652cd83c20c5a965c4db10221edc3bd87f10a0232248a581690cbe196c2e38f75252f090c94b46f38a06123c37952c98a0a1b12963c4df15f547a620891e884db1d5c3b88335067a0c8c0f18315036e090c042826ca58b18242e092c38cb21b1a960c49922551f3e24387cea57f0c8c76152bd97ea17c456452bb89c6136c5bb4ac78bde17dc56352b986920f1a8ccc41523314ade95b85f10bda2aea95bcbe90bea2b1a047c047011d4ad62808f74a567139c26d89cc94930ae45244f1189ce3c42958c48f09322cca957c9dd0bea261a956c2b91f2d478e28091e2a5570c9c7bc5199893e4662954c4df09ca2f12953c32716054a9634785630cd94a8e5e684db17b54a86282850117514a6633586692531492692480ef06354a7e18d8317054a096a94ecb0509b62bf294dc4df17794a6611685a8a52f0c8c18c52958a0a2e8a949c49117454a461ad8446a51f0d6c86e528d9d6e1a5a917d22f17b940860439020a51717fc2ab85ab0af54a26346866ca50f179c2f58982a50b0cac18a528389da13944ec5281a4422f7293fc337231e3cb293ec3270d36409c40a85291d4e3cb293cc4e524f149ee276896aa4f313b44e947e78fde1f9c2c2527789e2105c028804d088d49d628087bb10763224939cf3b24e305a482a526f864e3b0a936c2b91d8549ae26f8b74a4d318449108f4d21d548962ff9224a4cf1a2c33646e38dc61a6229fc53f0c9549961978314a1bb179c86e90d8a4c748847a69258a4c317d43fb5135a1b21f7e89a87dea4bf08c42d45233a4661b1292ec4dd09c62f0292dc365220d4966308867f0d89495e2079106a4ab0d9484a5253892a494633b924f863a40c2926c31d105145b6348916ca49712545825249863647dc0bf524782d20c6a922c7db20cd490e1218f4ea077078c81d52418a9e19e475c470b8e16194291fd19123713e967d28650a47b1a3c1834fc3894e3f0a88bc6890d9a445a7b0c5031ec148ee266866ca20f19cc88352398b5e1aaa91bd08f0d8d48d61918314a2a30f648a8856aa467181c32352318cf21a62917c5e9244d48b6303864ca457012404b5229881a10ba327c3550c9d489e3bd87f12441489636685b10c8d488e2458495174548862a986110b81487e3ed88eea43b17cc2fb8abaa4373ac41375219810e20a490bc79707b1485600788aca42713a427684e5136948460248090a41f13b44de520d83d220da905c327066d4826398877703d20c7c18d831502d20c8c8108339010a0abc14152079d6e1a72894d095225148161918334a40707a47d0520187e619328ffc42502fa134262cc5f306b91f3e28187cf18b147f6346859ea187140c86151fb869e0fbc1e14e5b9cba0e5c72d51f9864e2b828fbc32d062947d62a885e723e73b9c2b651638aa2179c8b151f1827612028f7c6870b5147b634685a8a3d72f042478b9ea3d3141425c51e78d0214147ba51e581720cba8f1c5031735475e33b901ca3a71fbc3ed90d8a3a312642488ba6a39f003c4745027864e409a8e3c00f11bd35b633d8d6c844f089c3b751bd82d206ca7d0cfa10d2d3d3e2f38f4ea37705a43c351b98d060c9c36351b78cfa1a620f6c1ed017946ae3468478a3331a2423c50838f521f7a61ecc3d0caa195c2e39161097d30f640890830f6e30f21abc357069215ea8cad0691075462e24a8497169146060eb80f302fd45ee40b8698a2e305a418b51558b5a155c8aa4c318b5a30c28b5c67f0c161b128afc32d06094556343859ea27318243088b5896c714042818b62a1ef123c24c8b1aa1e3103c8a54f17881e452c33b8f16a1cf00bc85dc4210cd93c6620787871e3210b285cc777066942262828ba4a0f72f7c2808bd2a0cb439c63147cd8f6e1f3282ec6d10a8d3c5e78b8698a0b7125421a503d920205927c1c5570d0e3e0a41ac8350d2d17262a986110b913d867bc903d1ec1215e42b8b5ca09f41ac30490498fe220f4363502f83d2409e822869aa017182c8754ff18bda1ae27f4c5511ecd1e663cc856c9fb717945f64fc5892612545aa4fb58cee3e227d1c493092a2d7a7c5d06b0bca41227b3c6771d713d763d18f4b085a197c2e34f53854e192a429c00f10a53d46813906a9e93003c4624e058ce23812788c1e903293a4e15386489d0f124c24a8487166d39b60e781fa9c0b179c2a890829b272fd42f68bea9ae30a9c3164d6d891e40c26a4c0511f811be606186f88fc703343f146db87e61b6a2c1c67f0b051e0e06687829a3701d48b846df819a1b7a684c0df03f523be2f388ee99af18248aa4cb58bca4222497c1f5125d32360ea90f0898310442604c8989b640ba38cc0d10e3120960198824985f13c4617462983b618a2640c1db04e931f62f390d898bf0c9c7964c5989c6416a628c4f3209d313e2fd9064876b163c1da4c4d8d9e44e2624c1151f1d30ee01f916a8b9f173c13d8c3b1892024a625c3c50786105c1a484469893007400f825b01760f0a61fc5530b8d00162c08004987b197c25f4c3b814e02a412d802d078530e661c889f0bf6229261cc6030bfa24fa61bc07700f6)) (q (ReplayFast.packedGroup 6 0xc9c62f91b91016184c76191e70a12185416c82db05720af436a870105d94cde79591d3156e0c7490f8177062e0c6c1918243149a0ae499b8334a69f1d543b752f5883e1584944425f8c12097a8e9cf2b243e31248e952e1883e42d290fc5f50bce2b228e9d3471e5648bc8e98aad14e20c9c970910ea3a73cac9a3922f09c619c48e98b17160648cc3df92f4a3a7138c338921f064e474a90fc4e30ce20c7490f534d8ce20c748fa510f89c614048878f811e594d1e7958b8515260c749a48671245e2dec26d85010fee20e462f8c4915d91b8e15f86e284bf17d4338825f23e9474e18e8ec30572296a12fc25f268e2002173d1d325dd07fe0ff828705cd2a1e543831d1d860ae4511534b8ce2487a9a4c5f50bce2a3a75bc6971d6e44829a3c7d92241496692c8c7ca107420c4775137a26e1ffa91fc3270c1248fa3e3c09f0f8e142a401c5e70586200c89050c98d02104428290c90d914d161d991e8a5e700a4979534382d206c282bd0570d914d069778f4d0d9548e6366868b061a48e2778c31d1de2451a95bc04d1f651e66161863884bf154431c825f0f324bba55ed2b70bca17ac2f38abc8e1b05cc03f81230e1a111a54ac5011529412682492ef8aa2170a370c6110dc143ee87d929ea1b313cc0bb905109aa4b349774ee79dce436299fc26f0fc31d743f0533d857e30a299dc4e309b62dca2c2c2230b094cde3b7875504d54cd61f8851ca6170c7455252df863a3b0a96bc787248745842e0521fa43e1b623d3c3b306ca0d1478c87a702d21fc4921831aa5833b641b850f786ca43da940c5e92439089e2068226a4b31edc3eb43959ffa0e52928c67123e9493e841856ea49b02a429152338bd64932012c025245f05dc78151dd8ce6138c895501f8cf6407a8e3c2b923771ae4761875d23170c8c846826aa1f30ae474850a9864e1da280ec83924653e8e31c880124b21ffa7c5c2bb0c713c5e20f866c9d1318249694e87876649d266bc3ad23750bae28084e30cee125480e87bb107649cc88740259e56009487c931319ae4c341758b8515122e045b8866f063a0ecc7c5881117061edc3f590a91e062dfc0b481730b5647742608b6485d7335c98690f926263cac74382eb17be2d24559918b06be4c2a743c67316722a8c78b8bc485d7335c98690f926263cac7438e890ce60d7c7d1849705d61a727d1c3b3156e0c747c5922f0b562f82744d0f91e564c4c66b8e87261a0094781816902e63a2278bc677092e493a744c3b306be4c5c78c87bd092e12343f891dd25013a1e339930d14f20c744088f030f6e05a498b4cd7a1f24c4c7958e871d124c6496f8cd7151e2c949608b9499af471c1d9850119ae498c78b84990d3a206493a4f17972216ac5cb4e89a1f24c4c79586731d123e8c78b8bd325ae49445544f179f464cd440b869d07fe2d7a744d0f926263cac7448e871e560ffc78b53358f724bd688792e182d23c0a965c31d1abd3c5e28083b30bd24cd478b92630b562d6a743d0f926263cac743931925be4b2c1ff8b24a5bf2dec58e8a870cde12647c38c4915c14b2e1ff91c6a58319bc96051c794e62ca41d9831d0cde4b2a743d0f91e563c0c0b4931325be17fc7438fa3238e0ffc59f51c7881e471c3d087b7221d471e10c8025085a0d6c2bd91c725e93a1e79590f926263a1c744d2d707fe3a2292ccf4b24a73a9c96e4e898ce62d0c9298a769d0f43e47958f0302e64b7c0b480250bfe4c4c280910f0f7e20fc92c83ff0a020ecc970855723ba453c743851b09623a22970cf1716b54b7e97092dea5830c7496052e1a66e4b828eec5570d1a47743369339883e3b0299bc3ff07664cd666b8f1716c14cce18682dea6631edc25d52fb804a00bc97d80b324c948ce340850324654cbe16189f2a65b012c0da532b8c1246e2994c30f0d5d4c9e18d901b062d4c9633f8b30a6470afc31c53218572464a98fc4131c053ec63fb8fb0a63b0fc41e14f0b86be3c2a87fc20325d142a687f86110aa642a2989c4e92625495e1af9256a0bf417c1a2531b86be0d1298cc5f70bd22a3a74dc1b11d3606d2184c13306114c5e2078eaea62b0074016836ea627139426f8b70a623155c859530f89ca2c7a96bc5e925ad443e207910ea61b17a42fb8ab2a5eb15742ad92f4a6170c7492b5309857609aa177c68305dd4c1e586849315b94c1627184dd17894c0e15c8334a6032f142078b84a5ff2b8c24b8ad2a5df0fc429150f7881a441a246d2ef1d0e43dc246505b89c6416a78cc4dd1e313a366d8852f1d194bbe98092ff25dd4bee97d92f4a6032d945c28491163d4bfe245849716594bde1c685a2804b01fc012929ea5df2d342448ba8891b2dbc2468b28a1f33cac97b92ff06d60da427c812305be400410892ef25ea078c007815911be234c47488cf09ca41f41d990f911954bfe27c8417185e05dc26a92e587e24b9297bc4f902460b7c22484472002106420d821925ed4bf61d992caa5f702cc12d52f983a606c297bcec102b2028c04981b6863301fc0408318a5eb00bc979c173253d4bc6054851ca5df40040db81b1220205cc051802e9b2f14ac2988d96a5db36542978e62a00301fc80052eb83e606dc06a815ea5d30a6c12d52e790221edc75752e586920f0a971c3b319ad2b1e2f48ac6a5c310141ff8b40a5bf10141ff8b5ca5bb) (q (ReplayFast.packedGroup 6 0x4dbe086802ea6db29e424a8a72a6d719bc895536995062adc2498a929c13077c0b24db5956e14045564c719c1231c411c8dd09aa7323c6a98db51c52204c6ef5367801e21da9b2c2ab04654d4e2818ba096c72d8c9a9536398ce38049b0c2391b954d7e34890baa6bb38a473383331b694d6e5028501140d4d6627c8e99005e043c22146cb8d9643ac5e7850117b93cf63488f3ca60f4c1c57653578cfe2c529aace311bfa0ccc6c4535396ca14145b853518d2619b29a5cadd07fe2c329a4c0f10cd92be633b8af8a68f16b434385a483e7075429141ed83e607b299dca1f145a122451c533789e6133a998c2231e194c86280930587fe2d0a980ca4d04462f7297ec08b03654bee1618876a5e7109426852e7a32a467295dc31b062a05c441952b5864e3aa2951c3310ed14a3e9478448a53b1824854529ba536125c2458b32a5372c942488b6aa4e71a342d04d3fa15e057a619cc33073e34fa932d0af0361496e0078892a4b305dc26a494f804a105c0bb929f005a253a917d2591d5d487633f8bb4929f13dc617894f09a942e605380a5065d417e1a383908f4f15442e0461389be4322136c26d1892048c781817702e24bcc0128f2109ee184c440844920be106402887a6a0bf00940fa85428f4f149497d80bb04064992309c4ab004909b613687a70c26487485c867706ca48bc82f8aa8a17319c418e84e92255184e3389349151e0c7485c81770c2644aa85cca8f063a19dc18b83230d2e28a441082b921711e9e136867723f1184e26f8b768a2f0c9c19a426d804a09b49408517240e496c3d38ac917a6103c9038f670c251e9e92d826d0a2e00949038f67004a481c94087a7150e4d2a92dc26d0a2e00949408a93172a481c7b38671063a2ca41b08ee6a40f14346284517804a13dc36784a303ea152a15ec609100509b69408f2b057a48bc7b3851704da1e9c3098ac88a2f2a1c28b42bd8ce22dbc549831d245e3d9c15e8b7aa2c34cc440847e18fc209c287bc02520631b448184af98d021a0c57c503189ee1b0280fc0a90a493d9e26f84e916f5184e5ca831d24b5145e87b8ba084db103c2088b6e804b009413686131ada145c6b6826d004a184c756c4e916f9145e28b929a857b141415e4d6d84da00943098bd9155e17ac7958bdb0cde31245828a4518970c7415c926e95334584757461384da00943098a9918962f247958beb1e0605a480f8f251759312e27c841702ee30bc26a83f10246312a54cc0251e5609b43098beb171248bc1758bc88c272a643098f2504da0094917933a8c27184c7928a988c27481c1368025245e3ab42f58c491ada184c9514ead95160bac55246138cfa19bc8188495064e184a54ccc49153135b6985831d05d62a2a54cd20704da00949178a990d6e4a7426d8f6717352a66917920704da0094781816924e635b42f58a6915322a9419390c89adb35b45cd8ead15e54aa628190faa5472b941758afc9adb19bc6b65273a616407c18e8a98a40f09b479580251e0605dc9518bcd02d22afc2f5831d1d5a41c66248b129d5b14043418c5f064e20e47ba87b90cae3ab27b3c48f24f9312e27c8c4a9493137c97347098d1a19b430ac5610e110af6208882923ce1efc1919171097509b630a82bd0cee41c47b38ab31e0605dc5e081230bea13e418e826d090a11241ad84df1dd109b618e812309f21a5c40c8a4904d9145e28b880aa1fb4a9401750718c2a3d9c55985f517020af4338831d240e122c5d38f7b21fa4974838520795660c745c0912b245e49727b3c5510bce3d9c15e50fd82ee107428c8317253e0c6c17b90fca3d7137420791d38a0a43ea7bec67d23e91c36016821a857b18547958bdf243e0af4781870d02ee2f140b492a923a524de7be84588e1b048c27c8551126e1054223835b00a215ac3eb8ea70fd64b745ee868d0e19474e15e84f902463cac5ef8ab7243e4a848e951d7881e43ee40b88150f723a9c93984ba9f0f1e8c80e48358cee20d257fd2070ad9298e7bc91d7107528d62478495150914660bb851918a1145e0bb8517253d146628c93269017105c86c4615946a0af44058614946b43ec781816915fe407c2808c491e4a28d40e48a62946b19dc7c38a3515ee477618e93209f0f17d48704affa1f63c0c0bb867118923c948ee8aa915fe47ac2fa831d24fa3e1a8fcc5e71d6d407e247901ea3bb3c948ee91f58bce43828eec67b0cfa2bba890cc7d07661f5c3db84bca1f744842808f2b21f62b2452d831d0572464c6248b16a1f7136c795921f1e0605a433885510ada47d43eb87b721f5474e338831d24661b643df87db097631f42059290a243048c78181771e562a1c5e98aad243e13e452182b904da1f6c89050fb9f323c9418e8aa0950f0c74556480b892a48bc175880b155217d418e91dc9017179c24a86d58cee3ada30ad22f26920af433b866f0c2a2ddc54792bb0a020c747ba832718922ba230ad3491fd20af2309c6770cde4ad433791f9150d0af615e8f2b004a2f6c5c6867317d62afc2f584e3063a1fdc40888390fd64b745f3861325fa2f32309c177062e0c8c7bc8baf083a1a3487d451782ee00b42798c51083a145c1e184d4857b3cac8e98bdf0aa22adc90f93470ce20c7499b9305178a4c043fb881110721fac96e82bd18922c3215ec31d0fee20e43b289390d06) (ReplayFast.packedGroup 6 0x15642ff81a10d8218f42ed80810d3a20843bb81a704b208646c88d0b1b2e4aec0bb802f062e0c8c9b94d97989e49f46c88257189e1e3c04085591d820eec1aa866d1b32365c62486929b2f156499c8d969b33148431492cc9b2f1204215914d05ba050c0db4d0b822a342c7bd4d9182e604340da4d7f821a05d40da45a38b4649cc7714d6d82ea4bca69dd27325ed32ae05d93928c830a6c15085da865315642ff86c10c8a190417cd14f189d068619481a105f10ca61948f7a90270c8c3b4432998920ca2365c0510af50ca635e832909b213dc6b6878d09f213cc0d38115035e01fc0b886ca8f1b17fc2d5912c8d974e4429085ff0c9a181c30f832f0f1a02f4070806502b6204c457936726d21b2c6cb831d10821ddc73148afa1524bfa409c81326ce4bb486d48138d3a4b9c3b4881d1b6a1d1c193935b057209023c6d1cf001e1da419388ac8dfb02dc7ac43b7a2ea3faa194c329053e4df4166432989e6136427b8d6d09f2069c18a808104060a6c16680a301524e54624831702e600bc762833f1e860c5414d82cd017e01c42ac85bf055e17fc4098c4f0c0e186c31f90810af619b41ad83470cea1a4c2258329090a201c74683271b2e1da45a643298dfa0ca49b390db1b3214bc73343298d2e4b9c754881707ce1e8c194832724ad0ca675481cd00f614041db878d256a0ca445787068dfb39f48018e8b1cc2321c6ec805b039a0e7c37e4813862e05a418a82430ab20eb41a483550cda19d44098cab26ce4da46cb831d170a4e245e24caba5fe1a6493a881710421ee43bb938b063a145a409c31702d2204c9b38f191a764c1418e850123264d2a409c697102a3a9c6bf881319560f3c6c84d7f902a3a9c18b8169271a204e4098d7e8dfb0a5437e4d7f9afe36d462f538da39a14bc9c653958ab217fc00f8051078215ec31f8c4ea72702a416653918bfe18749008c4ea71f0f3c73a4ba197420ecc5dc527d804602d41e04f19970a2f1493e8f18a70b0d240175381944a088c5bf52759f0a125424c881924ea2c72954c0e3025149f65c2835f16990f9e1f39002a4af2b8c1a28afa9a530d541e041a780fa17fc69481a709f2048c22384490816105420b8419083612148188ec1042a312400791cf24b622b434e88cb11a6233c18e927d2551436e55b831d24ad069e86d8215034d436e0cf82f9a70a0c5a0d3c5ff1a5240c401285590422436c17c848d090a086461d807d2702473c9b49339063a04540af8519260e04c40968327264e00bc0d3841f0d8219b431e84750bb60c4c1218d97149a2e145e282b9271319cc75a53818bfe34a481880250ab2436c17c848d090a086461d807d1f0a19dc40b88150f721d8c04980a3014a02a499c90b90a324c9c989852102d2069c0d186c10c7a313c0af83ad024a4bfc19382f11b2e198c25f8b71092e2ce297fd2ff09323a3299cd33922b5436e2ff90310af608542ac802485f308542ff90311a524a2c0128559270205a40bb8173034e067c0d186c10c8a18f42ed8c4f0486441418983ad0c520be40428c4926ce34ec18e925727121dbc41c90db0a5e4d5a9c4c31d0eaa1ee41348c890572290a92bd313169a2e145e285f724ad4d9e193934a85f3009462783ad05be156403e80850d3a205c3aa93671d820d5434e88210eee206461d82f9271247349c69275271e0ffc53b538f8a5e436a9c6d3130d3a205c3dc881327172a8c3c38a88902719bc4095389a62619bc1938d7f10270c742fb912a85f319b417c8812a6cf496c9b39387863a4dda9c2c1d318924c9a99cd35f26714e0e1ff8a829cc7398c55b5381862e0864049937d989242e29b9d25b26ce4dc618e9302a6af1b247969356a6bb318c6fe82391b8d4cde0ef815ea03f029480f521d8c0e176a843c6812439373e21380f105bd36ce0998f3d210e36be15482329b2b0ab43184d3b952629c455b910f155931be24284810919204e1709371102636bc3618db29027373c7038c6f1b2a204c69d52bb877e313a731d303149936be6d78e630666388a7b1c4f31ec545367188e4d0d8639427b1c42502ea3d8c7cfd31d09a93d8e279933709a20f0c0ba8eec9b6736cc71383330ed1387e2c0900e9aa748041e24d299a520da427c85ff2062012c03e8215004a44042ac80a3014a02a470f83c10bbe09640918ec11d32354c9ac4e1f89f205dc20b84d1264e45742914d5382e603e40a281b09a5317fc81890a71a52354c13b80250c36313a6a9c5ab0bfe429c818804b1faa009413e836f21024df485a92ba9a53429c2ff9031042a00942ac8c4f0c3a187c2ef85771f3e1af47bd8f8d00960b741b79105214e0094627860700960d6c61d834706963b648808e9b24b2029405f80d70626148469488071aa61a4c24081251c3e3a348dc83271076365c3b38a1505da088c5a34e8d959a2b4c24a8adc9c3f3a347128a15057229e26a9c80705c2453417c848d1aa63a0c7468d5108a62cb2694c48509624dc40a5844b18764d74694935b23724ad441c87a326e534a66388db5057234a26dacdb5064e35fe5338a6105d62992694cd7f1c32387c6948dbd00b60f9403d8f62a6ff287c1ff8a4ca6f74dec760537d8b56192a7cfc6510e163e7a9bdc10d05bd4de62fb8270a6ef0ae41345375857208ea07ac30701ea19b29b9ca43068a28b29b8c3090961))))) (q (q (q (ReplayFast.packedGroup 6 0x104425d48dd8d162372648cca11921502618886b0a26302bc0568083010244c2a03c18503d5501621e8372a807182497f54018c023c1a9ffc5e909da1fda946d28d18f94ff62ac802b04a640e47ea831b07e605f41e053fb89ca137c5e053f98102020c7ea53f781b20242959d2b313ae13845e053f585be01349f043b5a20a0ed42ed53f38642139c3fb53f18bda18e286fc5ed21bd4fbe2a78eca8f0703343c153ed864e4faa773c5e71dcd4fae33e90449f8b2e347e28bdaa7cf125c9f353e9968a3f1459053e789322df29f2cc3b02bd0e2e1c58480a4e716f49394f6f86ea3dbc8d953e38bfa157c2ed53e184a6096410d45858d0a16129efc57b00a208443368ed9084a00ba47bc30d11ed4f766e58d3505d238d21e4c355098e0f2284ad349005d414e84a9052a7b7093c18d4fc9803a3f229ecc047012d4f5e18e8334a7ab0854167535fa6be00ba9e9c35f09d217cc89452cd83b64b329e8c41d1a514f3e02a805700b630d29e6c501233924de34089370d914f2e20686811ef2140c2438936a79312ac22453c78e6e07aa85dc4ef09ee05fa01fc03f21754f1637f84f5093a013c22053c38822447a9e0c6090b8548ee91d831aa58b0fe4316463d8abe18f285fc4f9088d3dc630d901285f7080417d90be800b0fac0024653818201aa2e0c5e50ca61fc42e092c50caa3dc2329c83d0ef6194c36353bfa372463c8a34ceb8ce613ac3fb4c91992233bc0c28cea8c5b0ab4316512189be44829dec0e902514eee074816ca7730fc42659172a76f0fc48b953b5896605fa9d9c03300d14ec62f885ed14f54ebe33e867b159d4eb627a8bd6970f006c5c34bd78956152a5c3c02b06e120b66e182e91c5d0a8e367854a840f081c151823087032f5c5c3849517cd004e02682de8017002c1c0800d002620b28eac3d104e13b26305900b058620f48ea884085430a847d68ec8a70717ec9c153ab855608da84fc13302c90b1e06582c700d513fe27f909ea7530c8c18144a38d9e128a531c48f14c54e9e9d3802ea723463c8dc48dd861a23720d3c30b034e4e429d3c10905bd4e9609182dea74713cc78353a187e20f02905c31f24154e7e091909ca73b157c2d0539ba40218742ec53998646087418153978fd220f29cac3bf099d438e871900a92170854485512b8cde13b418f912aa72701446da5391861636ca987c48b261e1a729c6c5f317d54e2e12b824d00494e260d1817ea2f30fa48bc538581ca06ec0b64d718baa35c29c1c5590bb51c4e2788712a6fb157c81c5373875a17629b3c50311954d6e030805f0cce0c1a9abcc470b0231829a9c6790a9e039a9a5c4530a914d1e191902ca643179c3ec9066a61f205c3d1919ea60f0c5412192a8a3071a3c8c153058aae018c0309346a1c720e43ec90e2a5ff0aec2f892d2a07317f481c52f79f0a205c977c7d92365234e00788d29e230c7c78844038cfe100a251c68909450f9e27e83e68c7b17e431e47a78bce1e9a92cc4f324b14aa62f392ee925f1b3c4974d6d89e635b249dc4f112753a8e3458ea2875f01ec1d746dd80ae1b728dac05723693bce0de92a88f070e9401b80688a931e0c1cf8ef3103600440018548a4c319c493052f38ce21fda976c4df0db1128e25186a8a4fb1f642b7527585863b0a785c4e91e15495e027836ea43b12ac4405045a08a1a628fec1e909ce14ca7d2cfa50c8d45fe2f485ef17e945362808f2ca25b0e2c31091fca1b700bc08381730842191285dc0d50125421e2ad83690af5400633b90869e87103c2194f3989fa151278cc4e9261d3c5e97f9306834308540d04ec5a5424d4c5e24e8d83a606ba745c02f02e60c5a6bfc41f06b1191609680f88b4b1a4478b42f9862e074c99341a784023cf20d0c1a105f212140d3928b0b5601442d282110246110c800866922fe3a622d2c1a705f21914246868d0bfe084494580510aae16ac1b79081071247f42d28623216a08c20d3c2f9090a06842ff81a7024641f48188d7f239e003c469848f119522be7a4800f092a234a0d3c2f90342069c2ff88af20624da408a8c49036e4c1c0f18327228e1db47539357237213f43038e8118de1e3c62780249d03050c16f48af8bfe40c417c81a1034e00947c288151d4e12342ac88af083a456c97f8c5f09fa4142457cf8510421ddc40b87b9022a31240da81b725fe22bc0b481e30c0e451c62783ad24ea4e2a733c61f0c821932730ced102bd388e08b914485f30be4322c5ff20610be617c81a1034e048c0db86451aff068409190011afe342c0d381b706d608449bd815926b136661c78521090535fe685844708363b02685c3690832111a322c1e324b6473c007831d204e3124456463d8c36176a194c68d21750be601282f9239e0ca21ddc24324390ca60d081a71b220864194928b0c3608446da8c4e8653398c0d381a11cc2342c10c8d910bfe1b042ac8ec1065215ec322863d1afe313c3c783bb21b636649908e751c463a0415c8397143d398e03f808106350ca6194836f06920d2c62792590c7a436c71282b907fe287a730d383156d365e27484e517090be601285ff0ab2365c2d5861b05f136d604193849b2f06840d38d970bfe15642bd82191b6a3f546278081054e181c30e8ea906460dbc18b802302e202f46ecc1151e7136d62ac914e9aff35fc95d8ec09b2f) (ReplayFast.packedGroup 6 0x10c0b15219805e04247c751eb89da17bc36c51d386163cf28bdc5572671451e27589a2a1f72b2c2028ab6977f2e742818bbea0eb076c99a4ddd8cd20c1266bd3650bb51f9e91085530fcd2e661d98cb509792c2e03094209463128483e47ab864217dc90c4599864217dc04384ed24350b9633482e50b3219a434682e50f562c2c51890d90d0e1a7440b87d919ae2ef45cc8b3899af17d4a1a4b99834210045e14b718c0e4e0a518c59914612d9620891d296171eac334868d21b20b9427c8123088642fc242835b0d3a205c3ec8b0b15460854a188bbd18fa2f02585c4f90cd2048c221848514631a74482c4110a0a137c87d47ab8cd21a3486c82e509f22c2c2be8b990246110c85f848506b61a7440b87d90f562a5c10a9431174631f45d347ab890a1a744108777102a3a9c484890504ba00942df8c5f23720c748a3851707da142414680cf057e0ec22ccc4851e450b96346866921b228c4172868d0b322df49118b650d39166610a868d16161eac2cc8a3109d2199c987835b0af617ec01247aba8722a222cccb0b14621eac2cc868d0cd243645b845998d1a12cc28d85988f571a34343848c8b333e1440a87ab0b321a3434386750962335a5b8cf85102e1e8c5188b711e162ce266bc4110a0a20d422c82e91bb92d965be91eb177928c634682e5174628c45b28215152d2d9658583270cea0c749818b63a0ea1dc2172c67522f61a345858b6516c61ee43ec943b05ca2a5c5cc8cd711de2e9a66bc66704a6509c66b831a85cb50ec245840d0d3a0b94551850528790b962458b0b0cea50c4172850523f22f02172c48b0d3a20543d5840d0cde19d441a845905ca20342a8925d21f62f02a1dc68d287550f626e90fa96c750ec5b181c8a87719a486c543996c647745124b658d1a50e45b284e9285550e67c288210eee1e8c5859433144a50de1939370a86b19a409190bf285f0d6c2b74b0b8d1e2c2c5828f85102e1e8c3468af1285e2b8ca19c48b085950be334942f06b6309aa17c68f16162c147c288170fb250baa18d37d04a6181c18a83231d5150be2f9856ea85b094c31e4b0b8d1e1a1c0d08b0b08022b4a216c40d06ca13a4216542b863a4982a14c01b021a3a6aa13c5fd04a6177aa12c2f7065d4e260779388a82f033ca0b54238d7a06da746c1d91d193fd60688ff4a697104c31783f30bbd130e064934a8463029c1184233898605fa104c2090465508610090b6a82f0a347b54f4187be06f41ce8451282e00347a05417873a06f422894169df30f7c1cb8ef8a83f0aac2ca90f4a83b0d1c37352a587e2132c1e04ecd83823b3294cd2992549506e1f182991ed550660648068a82f46d41bf4fdf872e3f7a7aacf5500d950562cd8232a7bf1c6c3c483829deb3bd409553c788a60e0a9cec1dd0271074606f81d09d9b0f847665367837e0a2c3ea532580f20a447b550b79db242da8efc0a7015218ba869c29b23110f261f883c8a15b034c14b8239073e0012780c4cb1e01164622581288b1716442c54c77872e0e7c63b4fa988ce117c3364f9b87be14c41ce84089f1b038c36e4f87819a0ea42048fa900d13dde343861b27393d0638091b500220dfa14ec29d040e18f278cc31b03b20c52719c1f10a8536a62af91ee9ad317dc1374cdf8bf2190430f864881571b342fc86c10c8e02ac35486890c3a337c27792cd0a49337e36685f901561aa434486470c3a30669668522815717e46b480aa8907063c8a443fb94e613ac4bc40ab8bf2120c7f680ab0d9a191c30d860709fa129c28d8c1907f53216340932487f712142fc86cd1e320fec33f86c510721e8c66f8b1f165a32148cf4cdf8cfe1b1441f87d3107247f466f43fb96460fec1b28b4e9a971a2c7a04cdf99be4e8c4d34cdf9a96337c9d1899e99bf103466f4d4ba746268266fc7a306ca10b2642c36516891c2e18e831f12f1120e2fc86cd0c8e18743858651095e12b42538523014a38cc1b691891fa90fee5a38b311646138c2068f87085902ae96680aa8203076c18b40ab8d9a17e4323861b07f604043288c851a9602ac30e84831b523ddc3448cde9eef1b342fc86470c3a194430d83fb020232142918d698a6a3c1a6a5c6cd0bf2191c30d83fb0202352c1cf91de9a971b342fc86510c8e186c1fd8101190a056c1cb8e40990b201c06e8ed1008a0e5c1ce8e7687f742b485584710d5104062fc86cd0c8e186c30e870b0ca2120c8698807190a040405590e9095e129c88185231bae077c0f081db1a960fec6b44da98952127c2914cdf86da15649ef86c10a6a3dda055c019004e4fe4055837287f703340dc8e5f1b5203a403b829505d23e347cd86dd19be1c541fd8185278d434e2fc86cd0ca20374869900d1ce1434e1d18e8302b6391a719d1650d47453c1b64483801e17e47198483094602d405890a30d4613bc27a8fed0a4a23148698e789c67120c2518e33001e232c28288ce9c67120c2fc84ef1e0d120e4698e3309061a241ff9366890738cc27e88d300c6017c00793670a02120c20e88ce949317a45245289882a4a224a0c5f30bd22502a09c08301023f4a85ec07d00fe42f2a08c40d091610baa07c5ff281b1b4448c491589be139448a540b80fa02047dc5243876617a492184b8a2c713bc36050cf8ce2458a28ec5f1219d02ae05780ab223212a424f851c9943)) (q (ReplayFast.packedGroup 6 0x8c201cc071028e0a64146803919860bec0a48e069987010c100823100e2349c391c1551f1d00e60a3828d053201740218ed1014e43d405082010462529c12e858f0d1e01c4a3e8c3b090a00e43918d2080730a3414c809b00e251f461d82fb027a330c6bb8cf70a6200e40c586f8828f01c467a8d2b028e380a67ac28b19ea33f417d81471c6d33f60218ed1014e43d402e80a1040208c4a53858f0d1e51f461d8d3d0e471c8c3368161212a34a41a58c9a99eb05240ad8d3699e7347468f81470292394265fccbf05260a346b78cb91bd21bdc0aa8cf2997f33f41438df3197e35cc0aa86f719e933f67138cc91b02055437b8cfc9a3f01c468e8d1e9bdb010c76880a721ea0804118857d00e237b468e8de31a3f347c1438d2a9bc7010c10094b504613476038829905260a3468e82fb1bc537b604e809b05c21144095871b0f120e741c14de79bda386c1498de69bdb0a1c1468dec9acf359c074949d1b45359e6b383cf19493bd60e584531dea4eca651c07500f6328a694c0830cda0d5484a44c7898e0fc46944da39ce60f3c6704cb19b460f3c65854b78d1652da2e0c6090b81387680f85429c1b38341e58e1c99c70f3c1e58ce2a36346c42d254bd97d22f2c98b8b8aa9770ae41618acaa6bf19c43398b8c997b01e403a807b197935f674c84468b4b16949af4cfb998e35f437b8cfaa97305540ad82dea96f0c3c18254b5827a3e3a75bc67b1d6d52ce18f9250a963020c6a093a6a95f19b489ec425227952b60fa84f7036144f6211802e9a830d5485a4c9ba27a35041e78c9a824f06f409354ab8dee33e2a54c2011b5f36bca35549da93a049aa53c68f0402167c2b093a6a94b0c9c18f88369cff0f7c1f183dd1cfd4f7e1f593df0255528e52e82bf13f952861fc8524a93f0f8c31b8408a93b11449ef42fd8d1e0bf4a354edd88723b72a4dd42707e640e293dc4e524f552664d681e91695525e2fe856704a2176a7aacf5502513ee61298fb8a92b05f421280f8a927125c24a8a78846308c4768509580ba010484a549189da13a44cf548f89da269aa46c491092e2a12907c41d08f93a3e274920e9bbf3a3c6ef40f18cda0b7c07890b6a91719b421c8fd882230144100806101020b7c85b81111fb1522603c82871ed532ee03c80751975521e06480c11959521612993828fc30c742fa82b90fc1520e2f985f7157d487e90f8abf0bd62faaa40c5ef102151fea1f85a89dcf19c477353c3a786205aa3ec0db1ec92e4e2f48b92a8f70fcc1e05479801e49fc456547792ea0b0c4f454398bca20daa03c221066d4f1e09b80f8a4ff0c9c93f53c5882a243279cc1e31e714f0e3d191c4a41b139c90653c183d2482a9decea721d50a465be85e71701046e14a82911b6d042e085811b005d030e0dd80c2a64717c499152558be649528a0c67f22814ece1f493c69e8303447a0539b837a04aa7cdc0d11f354e162f293c0a683137c9e151b58bf24e6a59cc029167109b62b4826ca047139c8114fdf87be3f7a797c2771e5d45e60218fb29eef16bc7bb515181824eca329c0330ca535c61f98d70a26b11348bc507583064e120e7c19d039d3fb62fd8fec9ee317e47b85049882a4f12810c5e720913d8e2f393409e8f179c89a4f33863a4082733c5f322a12ce600d8f62965717e473342e78bce0b9a119cb2b0a062ce2112c4cb20e9087e0268f328187030ca0341db83864ef2033c45300b2019ca1c8223044a3d1a033c789236a1bd410f8066834b076c07781a5046546fe334830698ef46fc1ce8c76a37f46fc1d183a918e5414e2728365092a414aa3ac11d1461513e27285f30fed3cfe24f944f1e7d51ce3008ffea8e3140ca2e4f35895a3cd2a37c68722aa45f4a36c2ab185551760f4945ca8d7441418a5469834216e282cc67320b1519e7518138a68712ac79150cda19a1a6288ec40f223a12ec07d9342a8cb182c3b4525589d24952a2dd45b2371518e3bb85168c6b18d419a531b892e4c6a93ac31f24e9518618f86d8a8bf1294240545d98be516e8c7920aa7a7125c9e95459882e49dc7e353098be24c22055c0ab1f49515ea2b8bf30c222fd2a2bc6090c162fc28d7c07500aa03048d753a78616004c9d351418aa64502758c321010e13b47588270a8ab13cc0bb8e9aa8a719c43398b20a7e717dc9f942a78bbe1764153862ea80b013ca02447b882e1bfc24e850d20120d2423d813b0a852e6626f8b98a8a30c1418382a90411513e20a907d0882013c1b88347027e11faa26c32324354b0e31c88010ffe1f6475392c30ad93d161038f4506294ade95b82de9ec3121c7b0544b8a9a196489785daa8930c3ca23c4a722153ade2478eb6885b121c2164fd39d7a3f4a837c40d0cf641ba2a4c3df0a9151160de81eaa8870f3463a4d41a27a3502a1fcffd0719289e513943f06be285a086c11f021a1852a20c04f1fb150fe1b28a26a87b035c04a543b8c124aa2a1cc3e908a60e12a18c1b3008e06c26cac04d009206d2673cce7079e39da381c7031b2a0c5287ed0b521f95086077817e839f03bc0e7817ea6cb3ff41c85335884a108c76053038da222e23e6c5330f9a12e292ec60122a51f863f0856c9f2b1a641618f94a2bf04bc8af4fdd8c3e3f72911c36506f1486e1859076871304cc25291d3045a486c20f838908fd486e1859219009a) (q (ReplayFast.packedGroup 6 0x8c7a484ab087a045c4698d8503d2214a011d35b00be01848df800f022a456c42988cb09d64c3a00bc00f00be017400b88d50046059402f805d02c6045400788ad03c6017c02e8163023a00148e7867d10a60c7c05a8fa105d318e417984fd28f102d600788770572085444940238046078c00291cf001e22b433e84850d2e20843bb80b30162018402e832f064e3aa405a8c5d1b7e42b419d40239092008c08e8f488047212407d8005239e003c456867d090a1a5c40b87a30862416c20688d3094a232a00bc569002e3c6c7a44017801e22b405980b100c2017c011801708520dcc6e08d2d05d20cbc716482d984e07ea36ec4eb282118e631c8497092223aa31cc8cb09162312002d19b016602c436e832f242a00142d78327001e018446d906d10ed00160029215001e238c46a85ed105a46e441e86e525f618e2416c06300c2181c305860911b636a446f40b580c6018402f882c800b485405980b1065e1b7405a80a30b624c1416a885b0c5e0c9c007800490b7018445e894d11160c9c836400580c6018402e8df51c6e38bc62e8dbf05860adc16280048dbb02cc058832f0db920b64168d388dbb003c36e88ac8f13018479e4723a7c20c5238dc4f50a811b76030805f27b9190e08e91448b3b44f4261c259063510e6027932c884f20cc81c4385882e3a7a1c1c5770b79008602e802085f7216c8f042b19dc6313a149c68b1e6908c627c844882a74d2421c821e829328d454b848b151104ae7298e4707d204aa0a3c3e7190e39f46d684c31a9d04ae7238d8d1a6a130c633404180823b42093c4ef09ea109a078cbcd0a022f6a04ec3ef27a23b8a01cc04304023b4411880a721ea00e434780a100ba3ff49d340398402010c1188ed1014e43d4347857d05c2028461d805d007216542ce809d061652bc2d28de3203e0b7c07894b102aa038c72181271dea326a093cce31ce904467f693e081c739dc1cb8e82813b010c7688039014e43d42ce8595040208c4a3e84850d1e028402e830b295e16943368edb052500e6100804304623b4405390f50d1e15f405f80a9014a0284038947d18760174a53858f007204ac04e84851bc646c4071805b073a044409381471a46345464b863700ea3b346a194af0a49051e1ce8ef9079e3da464a8c930f3a14c4a4f4127993a0f3c6a3411187be0e741708f4108a23bd41c18f690f3a049c0888cb0824f12142938523195e0f3c8764111a93e35e41e78ca681c701740218ed1014e43d405082010462529c04e8de3187601c4347858f025600e417080bf28fa038c64c8cad19c2331466d8057037a14c41f183a3293e1e743cd87150faa002409340e381c6010c10082311f1e04f40a98d2e81c7010c10082311da2029c87a868f00ba0284a53858f025651f407183cf1b35038e0218c3b040208c476880a721ea1a3c02e80a1294e163c095803905c202fc0a480e31a1a054c72440e39876010c76880bf040208c4170803900e2029c87a868f00ba0284a53858f0256052404e8531037a015c03a83e30faa1e6c0718d0519f20e8ca4f40e3808608041188ed1014e43d4347805d0142529c2c7812b02a60f3c71c409d822202740a981551c8502760888c3b013a33740ad8ccc813b044404e803900863b4405390f500ba02841008231294e163c34782e1017e51f403a82b119de36ac07183e30dba072c0a38da68563044404e8043187608041188ed1014e43d4347805d0142529c2c7812b00720b8405f8149079e34120a4c1bd00ea038c36e83e31b4504460218ed1014e43d402e80a1040208c4a53868f0b1e04ac0884147a95e169480f412b8aee522c7c74111808608041188c3b02223e3c0a9815519a104461008043046251f476880bf014e43d401c809d07be017405094a70b1e1a3c1708075079e04440aa815b025633b407186dd0396367c336845d295e407a095c3df037a1b740718cfe82230f7c1708d9d037a1b740718d0702a638f204ec1471bc6010c10082311f1e054c698403980863b4405390f500ba02841008231294e163c170807128fa30ec01c8de70256097404e811105620bec0a48e5d05163852088c111051a33847428dab0dee055468641119c2a35ec66281552955027603880391bce010c76880a721ea017405082010462529c2c7812b01520294a3e8c3b070a08541008485024a46c46f3809d0136529c2c7868f0afa0b847c782dd02223124a5894af0cda3a7c29286431ce60e8c6b34643890a150c1468d5b1c26382c70b83a3096e08ca1c2c0390086080411880711f1e04f4158cd4d051a3492149ce991c3a123201cc0431da2029c87a805d0142080411894a70b1e00e4149812b1bda33ca149c05d0086080476880a721ea028411894a70b1e00e48bc857700e251f461d812b1bda0ac4149828d19720f3c6f242b185c230ec65f82b119920f3c708412b80863b441008231061645e405390f50d1e0b7c3218d29189d00e602e80431da2029c87a80a1040208c42be80390e4604ac021820104623e3c0a981551ca104ae04e809b05c21144095871b0f120e1419f93a68e4700e40218ed1014e43d41008231013615f4170872308a20e749ef4723851a00e402e80431da2029c87a80a1040208c4a53825d0b1e1a3c170807128fa30ec336814719f64254694834b1c19051e02182010e46) (ReplayFast.packedGroup 6 0x50d475c835b0a9a198411890bf1e1a0b4420a8419043a4b445984d2f9a6234947c288151d4e205c3ec8e632372181c6978b41164e13748d98b5d1a7a2534540831d1f6934f61098d3c9a5f205475391b90c0e0c9c41087770cfa34041ba8d7d167a2cfc9be8a77063a34ba6bec67d064e205475383750bda46e430388210eee205c3ec8e631afa145c17982c309ba283a6bec31d1afa35e45394d7d842634f45928d7986ca15ba69ed07902e62a5a698cd25064e34c400b8b3b239a14042828d3d168934c6692832716a6398c5908d79167613cc0bb90610a324c9c69881e1256a22f43048b509af32d4c33784dd0a3a29ec50b87691d92181c3048b4f26fa2d426b9d0611aee14649938d3103c222f41364d2595b62b542f68d2505d22632692cad515b635e46928017882e30bc00b851921b134962f68d730cee048c7da8d2521be0d6c25582309af32b5456d8acd0bda35cc58e4d7782ee418443b81e1264d35ce33b831d14be35cc95190cc9ae7181c305860915ae4df456c4d6f906e3ce47ba4d6789fa353e27a8d4e9ab712749e24d4f893a15026a6c50d241d351e25586d109ea15126a1c3bf0bb108ce11985010a0a2cb269ecf21165d34e610385a29a63123408a81f503612c762748fb491c7238c58e899e9a5f0afc28b4d2d9682141459a494d929a4ec45a94cff99fe267a58ec4eb09c22c72486c90d202534ae3388eca9a533ff44154431a8e613e42184d2786163c6a692cad309b62b42691cb55165e29ec33d92ca9a431f5c3f592a89a3f30742214d1d823a111268ac98d09ce2b4a4d2c4ed09ca2692689c44708361064109820d005d333e0538ed4984330841e683cb1995308671d83cf199d1e263c483cb079e3082686c2871b6d22060918231110201448ac4d078cd651fa682c1d925f133fe4d7848b134133f633d8f888b3b036404a4005800a16720a9c00502a533ee0028d7c99f30014a574cf7800a44f22d2c0050b4933d600294b0843f001410f410b800a042a679c005274d33be0028fd2871300141c44ced800a45ea671c0052669338600292188c2b001430a4709800a1c22086c0050219332600290fc998b00147ee4cc3800a42da65fc005272532e6002904a996300148734caf800a3a2a656c00521b507b600281ec994f00146da4c9d800a4dea64dc005267132660029358992f00148604c95800a43a2649c00521a9321e002901898e300148214c5d800a3b7a62dc0051dc1209e00288269883001476040bd800a02f2017c005005d30760028e988b0b1f942c24b7189ee116c981826c952f22b481c4a358bce17b45ae494d8bea17b4540490d9dc616a2475d1070cb6357a3efcc49134d0de6274836500ce196432d87df06f123a62fa85e714fd238e26e914691bf10347a348db8be62d4a04bc0972286011c22348d5825a5252469d27702464264a2a48bd89e622f200bd39f0246005a45ec00502ee22f4828811f0b39233e2dd914e91972ca41b28b54918b001489e9395005d22f60bb8d9520f23a6a457c66d115b001475e489389424272445c2bf13d921de109884890b7090c5b84853823a4272424c005212e4144127913c908f0c7c270916085eb0bd4103482d800a047c9b74789a886307236bc40d20b118e627e810289ff088c1774431917200921f4c4e30a0244721a0c2c327e10c962779302818f184481040b389e240d2058c6d12265028e25983c080bb048c11840538bfa1b02007c5e91f110016002830b000a003c029831111d1014e02e86d7001e014c456867d0d32205c40e87d90e8e085446a82af001e21dc05190d31d2246cc46d863d11bd017600788ad00ba003c43b925b05720c74031c67d0d320186a31882080bb003c43b8053115a19f434a805d0d32205c3ec800f042a23542dc91b3285a237a02ec00f115a02cc058806100ba0cbc1938c7080a7003c47188ad0cfa1a5405980a300c6018402e805311aa21dc2de82d5058638646de8c5b07be088c066900f21bd014e00788e3001e22b443b91b7102e207441087550e8e1b943bb82c3001e211c02982150482496c18e85f104e24c8c9b880c722a20c94377941a85e719f47c442e9863e13b47da42278d2e495440b4163864e3d82033c5f320a5017e27685ef1f69008e2f993ee804307040f540178a724632002c005002e0084424811d109203ec8e7800f108e018c030805f00ba3d240b188d3115e138c826811510a607a48fe8d131b0e35ac620802307d2072c1a08037115a033403341639e92473c42480fb001e017c02e8165022a12142528853119613ac8374023801e018402f8301064645a435a831d1126460c10a88db24822352010c0b10146008c179805f00c2008c18083230042078c00291cf001e07d43c48853119618e418f9046804700840f18005239e003c456802303ea214c18f9027090a0ba2011c0b101463dec0fd402183c6005c1ad8005239e003c0b188ad023a008424284ab09421a6c46988cb0046207c20b87d309fe233a0b1c01706b6018402f91bf004602d6255890c804702c4051882c802f001405880a300c2017c00b91bf016a10c40028017016a017c03083010646473c02e8f49044e008c0b142279e92078c00784851892214c76b831f09d6129419b8227119510c608e921d05e731240fd40b5a39e017c02e884902ca)))) (q (q (ReplayFast.packedGroup 6 0x2e8c24c8b2ea66b12449558b44a65b0ecc1ec530f841a330a982cd0b18811b5635a86d4a5f7093c975c31b1e325082118c4f703ea12ac11892eb1b7945660fa84f7036e02349a184ab22b208c2730c4f703ea045c25581b1046242bc1b592eb1cc13e7e10a80248e27105c7cf8712a5f319f48fc52cba5da26fa960c4ef08ad4ac62f98b88a55f24d4812886aa283088c8a04d0582e6341499352a9805634925f4cbe91a022f8a951c3ff15652f065e0837917914a7696e905aa1fb43f44ea52958bee13a4475c35f11d54a469768b768dbb03ec36e52898bd20bca4bdc31f063a25ea89fc4ed25da264a4bbc31f063a25da74ac70b134a3e8474a4bef97de0afc56042358d2a08d269ece631a79212689f8848917b44fc45e4877a27e21da1bcc49506f14a1e368864ca4ef034ca4f4549819215227eed1251fb93f4e8928fd2a11713cc8454edd86963b7259cc02b1671328e03b8ca2a4b719bc9af43898d1a0e22926c6710db1482627392089e7f1a2479f47e78c221f9a3e6c4db0f991eae27687aaa48716b4a375227819e4d9a7fac1c11fe9486626f924295ff2bfc9b44f3389ce3cca578c4e515e12bfe9b6949309322a22545c6b5251215342ab8aff1c29237e18e8a8a8ec315a435b831d063e25f43b088df12f5485618e831f130d48461af8f0b068a2e6a8f0c6691a0d473e35b8b6b16ca2dda8d8cbad16ca2f228b4c213258143a68b490e89d2b357c1798e94a3532e2c69889de9f773eec20e8708a3372e0427389b8a3070b74948856ea2fb3a7c993517b932e138457e517989ca2c128b4d047253a43d28a7c4ed09be2732825c4ed20952bce33786d91f121f6c32c867b0cfa15ac57951478882112420c810aa2870c7c4dd453389e6463484581e3011a14cc27e8848a27b0c7c4e9511f8c124ad288ec4e909ca28927eec123217e08647ee50fd8c224ad2876c9572136251286dc16521da4e7279cc4ed1e712b7e56f90db15c52b7e24a848f15bd26ce27689b2a1eb13b427489b8936713a44d950e989d243a25dbc5e9176d43b60b380ed02c943a627689ba83b3076441950e7862a3c641974e07a3c6381a86fc2770365436e2458af0a1ab05fc18b50c1a59a4c9a0bcc82705bd04d6210813502f203e284ac4e909be2dca844c4e921292efe5df8501211142de207911e9d5b1394756509589da26da837c31f063a258282dc31f063a2612573cb07092a2b9a82ccb391881415e27284e915c5414e41682dea09b13b48265051a50e4aba826c4e51329412e27289d6a08f13a4276898ea08707a47c8503b902240d641c87eb25b925be276896ea05f13b44ed50278bee17a4560501989ea51d27eec21118393f4e27c81231a16110c20d8c409f4317dc2f48a7e9ea723a453d85eb16a13d2627684df139d3d1e27a84569e7b03bc9934a31821628c2310c6211956192a79cc4df13913cd61938ef9893240ba77ac6770d8d2d7677a8b5d0bd62a0277ac5e50be229fa770c4df15c13b7e1088e63251601442ab868d1db232c276dc6010506116c9084ed78922125c5b34ed58da2458a765c6150b412e4e2f78b929d83012402681b69d7b155c8be834725a13ac6099945e9d3313942748b7e9d1713a42728b829ceb307473a4e8582a21502741ce63188139f67318e1a9ceb042c90e4cd7a20a335a72ec25b05363d4a728c61d22e538e63478623045e168271bd30d092a4c62717c5f712f1275627284ed13a938b62fb89849c4f48441414e1b842233ca70cc50323f915762ae810a9c2f02a405c81fa97af13d436881f517ad385618e831f1305384e1af85f7220d38462f483b3244d368e6d19060926f103428184e3126e254482b80fb024a46a2706c323061351ac1844ddd805a007c10d42099bba0822703d295177937ce9588b489367137c4d94ded814a49326f4c4170cd9379e18f93fe9bcb0cac19680bc98bb158c62e4de38bd217cc5a84dbda01a057a62ec66b0ac2042c2214101a03e149462e81009b7342ec82e4db5965e122c5904dad905a06da6d5c6d10d7e191a6d4d3ff25da26ca6d3d049093a0dc49e24da3a07646326cfc5f71d61367607d8f8e9b0313ac26e89c8821f043c0174d7d99ee33226b9c8271f1d34c618f8cea9a5b05a48644d25883e1c22617c501185e29da4d1d08f06e92396191944a91c313b426f89a28ea30efca1343fb8c0e204a168d02d16a108d669282d11a620c9c7c28769239a205c41083ed0eee0fec4d6831f241607940f38517293208d459384f528ea190c696423591c2239414687050f921d4430384eb19d649844a68a350bce1d7c124937d292e094c30c85bd046a36e21fdcf8510421ddc19391cd09fa1da43038819102e19bc2f6860b0c1235f435b84d9280e145c29482bf05860fec6b991ff1b0213b44bc4d81a4ee398c54b8643169135ce6b9897909c229da6b9cd7309c22cf49be8b3e87f71adc1fd8d7319d6283a6bec51d28c225e46b9c9a926fa26aa698cb53134e0c7c1938f850ed22084303860b0c121ddc5a78b510a2e34be9be82bf14f50b466988e6305a213cc0bb80171ae50b467c288151d4e34bc09182df1a62349433e8c5f1afa2d0486f82d106b6112c11884ab046535f67c288151d4e317c193914d0a0a0b445a58f2116690b467c288150ec63a9c40b87d9024619f42f68d0121be) (ReplayFast.packedGroup 6 0xb9494448938d6a3b7c94e484f8d1a4a2c2ab8ed900a2084465846d58cfa1a6440b87d9103219bc94086d505e60b9627482e48dab25ec4778e148a8b13bc804850d23f6151424091f11d010e0636884a503ea13dc2a5418f842a063a172c5e91b51063e33e8699102a3a9c40b87d9001e05ac80c82e511660e0425c82f3031e23bc99591a889734064874438185ca05ac00790190cfa1a6440a8ea7102e1ee43ec8115295a05a41c088ef262e481c9958bca870346cc9958b8a85cb05ac960845b05ca1b54274867d0d32205c18f87b90f461f6447789a71392125c01e42e5801e05ac22d86d10c0240642f4818f206e0bca0c7c31f1efa26da0b5c00f02d6063c1728381097238dc90982f2897312e424c930d05e61364a3a44b9a8ea13647d082f287030c7c18e898109321c2a172c025031f003c0c782e50702484c9444381a8ea136494442e5831e05ac007867d063e1a6440b87d905ca0e044da88ef042a44f21c0c31f092a3df410a89b685cb1a6440c8485023a0854449844506b6437489e8e871391063e0078f250972085435a867d0d32205c7a587b90fb205ac0078695031e0b9479288ef1256084c28c8bbd19f608341d98169195a0c6c0158d25048630fc1c042e59e4a47d45be418f82d6125433e86991032003c79291f50a3224520b5c00f0cfa1a6c40b88151d4e05ac0c782e512fa484c36a8e9485cb3d2c3dc87a30d6a1adc18f831d109e23d474a8227007a38544bf841d04320b9478148f58d6a3d2c545929c831f00940b5c21502d6003c33e88f512fa484c0c7497d823a224c76b48f582d619f418f91f9227a0ffc4d3416b842a05ac0078f25097317a41798519262505ae007867d23f21adc47a811503021a6c40b87b90f4600f44be8bbd07fe2cea01ec40f238a0d1498b83b3097200f407281c702d525f685e8d7691eb1adc08a8f250d36207c3e9881911ea2df429989159d0e2dca36ac5e909d20bca172c17d0e124a720c7c5e91abd05260fa8115202206c485793e4801f17a400782e5090a052401f818f0daa1d849ac909505e51d8618f831d12f6122c4be46d5890a047484e87610bd21b523b0c31f063a1c2c248897c8dab19f434c8819102e19bc17988e109224ffc965414985ca003c36a81491c6e0c74179802524251b560c7800f090a19f434c88170f72047484e8fd30daa3b5a0c7c2e5001e121433e8699102e4a040c78761007e245474a8f7d211124563ec8d31137500fe0fa84f7022a404401f81b08ec3047448a84f5251d063e940867d031d0b9610a800f0cfa1a6440b87d90ec222cc17289b31a464d6418f8d3f1377122c4dd4d3f8cfa1a6440a8ea72656450a691d0e1122926ce08a82e5295a05a40fa86210ec219f434c88151d4e205c3dc87d9231a46cc99594bc8ec3003c30082e52582116ca0689b30cfa1a6440b87d90cde1d842458de7137723bc4e047618cfa17a47c4831f21c226da0c7d0e1031d0b96007867d23ea063e33e8699102a3a9c99a400f8ec234fc79c800f031e13ac33e869910421ddc172911f286e25ca172d11f1311063e69f8761001e3ce4172867d0d3220843bb88170eaa26ec691818f286e28aa0c7c6b30d6e057415f818f04e1348e88f8a909377447c4dd400f9e72348c00790958da213648994f399a7e1d84172867d1d2a17a433e8699102e1e8c7c490d11a621c2c785897c9d2b4c644bd8f889a471d841728d230cfa47e48444d3f842a003c6918d3f0ec20b948744d3f89b2115a691c76105ca348c33e8699102e1e8c3378de723f2270478589a69a4719f42f48f89063e47e44db4761801e1d845b3c1f5022a404410a82191103024c053902b21720c523b0c00f03ea04543b0928105ca19f434c88170f461a54136918d212a3e24691921111bd1d8600781f5022a13dc0d8816905ca19f434c88170f72115c8c691f9223e52f2007c2e50ec2220410a92130cfa1a6440b87a3001e0c7c18e897b12fa3c2c74a4881804a08543b0c2e50cfa2d9c9408025242622043b08f8896cf2d9c1728d3f24264a2433e8699102a3a9c18f91e29a7f0b945b392130cfa1a6440a8ea7102e179c7c4831f24aa26d495589b096cf0454172867d0d32205475388170f72398c109820d23f234ec5b38169062e4c9c18d82771d192d9e67d832716cd34166578d05005d34ee67b90d899f72df498b8bbc96cf4aac5b3910f17350b9667d82e4846313d408e81f524ca08c267dc67d023a13d4255844906b6437490e841b08323a0c48ac11d243a19a427a84ab0892190c3108f3922d222069408e151f1118862558880807f00fc69f4579a2322452172c67d0d32205c3dc82e51f3e1b5408e82151cc608647a28211001e1a5426c8d0b19f615cc2bc85770d821b4c87e8621256a181c69d46d5823a085418f831d109e25f44c08f0302d242bc7cc897f09e2525498242e585ca1b5433e92f924f2003a36ac31f0cfa1a6440a8ea70daa478e4e092ab22792e8e9b88aae85cb19f427c9125023a1a6440a8ea7004a344c172835b21ba2e8c00b91e318bd0b9633e8699102a3a9c27c9125023a344c34a91690d264aac1724cff8d2a26c42488cfea6b343a41794ed78cfa1a6440c88170cde17a49ff92ed05e613944e34b6d96da12445934db59dae36d284ac1f5231a425299cc1171cc64bec0855335a66a)) (q (ReplayFast.packedGroup 6 0x25a426e896685d7045c8ac40679b022dcc27089b6807b105c389834909a9003e007803d00ce266c27682eb001e00f4033899b063e19dc7c485f7042a29b2175c00f007a2c3c033899b05cb0c7c27682d98be63ed20c1c5f72255019e01e800f00ce060c5b38b0e830700f400781831e4a2ba49e98ad8830700f4007806715ee0b640c18ae909161a7440b87a31e162b6216cc03d001e2bdc0338677161e063c3108ae880cf00f40078ad907fe2c2201ec2e5001e00f416c806716ce411a172c00f0bd20b9417589771f690bae10a806685cb019c5b3803c85b3019c01e800f03060b6432185e91f6a13b426f899283073c947304067801e00f403382e5208e045401e81f5001e019c172918d03050b9626c86b30d6e19bc2558643023a11241ad862122f631f43ed913e830713a4770406785ca00f400780670bd2060c18f831d132e29a422d8b111412182416192d2830719dc34c90dd102e1f641b2818285cb00f400784ab09ea0474224835b203217a4579862112ee398c1724183a3662b9201ec00f007a0bc426c9057209a060c2bc811705d50bc6033803d001e3e7c16cc21512ed00f6007803d20ae4134792811715e219ec0c1909d016612141ad928d22f1060e27292c6807b17a47da803d001e0b640c1897685b30c7c4ca899706f2263a0c1c03d001e17a408e8183094211141ad831f132e437433a91688307003c18f8991132a3adc4cb40678bd23ed201ec025001e17a40338e63042608340c18519195a00ac692803d05b24904573403d8d3a205c3ec87a30f7200f20c1ce63030234ec0c142d9a4962b9201ec181001e00f20c1cadf0d3a205c3ec87a30f7200f68d98ae5007a2bf2033c115224a13e4689835b001e19dc86e8b0507fe2b52007c06705b2060c007867d0cde1a6440c82f121ea190c8a742f1822a07d4179918d0d661adc274929080cf0bc42fb8067001e0e02178c18305b2003c03382f1242a106c33e869910421ddc40a8ea7102e1e8c29388a51146261c54783af089646e462f920b0a2e0fb414681e714fe125c1af834503ca1f1a20dc67d0d322064337940f158e1b621d7ca8f153a3c2c53f438185e248547da42f185e20b62179c6ff1cc10b6600782d920960bcc033800f1f4217dc95142f3801e019c16c83ae85d7342c82c418380ce003c1758381242a060c4ee82f309d613845c4864317910bce94082f28307019c007838103060baa1d7d21505e5060e90a867d0d3220843bb88170eaa1f64940818309b20ebc20d84b909c74dc415c918a897325c42758a2888370474255942f08910ebe4c384eb09c22a3c3218aa887030bac178c06707010bae33e869910421ddc033800f05b20bac4ee8abb17b207a47c88a50830719f40c142eba42a19f434c88170fb20bac97984d925660bc48cd8d3109c6275a178cf1b082e460a175c67d0d3220843bb85f520a24f0455942d980ce00920c1c6991032493207fc08100fa445207ec17d0635019e10a800f00ce19f434c881705d6106c29992b10f461ee487a831f0be612e45ec88b325822f242a280fd01fe24f449f88210eee20543b18ea7064e46e462f920b16ca145c1f6828d0a12079c0c181ab0f0e0bc416c83ae8a8b471424b8de289730c7c33e8699102e1ca40f493eb07a60c8c25c4533801e019c33e8699102e0bac20d831f21ea3ed225cd1712045106e3ec89dd13720dc62f98d7885d719f434c88190cde0854175831f06e20b94321891d12824bb21b8c21506e219f434c88210eee17cc9e08bd886e30c7c27682f285d719f434c88170fb208544ee85f30ade0d844d542e589ea0474689921d0832084c1b840678cfa1a6440b8067001e0454a56852710421ddc40a8ea70f46060434a82e50d6a17bc17581a112aa255c0bb83272372317c28b8bd1066e0fb4067828d0a123eba175c5f30bc622cca0681772562378c98d8bc885cb085403382eb001e19f434c88170fb20454a5681f505ca116c808808d221a20547538173041a00bc6928d7917d10b9679282e485d719f434c8067001e0454a56862105d613a4a5688170fb205dc6bc91b085d7206433782eb02ee473c97642eb82ee2dda033c21500ce3c94007867d0d32205c3ec82eb17b22e042f983650a890bae033800f083619f434c81151e4a4ac424a894109ca207c3e9853305d5106e033800f08361464175c2eb1781106e792867d0d32205c3ec82e597123c9447d8213041a419c65692a9171d019e10a867d0d32205c3d182e5001e019c5d3943317b1019e33e8699102a3a9c03392ab17590b9610a867d0d32207c3e988170f721f6400782e511f62e045b592b11712139424781150a662ddc74b83cb0add0b9689284f9022e19f434c88151d4e003c1728d1306b61b5425c84851e4619a420d930e8dab44946bb93fa897319f434c88170fb212e42a2c56f17b112e6193867d0d32207c3e988151d4e4aac8a68533173d0b962f98bad25562f62113d27d102d063e245822682d707a49f6400f801e19f40b5818f20320b945638381097215141798e950d320c7c18e881712fe1e8c3dc803d092e1c2a2a2c00f02d60b940c7838109722b1c25290090a1a10748fd91ab05e60c7437090a8870307d408a901100922202172c16b001e40640c784a50cfa19bc36883810a8a1a6440b881510323d2c75386d51126) (q (ReplayFast.packedGroup 6 0x153412987231e32109a0f3c1e70be63e1440b87d90ade0d8411a41e783ce4b04007867701ce15348ed41e7801e17e4a0686330be6490400785bf1f0a205c3ec856f06ca0d8470e88c312f6231ca4881e71599476e129907923623c64015817ea3af0b7c9fa92eaa3a3084c2fe86771f0a039c40a8ea704a623943915067a0ce4ef43eb51cf86ca49f28e5c3ad0486177a0c7c67b031d47169e1869c88670d94219519b810e4522859c55f21653dce2768f388763047488a41e78cde52941938ec303ca079c8cd8f73051a0fb41d8516b86c22c8a2c1d16b089a160a89cc54f22711c8e10a8722807b13c401e49378d0224da8d6c4dd23ad3b6e0528eda9aef398c6bb4ecd81a23b32462d1ad1189470e2a89218a383526c456817320f146c6a13949b07813ce679c8f88a2d317cc8b451ad80fe020c269486da03e21b2475c4e9092e23aa683c0a92162341a09bc13728a146ae30393728abb19b42ae84429be747446f94e518ab217ec2ef8e5127052e4e2f78b92976f1af42674b939726122c5db51a98bca3a2222ec54708ba152a8d1c52307f219328cdc66f0cee4442844c5ef2111463650784911441460e27683d883f307c40fc8cc4a2f70a7c16a504d9956193204ac09522ea41328bcc087152545a62fb89f6a2b352eca51514f975e2f349a08beaa2870c1c0a08f8ea27f32e467c513d814202b416a940aa27313b46365131a7f2310288fc0a525e14466a1e854aa22b1284222510d8abe49ca883c31f241924362af890ca2032f341d98beaa1ff0c74135934f26e143f60848119005d43d62f890469a4334848d950e9a53e3a0474f50e184ae02f20bac4f302ea50a2868c049012543062f785f715212b9e573936aa17b17a49c64ae795ce3e22856c6730ef5425615c9202a11317dc53750658c02029c16482a51c4d417627684df13a116162a893210b09416633585d880470d940114d0b89ea342a82bc5ef0bee27ea828cbdb03d22782178c2f109c213ac511504d8b3a1932825cc1d2439411e15d90cca07b17dc2f78acaa0130d945c248b395ee22ca7edc25325d5364e6c985e71fb53f865ca84eb13cd1ba637491b29f8b13b44f24cfb96de2e441bd8b28919733ec4654fa9876630f2692cd25005d33a65498087137933761b2922e998f176c2ee8565078132de9a4802e984733a46638c2319ba42b465b4fa186d2042a7cfccc50bb5349667b8d249f3b22b42d24e859d0a4172677c02f077e33ba6a1c99b010222b46a1802e8807438c9cc840296db2db4245849716693df6274926a9e7319646364ae78cf219f45734ee18be61ae276fd175250d3b5e18e8a929d6f2d7c3088b5a9d2b4a7c74094209887310c743c3a523853a0605b825b1e3139de5af83b3168539860bb90c11179069696681a5264d396e81590e69cb313b40438c289c931e3c7ce85d89c870c7c4f34c3398662b2c2f68abe9c6f43943234e1d933e0d944d345cb8ace172a6d4ce092079360672d83a3073a39622e5c8ad0b9602044cd4387870e0a9a1cacffd1dda0e526bcc17709e6108c1df84d49ac302ec8f24887883e221a545c5611516167a1acc6690cce0d62317c5ef0be62fb22e9c6592221172e20988ad0ba6172c056862e9a9b4fa49f38fc49a7f0c7418f898a9a774b3471940e381c60e8c1ce8e709a7317cc2fb8a7a9a4b0efc1ac4d238c122e5a67dc36106be2e32574c40115d132c627791fe995319ac8988c1c991717d42a78c6c99070c9c8264c798d9e1ab2636c67123e531ae0bf932698c70ab49a54c5583963582317c56513363bb43174c3f86ca2e5a55ec5e313ae2af2619c5f10bea2fb25f4c03923a511fe7fe847e8fcf1a0c11187e697b33e744034bd19fc22dca5e5c5770b712a762098a9c9793310484386bf1a152f063388d9e974f0c845cfc08726f12d9e342822316cd1b863708a5a8b1b16347d44b8b868e3bda5bbc8071f962bc2559cb77074a2aca5bbcc6b073e39625b9c55f161d2d9e1d987e6961f0ca4692802e96131e3c8bb8c4e95ef0e941cf8e0a957727b42fb8aba95e32bc41d183a918f52bce2818a1495e339dc1d28c8a95d32d842028b4c95bf06841b64ac78c363dc469c863c957727b450f896509da0c847da4ab3872e31b2554cee321ca313a528ca51188d2a3e61983a5151d2a7642b8e56951f0e5c61a4857a272215a545c66906b126ce28d89b28a8b472c2a245e19dc64b3c2f04a6d9c860e5c71e44fb877e13ea528c39f1b8528a629a812a93bb19cc6cf49d7a696176a4e3cee30b26313a4ddcc79072e320a4d9c2331c99266e2ed85dd010622b24c8c3550b15263e85d854a930f09dc18d497d818203246544971891a4192386c5770e190e6e6fc8df70736314a4b3d29b17722e542448b5e91eb23d48ed470d8e1a0dca4aac597287d25062a184ef203d24f672083cf19a924ae347813d060d247613990fe922b50fc7fe8eec91f732fc1a4821106e523d61d2839f1ba522ce62a839718ad228e63383a51c81224e5d785051799188631091ac88a7114c724488198ce0e7c723471382160b7a370c3b3148515162a28e3c8dab182472b4621a34647022a2cc630736390a299c6730ef61f741b1856b0cbe441a25cc691094a04cc6a6447b89e61e4a20dce1d22010ebe27284df09da271a1c0c47b1ab50bce638943085e3) (ReplayFast.packedGroup 6 0xf1c1e08fed017602a41f98e512312192a2bfc317098a15fc31485ff06ae020c8ff8c408aff17fc368864707e645948d38ed522e51576a2e896480db032403643d58bfe0e2e038864c815717fc36685b101550bee0768ed9043d0a6e3048e68852b0c749364043808607c6624800e839b398c66440438c7a094c018c1cd004a00c479580430c3651a2021cf2b0342010c3a5804d0092422a021cf2b03421d2c02480511e56073401281a10e96013402180310b7237749fa855f1ee24e8476383c1195646d435e94231892050c0ac82070716112463b848d04664e3c61141ed88d620aa018c031039b13dc36891330e9607d47604147a2ee191a088cd950e9500c61018e5d0062187c14d864a8063080c72e80310d7a3cac0d0874b1d820204789864b0c3a07b2018cf2b004a4e2c21885f915be3fb4088803127ea22e426c83d500863dc47978ddd0ca2191c15790d31e26181c8bb80bf05f634e40a38d4d15fe0c740f8414785f6339c258814b0896051c6d08d4518f615247384147a79e232c513869d1d524b9c7cb881d039a0a540a3874721de241c12043d58bf21754323437d8aa23abc3dd87db124d0b8e5ff943d17f109c633885f70fb21d543fb91a507aa09c2145c11703ea404211bc11727910826368898e8307205c40a87b91d4e2392099c6890d5d03162c990e4816f0314a44400b816e287c0998d8d05c616ac50c8679046e121434b88151d4e002c2ac85ff0c6621d443c81a112ca335c6b582090c0e18fc97390eb1aea0a2c0e683e101a6060c3af42e39b1a02dc17185b8826702dc6c685bb026616f2171c0b7143e285c7c288170fb20b8c8d98a1a85c702dc6c685bd27ea18f2104cd8f189e1e3c2c08d868017286c00580b7046e12146c68a1f143219e434b88151d4e205c1718c010c2206846c790eb12ca18fc6ba833127fd002e50d8d8d016e287c2be85ab143a17943048e891b1e4b9c3b4828b0b2616540e68d871ad60f84069800a826736342d5821506f902de6c680b7095e04ca05bca15016e284434484a70d5a1b34104437d86fa2872104c20914290df616789ed057e35d211bc133142a362450f848f092a28445078d8d0b7215dc68e41339e3604cc50782370aba3bfc2d8837c8abb36245078a1f231a08dc6c685b9143e06847c2896510421ddc90581a713fd08de11b82e38b76363211bca1d143236246008c4d251e284464289ff0c1610346c793ab21ca35ac6c3857f089a160c4068d8b05c63f5c6c141339b1208dc099918d143e1a1c63c4237846e0df6513836d1b0908de2d58d8c8267313450f8a1d046e19dc099909f0d32037440a85431aea3a9c27e8637233908de5078c4d143e300400789ff143a17bc2748ef1084e27b205bc52710f6112c05b8d89090e283c2818d8b1bda146c259893b09e240346d482930aba31740dcc6cd0b6d02de22585270372363c951837d016e08262028a1c816f16bc50c83930a4640146c380b703be160410482371ad50df60dc92a31b1e0fd41f88d87080a28742d78a190b0218446b58a1b220a449a0dcc1b907f24a8a0dcc6070d4a112c293887510f24a8c2028a1d0c7e16bc31d8d751432439406991a3200a361c05b81b903be360c1be8209051627fc9df875ea547140c6c5427f84fe0b3a87fc2b921fd069627781a50a86073c17c4fad81763eb294ec64f07820c941e1529b8c9e0f02948c315053e439a740ce8102fe4a7a648d225076e10fa60acc15073e3242947c68b18f1318602a805b18c139161f683eb1c892ad61ff8401156904de16f804d042204dc64d4f318b5a1aaa4fbc9f705723cc24fbc9f7057e294a709d33b1c254a364d79289150541361c990e52099384e50f8a2d147227f42068e12a5130ae46cf526b9dca0b7a09bc66b0ab604da933cb3527962d2a09bc691026e00ba4ddc9bb073e0e947375265842e3072926c27313ad39d62748b2881f30c4c07c444189ea12ac73a8c1d06d211027afc6fd195614920b3cf5f287a059a2aec68b141e284c256855ca21317c43059108a49717c4884d1091f15157620b893b06d2157266bc20119ad48be2808b3a8ea315943a85219863e25d23a8c7511fb5059e9ec8166a42b19c4a275211821a083467c4ee58d161b3491c86ad02821d02690c6091a411d067728740a407121c2498a10a3f74adc8e94c5d895a0a4c35e8c5d082e499a104c68b04120c028f9d08f1a4107c67748c6d0a9e07c285fc64f078d400680086c8824313e40908439217d008e33884e9004547c630091e58da2194289bd1372645478e2f68532a2d713942748a8883e30d948b5412f825e07c40b24ae995d22f841ff8b60a31b46342458497142110862fc8f9e82c310849e341338266427c02081609a8317f46a09012a35735047b84ee59d560c1a318c0b7017218c274cc0bb055a0e342d44d3388063a622c1c7e51072160a563c55f158d08c679282309a233b9401748c589e635b4462410782e6041c0d848af983a22ba62acd3318aa3442699c1c3038e34ca72fc6111a41374672f85811ba1387612990e6990748b497348e5a79a46ac8a548c383d2501a0f3c56903cd109e129937d0c4a439a0f3c42703ce17cc7c2881710421f643bb856f06c2230c3858f3891871394276927b19064dc44c047238bfa40b412988e4884f003c109867701ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ce253813291b71b3c75048cd8d0e4b6243dc5f11f1521e61558b6110f226b4466831d1502085443d48cd85562d847c288cd10421ddc50e8879135a085454082b90a2e312456d48cd85562d8443c89ad10f7312411a487985562d8418f887b1696139c0f48fb510f2501c5a9894d268e28d243dc87b05562d8418f8fb509d613845938643168121ee46d8879842a17dc5404875840e4e0a3e8c505018d0fa608b8f2685570aac79589ac85571f445a583e905562d4c33888e7062207a443a8adb1e36441c5938a35129a3d846b980c70aca221a43ac7d1169607a427382ab16a619c42f994a4904f0c4499991fb25c2209a3e8c4af0d9e0aac1888eff0d5a1eb634385b68def0c4462643e987d20c9c56d447b882214143fc43e986461a2c1878ea320ee0c1409286f307d23c6c59343e99696031c2818681090e10344d9845920c21eb44d687d123f90aae15583e906461a2c1888303060a11ec379c14105bd11ee96c946a87d30aac345831107d2512425392d9143a2d64379867f0d9221043bb9371042a2a021f4c2ab1d462d2c0638f79107e1f4c42087770a061a2c170831107d21ab41498a1d090a2c9c9b891fd1ec2499c4a8893715021bdc4d68c3b08f6146c66943e985563a8c5a580c71ef220fc3e988390f721e8c28186bd10122c9c2438f6112a247f40f180fb135a0fa40d88177168120261888f1a8de713f435e86cf1696140c28080c716821a24253841d08f21e3c26742ab85562b6a36ac6871e610aae341831111ce3cac7938f1b143a26b408c8109042a2c9c193831f09d6310465c8a810ce6221c15c91dd018e464476185050c0e2d7495d8b408537155c2d6868725a230ac05d82ab071a455210ec0c70d02087430386d516b61a643b488171e960a6a36ac0c70d021b545aa8b510d32205c40a8f4b1d4e378c96e46d5843a104c30380c70d02153c36a92e70de63ae428288e90bce2cfc9608b488dab2d7c8f98622843b16e410e82b18616395a14dc323169e4c1c5ab421d818e1a0475b8699102e1f6410e8b4f23662d5a10ec0c70d023adc34c881f0fa6205c3dc87d910ae16e43088b51126629fc10e83230d860c5c18a8169053637cc5a48f9923fa2cfc83089aa853709cc8f8421d94c647345a4850525822cfa063c29b0646087459881d7165e0ac446682df009a438c59a80c706363c640778623166617e44568f9f133642e430387691dca2cda311c6110bce419a063c29b0646075c59782b1043a3214598824327ea031c599429b843a2cc40eb8b2f05620c5412193f51cbe2cca0ebc21514ea0a6c0eb8f450da90a6e3118a11043a2cc47649371166a1dc447b881905351b565088a7505720ac410e8b31159e42e411190c71b75075e10e82b1042236bc16f862314220ae418e8c851662233418b80ef1882075c8368ace83af0c5418b82df060246446fa81d71892181c48e92bb2841188e50882b905620c9c5678c491e3626844ee8b1a85630c2c10e8c8514222b3c1888327166e003c34c87691042181c3bb937114ea521469e81e7165d0a6e9188b36843b0ac41918a11043a188c59a8b2f0bda0a6c30382c325850ac610e8623166a2cbc2f682b10536181c81683151666090ca1d8f4b10021e645084623843a2cbc14d86070c362ccc2f08b370cee1da434c8323102e3d2c98342b194ea087459785f50536181c50882b1166e178459a88091f151786343859f8b5e189a158c21d165e0a6c34a859f0562186c59a421d8536181c46685e10d1e284410a8a750572188c59b92ff1f2e2cd410e85ab1d7a4a2a311c68f0aae16b41868f310422086498886bb19f215ec76e93328bc3178459a82150c461b5459b8a7514220aec3438acf0536181c188831d0d561b3c59693bf0a5e464a404c31d100220243aa87772612423c9b846d58bc22cd410a8a750536181c9d790f51421188e2f08b35042a29d42f8829b0c0e16b45088b37275e411a2f0c2150536186c3118e5a85634bdc599429b94221784567829b14ea0c7415c86d50d0e0ac459988790c4e2cd43ddc3272656463c9b842b18bc20a6c53a831d14220ae436a8acf05622cbc33885f5064e4dc4761876f0eaa0f448a446d5959e018c59b45e194221a3c36a85e1166e1eec2fd867710ea24342d5821d1f2a2cd22f0c6d5119a0c3440682b10bc2004c10d42b1856245522f0c55f005a4a6410185e0901b0c342af868f05be525c6a0804d196d1b565088b330daa203491c85ad166a0af4597480d94222cdc4068a750cee500c8fa8b350b562cba36acb330daa2cdc7c288170fb221d48d98b2e90eb1a3c5088557042a168453a821d25591b5618692390daa2cd214dcacf10ea2ccc0078b370d0e21e43138acf064e284459a82c30c120a6c71590b922f521e65998a110b5a16bc5978b35146a20161618609100a4caa43ac5fd0abe4f8c80982071dc647bc59b880d901a4df4007480d8d2a3e1440b87d9042a2cbc3dd91b316651eee2cf8b3514222cdc5978f85102e1f6440e87470f7629d446690390aca35ca3ddd1b312662ccc59885f90d1e243410e93748b3f2cdc5088b2f0c6608d42de8f85103a1b941a086070c1618245988b330abe1a3c2d0859f043a3b8c80985fd14ea0aec7cb463b95560ae452046298bd248822c1ce2f1f69160631f8273270515fe2ff83570afe) (ReplayFast.packedGroup 6 0x26c93b8db7067e1b6c6e6406b81ae35ac0e080d91b76016c1f0818b017e01ac20492770c66372c6e682291b6e52240e88f69013508a636d89910451074606b8d6b01aa311c0c580072831026e0c580d91b7649dc6e683e1017e102431980d5188e203c2be91de80d7035c6b580d5188e062c05f879d1ed209d406c8dbb01aa311c054828d050e37346db85d507860cfc407857d0e05015e02b806b1b8a0d3c04d8cb301b2074204dcdc900ae01ac6e2834f0136311c06e81d19b760a341438dcd0db636da04dc06b1b8a026c1f080a90b261bac3e183cf1d8e07446e04593831645422c6c3cd19650e5e9b0865280d70f341e58cb31b8203646dd828d0b19015e6e483e100ae32cc06a80d901ae36ec0358c471ad6062c05f827580aa1e743cd86ef1fea0004034406b831602fc20492770c6637346e5859323bd015e6e483e1017e02a403a806b1a32015c0e587070f960f3c1e68dc11b8a3b1c0e8c4b30a16112c80b406b831602fc05480a7014209d46b580db03a2311c6dd8033072e01ac37a83cf0f3e370493b858d9b9a50746e54397988e36ec0c5936122a21bd43cf9277079e3734a0e8dc084eb09d422583968a3f0f346e24397879a3b8c6e242759b92070403a83e1017e147c0f1818b119223442348542831702a41cb8dc707520e8c1ce8c471b82370c6e580dd01aa036c1a3941d1b7632cc6b5838d1b9a14c4225828d031637240e0882b0b1a11bc02b8d1883170e5c6e383a9188e03746dd839d1b86372c1d18dc1283a373414683e301520d1c1c6844b01b635ac29880d5196601d405f80a5200e346402b81bd03163ebc1e68cf104ea37121cbc3971b9516361f08075017e147e3e383cd09663b1c6e24397872e02a45968dc10a3e163480b418b83163d6c7794b2d874a311c593c0d516370f3c6594b15879637121cbca511b8603541cb8cb31b822c546e543c98baa0f242c59174962b01141e68dc515bf0d247e04adb8dce372a13ac181030a355c0778274959f0ccc6df4ac5a2a2311a540ccf1087a1b9a2c0c63f001e4e0c2c08c4f21a61bf465583c1217200ac86a4a758f360b0c3f14639a0c218e443b4a598d9a44ea4f2c7771efd1aae355911d2626484c35989e521fe090c84b4a2785ba37d2508c24321fd208e34283270c164642355c82326261aac6cb916b2426426400746ab8d5645aa411cc4924251aae98986ab1045279683192129047208c10a8eac9343083c10b913e90473a2c411868b09b2448c909830d1a661a2c999804d2421208e6bb92128d5745ac26c94008d531a2c18685b70d55174e34386a88853268441189e5063e3f142148bdd142218042e98a2717ce17cc35c920d0e620c8c18b902d02d248245f8902304860f347024a27842a26822e9c9a10ce2174a214c9a1085228465f9840116b526864118fc5158a208c4f2831f14b20ae44d08bf314222e44513876f0eaa2e7a513ca59286e349c58a4a1194b20ae441189e5063e19cc50e49a1958a28445f3882313ca289c5c886731341289e2ff940d17ba0ffc5ad4a1d8be214748478eb29423296415c8823178227924d6c4f90246344a411cb5b10460ffc5ee495382e6261c6c84823935a085456284f7135a02c45f985f114b2254c121831506360c8c0bb9371179e1db426f8ea7052a208c3398f211721254e27b89ad01622fcc2f88a5921fe13dc4d680b117e6254c1919063062e2f3c0b98a110ce62e440918d0b1881284618e8a5905863ad24d6ca5917ce19c42f989ad04862844562831d057243fc75a9063179d28461218be714b210a41298bf317e2515c1618c25287526b65f385f30ce229644a9831506360c8c0b4817702e62f3c26f90c9176a3c844d68b91081e0a54562821308522fcc1be8bf11a7a17f44568c628b830ecc2e04823976a141480044298c021b442148323143a50345c88673205a0c5c5f8816909d217a440887b7262e458c5e744298da218042148919172110a621485d3842a2f9a214c45b13ca13ac214867108b6279418f8a110c0e208c2f985d31a5528463688601281a2e443398a1d0c9a0abc360916309b22f3c2078a1110521efc95f902d17e245c47574a1d863e40c44f24a118be617a45f3948517e127761268282936705f467749ad86b6356c41149a1a51229624c7ce1d205a0ab469e4951806218f23e6c3ad0f9924de340860925911c6e0648fae88a739542298d368dcf15dc1b643f797b22bc20fcc6d10a8207e479b81a51e4d07e60a188130da2150427b854303c6181c4d781f928b62b720fcc6d10e36204c0a18b290ce6150427b89af063e287c27784d90a86078c18582df039e4a3418d8317042a094c19190bd106d050e368871b0a8607e4a3e836d028624da0fcc6d10e36150ca3e821504322ddc38685ab18ee0fdc37381f90e0524de49b836d15e1204e2a189510da215043038e331f1e042485d8813062d25460078951010207e24a8c00f0c3e439a49bc36d0b72164c63b47858dde4542373c019004e2ddc1b786e718ed050e578814318ed0fae5bd835f1685050e06286e722161a2420f814308f90e662268399226a1e143d9849a81cb061c072807700b60fac146809f0e2e028c0b649338966146a493c3471fd924360c28cd4920f32cc6668c1b1c3e332a474c02b005a43dc74048e7804e2c3a472c6b723a9)) (q (ReplayFast.packedGroup 6 0x1a2401a8041188d00d66e48dc70a56371c6e4844b00d6370401b83a7013e35ac24d813b0f62346490787110069027e296865d2831026e34a8dc700d6370404f809b1ad5027e0a6813b188e34641d3844f018d026e0358dc10a5a0e646e18ee3162901ae08e8ada80af05446b5404ba01a0592022c005008100d60ed81cf1aad00ce1d28155188d001e23082251b85001602b80331966036406b8dbb1ad6001401a8007159d00d61f183df07ba37346e18dc508d611c48b34007800a00cc659809b1b82012c0228dc700d6311c06b8d6b0a6203646dd8057000e3e1c31986371b9a372c7eb90f30b15001e002844b013637040198cb301ae35ac0358c4700ae0284001803519e2001c6e6809f1b86152468c847508da0bea04fc0050896026c6e080331966035c6b580d900d6311c02b818b017e11cca0e8d1926c606f47aa40078006001c0008005089601146e380331966035c6b5853101b236ec02b818b051a49dc0d5879d1a323da4239837f1b85001604d8dc1008a371c0358c47006632cc06b8d6b0a6203646dd805500ae062c05f80a50142027c6e183df000a3734146863724ee3d047c3879b1a32000401a92270faa24046788dbf037603b417f8d571db2087c2649388800b027c6e183df006632cc04d8dc1009601146e3806b188e035c6b580d91b76015c0c580a901865064036800126c203546df901f200a001427786d10a95035602a922714e9030e04f8dc307be00cc659809b1b82012c0228dc700d6311c06b8d6b01b236ec02b86f50f3e1f8c6e58633159e001605480a1203e3eac962858b0992001204fc09b1b8202a480b409b806632cc06b8d6b01b236ec02b809b079637141998dbf2172210c7714033814202a402b80a7006635ac64a8dbb00d6311c03a805509fa062c05f8c03079a0f441e983cf1b8a37041a492e5254a16fc6ab809f1b9a0f8c146863722a21bac3bc87d50c32071433f8f7504ca0624412409f80ae0f346e283cf1b824b942df80a10152029c0198d6b192a36ec0358c470316046c6db828704c2091c124403380d6311c01980451b8e015c0c5853128321bc439c80c31aae0f3c6e083cd04c501ae06a8cb300d6027c6e1805701520d1c1c681ed1b95027e06a8cb300ea036c6b580dd1b7601146e38057017e2c9c6e083cd1b8a0d249db92a50966355c0c281bb013e41d40b68cf101d202da04fc3df00b61c9438b879f013e0adc7cd40e588a202de09e8d18808b02dc659804500d70f3c6e0404582de036c6b580dd1b7602dc659807500d6370c1ef805b00ae02fc0548045079a37141a493b7254a0dbc2598d57087a06ec678907501ca1c5c6e6809f023634320b7c0a10152015c053806b1b8602dc0b78d6b192a36ec6238cb303160f341e78dc51b820d240e88057016e32cc1e68dc5079e37041a492a51aae4b9426380a10152029c0358dc302de35ac64a8dbb07be016c646846308ca19b468c85d10386346c6e6416f9966311c11482250e421cdc1e78dc102de09d606183cd1aae098e9dc8dc482df149c88f84b3079a37142658d57030a06ec0b740b780d6015c0c580bf01aa311c04d8dc1016e01a401a8a811b9502de02b806b1b86035462380d71ad6089406c8dbb07be062c05f80a90dd61bd43cf80b70812149c19990051b7d089622584650a92346205bc78100ae01ac06a80d7013637046b580d91b76311c6e186330c6e37346e583331b7e3f5c2be858b068610dc8538dc48137035c6b580d91b7603546238dc307be016c0c580bf0152029c01b8dcb201e01a42be86eb0dea1bbc3cf809b0c6618dc6e68fd70c5636fc0df9325079636dc2ea8dc481371e047ef844b01ae35ac06c8dbb07be016c0c580bf079610246e28527044a355c03b81bb282e52246e683c91b6d01ae02b80a91b9611844aa90aa80af02a46e480570a56371c0358dc31b960224062839323c23bba044c46708be34a2035c0a5014e02a46e4852f1ad6321c65980db188e00cc06f8dbb031601ac6e28405079e02dc6e08dcd069245cc14683c301120b1c6a4936081130f3c6e08dbb04ba09840438db700a2080c3a588c50aee4d8c325897280d714bc6b580a5014e02a4643858c80af372402b8dc300d632cc0448d6b0a3e026c05bc0df1b76036c62383e1031602a41e7811b1b8236dc1a483c30b7e02dc123c7850e9d02de13082870692016c12381fd197e074405b81c70396355c0798d1883a31bbc6a48396831b04ec68c408980ea016c1f080bf038202247b58229188e0f341e78dc51b82011456f8dca8113026c0448c4701ba36ec1438db70a3e046e1e786db06923702044c1c10136181c1f080bf0152300c01982290df61f141e683d107a60f3c6e28dc1069245cc36d84b31b6e046c28586812222098c0c680888137373404d8dbb01ba311c06f8d6b00b6062c0e8860f0e321e74114c18b0f0907466238d6b00ea062c7fa86eb22a1026e03a805b03160a3431b92771d9a1e746b586ef01b62b12035c0571b86016c6e4818b01b2035c6dd8d6b00d6371403d809b1b9a0a3431b8ecc813737146e483cb1b82371403d80d71ad6070406c8dbb01aa311c02d818b03a236dc14386df01363b320e8c04b04ee1d2c2bb8dca813715f431991de80d7035c6b581c101b236ec02d83e1031602fc03586eb0dea1bbc3c0879f2912) (q (ReplayFast.packedGroup 6 0x144c29b8535041200ac0f68b2b065e05a427e857723b648ac27a84d903161b1441c87b903464a9c19384bb081e2bb20d1cd8119b2287c609928c833b17fc36886c109de40c418b91810ab24fe464d818d0b0212940ce84fd190506762408ec71026313a0c6c5ff0da21b0427790310ab2476c27a857b1e1205fc37e8650831716c4251418984aa4a120c1c3271e2d05b6101816c82df16bc324416d84b64ba474941298d02140c20684870ce6430c36b88291f623dd40df80d10f5e0f8c14c8f8d08b1046e9158bf8820b377c3618dd081ff133474f40f78ab2509c107821727fa0efc01740eb881e060a074ccc71ac240b2072c68b26510356366910a8187434c948406d811a0a0a02dd26b0d16085403686ad0d5e1aec2db80ff104e016a036c68b05be05043a084a71cc6016e106821305be04246be851b0c2a49ac34582152882245467a8cc900b601b4a1380c30a8a3d9401c8d0681872c8415582bd164901b616f8f2b0d160854a20926b0d5605540a08305247a0c8c2ca880d0c422c84a298a35055649d44cf405b8d161abc0a88155028204aa027c05b00da0c34935804e80ff4d5c634404f9706013c544806d00b60c3410a8b7d041a1a2c51288f10d5601fc13e80c3063e26d4829864f1db23082061c2c30bda4bcc3a1876f04764e647bf40c18c0e464205bc92d0009027e618924300a23f2a036c04f151201b4139929081370c7c773406d80da026c04f8b83009e2a2410a8b7d144a17b43388ae3009e2a243558683064e3dbc93a8b81131e26d204fc5e100b5026e036805b247201fe5c18a250586016c0368687009e2a24478807f042a3cdc999830d041a084c67090d702aa3ff41cd8b1e80ff2894161805b00da0c3c70086a5163e37f403f83a918a624ac999407f845e08b4a0a80391bf20e84629406d944a016c5bf806d0d9a2e0c161860b01362b8c187807f1c06507c700409b96fe4e0419382ee80ff289402d868b061e4ea4764406d80b601b40278a89061e085493586a880db016c571892d270201ae188800480d3181c69e405b809e2a2402d8b81170a08545be82911fd1016e5c2804f1512016c03486ab05b101a60278a89063e26d469e83fb2059016e10a8b7c809f17dc51282b9009e2e14337805b15c60c74355926e809f013c5c18069144a016c57186830096181c9124069944a0ae402d8ae3063a1aac5be86710bea49ba027c6ab0c660c44027405b80d6016c034806b8bee2e1418e86ab1f6901a618e86ab11ee48e45be8c8b16fd016e5c186ab00af0c3c027c2bf063a09741678c051439012e18e82b9008b0c9c8c84041a1fa0b7a01bc77f0e1e041201ac5af14b100ce1a783ef1dc63bdc0198c81241e05fa019c34f07de3bdc3c78ee3010600a400d80f708fa2dcc78040218996320401593a080230db47e4904a800b001416f400780e210fa002c033000e149c0c08021196606a40d18d6b1aae06ec0028dc101a207ac39b86ef0f06311c00881551b8d00460038021196600146e081a91ad6068c6ab81bb0a4e060406881eb0e6e1bbc3c18c471ed2004401a8dc301ca3f7a01acec7162900460028dc1004232cc0d48d6b0346355c0dd80070a4e060406881eb0e6e1bbc3c18c470e6a1c7c25993bb016d00160108cb3035235ac0d18d57037601dc0c080070a4e03440f587370e761bbc3cf80051b86016c1ef8faf0022311c528806d08120ad47f28dba802300146e183df004232cc0d48d6b000e149c0c080d102aa371c1ce8010800b001401a900d188d00d60108cb3035235ac0d18d570376001c293818101a207ac39b86ef09ee0014032803500da0a0481890a31fca0e0c9b14035868e0ea46e3843d24ad008600381810a4e0f3c6e08037188e01046b580451aae01fc0108a5107520d1c6e38c9d280900860609151006a1bc46e48739004101160208085000e13dc8de4041806e0f3c6e0804f0302001c0ce8d57031a010462386eb079a45446e283a914a20d246e382d71dc5010638e8fcc802302dc0de944508a200443994037879e37040028155027a053402540118f021c441bf8011025100d68a886f10e7209d2003c03500ae001c019c06b1b8200147f38b1a800f00d4003806b1b822c6c019818103c600140d181ad1aae00dc03b81bb10f205540688005188e01543c186eb0de21ce40f583fd0faa0a1415b82d51b7500de92e8f06800f00d40358dc1023a12c40a881551ad6311c0208633008a00dc06480690dea1e7c00387191b9101060358dc1006a04740aa8c47006e05446b580c902823464258844b090a1aac07d804500d21bac37687110efa4e6c40d801101d601042b48367085e1ea440f869b15d1011601a806b00663702020c5bd1b9500d66e3811d006a01ac6e08045188e0e9c0208d4d000a026c08a81e7169a26bc0f48d6b1cda0be204dc11d006a371c8e9848c8083010408e806b006a01146e08dc7188e0e9c24686ab000a300c08a821523a6023c57f8f1719660c9c6df851d218e21e46dd928b0572099c5738a1e808301ac6e08dc7008a311c1d38115042a1c2a01ac06b1b82001401a809b00820f2c6e283f103e63824291409b806a1a546e3806b1b82001422583a3008a311c3c186eb0de21e0438887b31fbe126c6e1853108e635ac68c81d503b607ec0ce8d56806b1a540028dc90136) (ReplayFast.packedGroup 6 0x6167128e65066636c20bfc88b10f1050e190814282af19cc937414b861a512441381b902650406188883081c31b342d785f90c363ddc14e86488197182c96940b18aa234aa04ac5ad0ba500862ff8ed5012a00842ff82151cc6003c4748e1a813316c40d04095a81e06742d585b1020202c40108429034202544f389af137a27440d1835f0c521fbc3d280ca812b06742d881a1281e3d9c2d58429004202641bb817f020202c42ff86d101c2052c5e98b5f172a0dec1af86731772055c7218215012a42947a18345090a0e842409181182d055e0ce85b10042085496d414b8bd2052c5bd8a2d16ce2bb20a5c5e91ece052c1f5835f0766287c3f38adc8297055c0a580d91605052e2f486110aa60ecc0a541578bd218442a986e11486052e31492d702961fcc0c3921681c306742d885ab0132503c080802101c1052e1d98f43219618a2070c42906ee03845af837b1d622ee2070c31f1ece10a41bb80e11d6233ea070c5e90c22154c33f86732222423c88940d98c224504066d3972371032e1a280c9890a150a04cc0b10202067404c80c90a8616ac25281ab07250326070819d020202c40c580c481330404010809907b60f141ee9002813306742d885ab035210a40bf81010162008404c863f0196150c064807b1cee1b842bb88b3283e26ec31088f5035a052c0ab82390512088c61a8f8d18590326058817f033a026431f80cb0da217fc0108d530c66149c63f81bf0aee39aa04cc19d0b56040405880210bfe1b4431985270a8e193488180d9037603340648099035a39ec95c81bf1cdd03366ea80cd037e4ae46e940c9830a15dc29380c91b3603340df4185923a1e2a064c0c900aa149c0df85271cd60f1c1e2891d1fca00ac05c8cdb197642ec7d781851ac906ee06c86d10bfe19340bf802118fe4ae47f2845481b31b442ff864d016204048ab817f03760f341e58c1f18e6036480a41bb804206742d881a91cee05fc08081bb0aee26ea0ddc0b1033a16ac01085b1035239dc0e181010a8612940dd842883870e942bb8e72837716c45d085050c222f4a065c0cb188a033c62b40cb819603246bd41ad816217fc0e081c70396355468b9031230106a60d681a900aa06742bb8101016217fc36886330a4e455c0e181bb07ce1934066941f038a39ac7058dd31b3601ec11c8289038246bc3af8cdb04ba48aa0e2c0cd07ce06fe3c183a51fe506ee0d6819d0aee16ac010863f123a440c0dd878b1baa0f2c6e941bb816206742bb81ad037e04040e181c10375070e73783cb1cf506fe6d283cb1b3506ee0d6819d0c7e39fc05881a91fca521c010891d197a01542bb86330a4e1f543cd81bb1d0e10220ddc1a900aa149c0d68fe50042247465e8101033a18fc73f871b01620c7c1578543090a48d416941ad804217fc3688d53078a06ae05d80a9230d06a60ce857702fe00842ff86d118e606a46a98fe5075506a60bf8c7f033a15dc1e58c728347279c1d989d0833b00842ff819d0956068c333857b262a3c2410a90311d01068e2ff81a3033a12ac840866c834717fc2ab80210da2085432886c1076e36aa0cec0b10202150a0bfc17f0bfe1b440388650831b358c4868d8c82ff00842ff85ab1eca01c476f415382a602bc2924101842a008408085ff0da23d7c0bf85ab031a18c4326418da94219320bfc1011ebe05fa0a9d01f18b504060108e6302a6063428a85130bfe1b447d28571123a0404948418d8a26008473181530da217fc381864c82a71a3494585570b5617fc0c686ff210e054a0c6c0510aae0dbc98a88e68203326c29240e18bfe4a1a058c5ff0da202c429e853703f21934010891d042a3fe418a407f8cfe4642010c2190da201fc1ea8ed1004217fc36084ef203e52e40fc40d382aa0b7a03fc18d0b62034c10a85ff20622aec108818d0aee1b4403f85ff0c9a181c2d8878d0042034c0eb9031042a1c2c9158559236a0e4c9fc80e11f0a20547538101033a40dc2c1419d9f0a2064337814389da17dc36c4101a5ce4b5427e8a7719623492070ca83135e021c15c8bf92519034e368807f0bfe0404981864d031a008429e853509ee1e342ac91b507264fe429385771376085491580e1198a034c2ea8f1881a748ac62181c10bfe156466b88f50bbe0f9c06982dd0c41034e459828900b2034c62182df02962a3c0a18313156647643c44143982a328c7d741018da222e403f85ff250e13bc03f86d1004215648da93f90202050a0c6c07f02ff17fc8f2407f80fe037e00d801f226101fe368818d0ab218fc1ea93830042037c77185b10b5617fc1da90310c8216fc31993f704a61b0465582cd0dfa13bc94e80bf0a4a21b48b983c10d2600ac185817f05be001463086210282075c2298c551c8a241c14b80750faa1c1437587c922a201fc30c418d81be17fc2ac857b0da2246435140df8ab217fc320802127f21b447b88c4f0c3a18fc2bd807100a23e9c0c680bd01be22e427784f50a4a42047848ffb1b720c5c993866505ee04aa0c6c5ff0ab2177c13986411eb100869fc8559193600840ce8317031a0c6a0cec0210bfe1b4436084ef2062460425284811d8e07e4627418da172358464b818b894a150a010d3f90ab2326c3688515264e2cac0c6832f033a17fc818855927f2326c28a93270042313c30386d10d8213bc8be866d0cea)))) (q (q (ReplayFast.packedGroup 6 0x1a0c025423189d210ca117d4130841082618e8208845b3124118422989ba3fda112c4f9046d087e2bc86aa842f125c94a420b883e11fa0a4c4f7029100fe624803e841317c481f41f38da23a120f5c55f0b9506c6028870c835b014447d417f819225cc3218a2b09d619cc0b18a0b063e05fc52e81e714a608544fd818720ae49ba0bfc0c912e6190c51584eb0ce613bc18f86cf095e0c4485186ad20e6178c2ba86870db2294c9228a5682c7058c7518a5d1f0a205c3d184b9146e03244b98643061628ac36e82de82c703247518a5d1f0a25cc52084e1111a0c2c16f8b6525d6080c51b83891b6503267bd8c49141613dc19381f502c60c4452e866f02fe3cec27e81ad102e032434e41ad822a06c44c7817713f6290418e9057105d05fe8ca8a5c82c73124007831114b9051625782a28017002c0a28f7a801705fc00581630be6015a0b1c1eb042a16c44f685f110f1051618881ea801707ac1888209141e25940d6817f0bc607ac00581330289002e4b281ad001607ac7df8efe828b031c00581eb142a385c579920302c63d840f98e4d13fe0c8c0a294b6841320240f541ad83d607a450a831120e505fe4b281eb02fe1b340d68209142a139c1058f3713fe1574a528af30ce2031c88b80568417259450a84e7063e07ac242820b018e2bcc861945d0ce227fc47b80568417129c0f5420983d608242f08a188413008402b831f227106b618f81eb03d2285401084af00ae3c5489c8a1882ff25940f5887902fe07a450a8ea3062227fc83988db0cd2199c3438ed3143208540d689ec82ff259418f817f042a015c3388209143613b49284209863e07ac2fe9347241a20dc50a84d9214507b612187fa82ff27b44b2808702fe0b3c08d8d9e83d7287c0f58a1b0bd207b4174896483db07ac50d85e9143e3e1440b87d92366015c10a81a102fe3a2443c41eb83da07ac02b91d1143d07b650f81eb00ae17cc9208a190abe27b418e81ed1e721a3c27484df0cda283c20b8a1283db015c11a895103cd07ae50f821513da19dc55d81ab034221e20edc21500ad074624780c6838f1aec2aa409f8bfe4a2c14d8369013d07167f590b91c6905be3f8925281e71af4328405782de2b540798a7b063a07b40e294531642015c46b8d390fee205c7c28b55038e1b345a281292892031a0e3c16f15aa07b40e2945301e629ec18e8d390fee205c7c281d082df07b40e381db03d6178c0b741ed838a13a459041db864e03cc53d81c528a6076a0f5c327038a514c59080f314f6269c2758d3903b70a5450b41c781e629ec8ee8a16838b071c56a83270d0603cc53d831d00ae34e40f589a7291e021c0e28b550d9a07b45a281db28ba3cfc28180c683db34e427a84a91ade44641888bfa83d703cc69c81c715aa0c9c3418a7b063a015c27c83e916aa19bc00785f9260605bc5a284e51ee9071e02b81c516aa1b3414941c59f0a206433b866f01e629ec18e80571a72050c7c492ed134e139459d8b45064a253a0b7c0572062071c5a240f3838a2b5402b860111b20c9c0b78b55001e50b412981eb168a298c0638e1d20f23c6405380bb0c3e062c7cf9497009219ac3338565152e26cc0798d9883d7015c00781cf88b6073a0b7c1c500ae075c02b86cd038a2b54193860116a205bc4d393a31ffe40a459d8b21168a0ecc8a68f8121e105be6f18b5100ae500426c86cd038a2b5419386830c020c7c0ed8b45281a458ca298b3b22223b0c7088607055e05bc5a741db864e441ca2e945309e248ba0ebc98f039f40b48328e1c838b073c02b8b5503ae4d1c0e241d796a2015c5aa81c50646378c0eb831f0fbd075e33b86991032205c33793ff25da269c8308b3a839f015c0e5c30d24d5071e28180c709fa3144917405780ae2b541938879038e269c0e58b2128a613ac2f79275142d072e02b823510122d520e3c057046a2d541f494531642015c56a832710f2285c7648b4f038e29ec274851c838f2b541938683084e35dc5a88b3b26560ecc41c904f0f72090c923878680af071c75181c710f22d140e7830d0396015c50b82df14f60b0c07d8c49134e0c7c8c2876f0e523c440b4831720f221141918b51180a50e20e3c87916aa071c2028b4483a33a8c5aa41cf89ca2d120e5cb4503d21f7a0e3c8790cee073c0e881cb038e3e220e8c6770d322054753866f06461da480583750c0e2d3c5a8851d26fa29ea0e7c8790cee1a644108777102a3a9c35b948f039e0c8c3b4900b06ea181c5a78b511a5e0cd20e7d06109be2cea0e3c31d063e29ec4d3902d038e2d443b481c50c1221e20e5c879129a179416841c78cee1a6419188d920c2071c18a8b3b235a2c8448280c7093a45748248d5b069a082c64c41c789ee19dc19186c3038e1ad418e833114f6433422b8878838f418459d8315048613dc33b8699103a1b9440b8f4b038e29ec99188790da222e433b8699102e3d2c7a98b511f1212d42e241c7862a090c8308b3b205a3aec5a841c58c0247340e28b45206218043b486070cee1a644108777134e0c7c19a82af250d071627e867714c648bc0638c51134e07a418f904483874c0458641bf996a4d020ddc5ab158d06e62f4911a835b1a143058327226d06ae34c8817103a1d5437281a98ff6216c991419d8b32472c3d5418b859227720c3c25d20ae097418e8b1d22b1) (ReplayFast.packedGroup 6 0xbbe79582ef18922302177cf2b1272223c19382ef12420c3c45491dd09fa140c6288910861f3cac19382ef12420b846bb42ff8be24cf217dc32705df01dc03d8c891f024532174c32711610b9603a80790412255a16cc5c70caa1ae216bcfc3121d0b5641681b485a701dc03d8c8883d707aca1342d19eae152a12dd09b0fea1d742f3825a8557426c3f787db2365096e03a8079064209ba102c86f09d601ec03a91db0a9a15644a383651ccd0766304887a83930d944a3418f89e613c442c4189842a251a0b1c5e90be6256407b894682b71bcc3a04143828610a418693331dca050c214815b02c61a2c1069333061a36bc18381410b6e1aba0b1c15b028610a4999804d0d160c34167821b1f661d2c7e381891e0a081418191f7157a0c8c795905b1d460e1435586a90d76275c13e89f724a22fba0adc14308524ccc026868b061a398c10a8211026e0b3c6d7830706060774076813d028244fc661839528ce151428d8bbf04ea37fa0a1cc491f0a20843bb881f0fa6205c3aa815b20b619bc7318143031e00844ea87f70bee409c7168ab10ab207a464d81630679063e0c78fb509da25bc4c282b911c9063e2fb85ef1585058e0c782b91536058c558418f9466291c0b1c48f1c31056e62482151f0a056c40b87d91cc635cc7c78751034e2eac8d98bb082873e140a188210eee205c62481a7153628cc4e1825b1755050e7c2815b028607245b28d271ef9050e0ad844b1f0a20843bb8819102e050c0ec85f302c6124453e831d24c20b5c624896e82c73e1440b8677031e0c7402e926105ae0c940b1896f20c61b8a0c7c18f22562a344698984844f0c7413841d983e24a040ec41438cde293c55c937102860c8c83089da83b31f64136905b1f6a25bc8d98ac104b6278a0e4c8210eee205c3aa8aa7147e2f1c15c831d26e217d48c5415b9f0a205c3378e63041a084c624815b13b640bc0e4831f27fe2f8c7da825320f226cc2f78be482b73e1422588170fb247440f8815a83932f1c8178b6482b717cc8d9856f06b60d948958b8f04c6278a021c56903ce003c0ad81d90be601740f381c914f20d841ae8ab100862ad20e4c05d02b607241ff8a5e8393072427e81e707fe30ba0ecc227184e2e1c7e48cbf04a617f4816907903b21772113c66b082e071620c91b082b7056c02783650d56003c02e85690be631640e28a79046a50b45a3415b86f2056c007805d0ad208d45399353285a2c8a0adc5f309320d84113869c80bb0b4402e81039a4e079a02ec2d11e4a097416886770bea15a440593a51bba490408186991d72205c2a687d9286a15bc1ad8c4900ba146c34a8f4502b608d42de92d1177e0aaa081c5f5248209740218031177e040c18a42d18d5617d4169425b84b63e42166c2cd0be60b4416a83211ee50b5616882cd05aa25ac16bc31d05723e14138881685ab17cc27282d3863a3ce2168c2cd03ce17cc17289810cee13941bc8f891a4e25ea166c2cd155e0ffc02b42cd8bee49e470a8fb48107020404180ad015e3f8a164c1df1ab60da437f83812671077e08e84a1088a10540ef82c9017204c42408b8b08f9077e84e84450dfe3bec16481df03aa36f2164d09d1a4e3c942228b8718d50b1e4d78add28ba2d3215bc7931e7d094601685fd0ace094414e42b5a7b600ba155ce79074a323a151c5b315390a762ed947b0bbd0a6e9b188a300150a664ba81e914990a5e4ba910714990a4e2ad8d7e8523107474f42898aee435a04ec55f013a17542d44255900e417c5784231891248a2107c365249e08c20f8c1f1022f095433d848b041e19bc0078c490d32205c08b8b891bce26da08bd2f704aa122c0078c49022e26e418f85f319f90956144829116d63e1412a881685234bdc144c00f1892083c3378bad13823e1418f93ff102d083e144820f092e031a107c289041e0a1c0108b93022e26c47da8321042a2a12144c28700422e4c107811719fa08543b0420f841e0a1a0e8c05709320742143c1f10d2a12320f8c11d1f1e003a08bc1f1022d083e2428148822f045c10784ed09be26fa107c1170922238208bc4850d2a045c4298966822f1acc7f48117041e46346da824900422db208bc117075e1aac107c48510a5045e3558485273e045a0e8d29300ad045e1d7820f0d5613642428df31e46045c2058449050e12640e842878cee0d6c86e86ab090a19bc7e986b71d7e2ef2107c3af050e1aac242821f0512381c10792651e450a269fd86b31fd10a1e01283ae850b1f445a142818586277a13ecc051d8509d600582c310f109ce9fa891c84cf3c7c748426585be0554310413f9aa2393c09f8d0e84c744944d64261a0e61eb446d425b863a17d43aa848325e5038691c80e084ab17cc8e74249858646a201ec1770079016e186805a848f19dc39180e6838b125c894403d807a24ea0c3c0c9030e112c47b809e830f16c446e84ad0b6217fc24286cd0d5640743d18187233e0d6c10a8fed1921061e2d885ff0d9a280419382150c8e194418881c48193032452583ff10f104de676813682ff0c5418b82df040644140be804d1af9032644680c902c625cc0bf8a5d0cde079c5298215042208644fd84411456061c6cf417f82c6282c0648973064e05fc2578a4109c21bdc51b90c902d234ec99341499892052211bc4df216d03de9fc80f68097)) (q (ReplayFast.packedGroup 6 0xbfc43580370396214201bc1c90002213442582b9063a01d403c94370ede1d5413440099012058a000c0f70012058c03b807b01d2000448984e1006e013c04a872b0e4e1d9c3db84c1097a12fc61b890909fa196c3318689093e349c23e88b5024a421204ac16301ee0004074807700ea0c7c004891309c2219a01bc91309c200da000c215000100de18f807700f601d404a87868003000407480090312245c004831f02c61b3c02984f5006e23b20c4c00102c61b3c074807700f601d4270831f0312014c27a88f311421e1a0c4c31f09c201ec03a86710be600dc414879707b2014c1b084f5118d02563e08731033203ec79381628003058c36780e9001201dc03d8079012a1fcc3df820500020624270831f0bd230f20c4c00900f601e448b831f09da3812000c00901d2058c36780950fe61efc10287970fea1cc43f880210312000448f41898042180c00480e902c61b3c04a87f30f7e08143f5807700f613843c384bf0cae246447e831f0bca204204ac1630d9e002403b807b00f20624102906b0b9207140c98021012a247c254878711f9081603b807b123613843c384c1097a23e46b3890e838b01dc03d807920d6426c2e490ed122e064c3c386870b5e3c3c479418982c601ec03c87bf042a062483585c921da17840c941898012246c49f831f09c2096a074c0f7039201ec03c8863038a1ef43f880e910d241ac84d886b00422192074c1c901ee218c0e287bd0fe21efc0c480e8838b058c36780090392217c03b807b0f0e130442c885d09ea0ada074c1c910a217f4004883f2372094c30380e881ef00240e4807700f603dc42f8c8905f61ef442887f1031300240b181c9042a0c3443291d7213621a207bc31f09ce00240b181c900ee01ec03c902503d21c9c39787b70eea322407b8215061a245c8eb8e05123503de1748336806f01ec03a85f306ca252c3ca9182801300dc004816303120c7c27390250e4e1cc475381c505a6081407b894485a719c477042058d9a4724a1681930cfe094c2fe9079205a1314191912f0bb907162028036831f19c47f841898392062401bc0090bfa058c0e480f7001a24a42f98863063e13b4338807700f601d43bd86b90f2a1cc41ec819906b60d9407d80b3009d00363679162801309740b181c9031e1014004886912620c7c27685ef09de428c61c8ea30ce2222416988ba8013072403d80790bca41ac30487f50fe61fc47a587310f2e20040008799109500062f2800d0012000403b807b00ea01e418f84ed2306252c7028199080200dc1b3418f82c607240c7886912ae0c7c27686cd2802180427784f1126223e481286730e621ca435c85f3127e16c480e82d6831f063c0b181c5039201ec03c8205280213642778863063e381410a8928840b01ec03c886b126a0c7c27684ef1c0a1e4c4a241c58d9a1b3c49a418f82c60724272818f0d9a21ac2f48204831f0724272816300f601e40e285e9040a2174435850328021804931818f0326121c2d7901d0f463d74216835b25162192102c07b00f20c7c812872d0e621fc416c41c58bd210740b1868900f601e40e285c70a9a19b20e2c1c90fea1cc4812818987fe21520b1c1c910de13b40e2820512ba0724437831f00ee01d403c8163115217c4104875b0eb21cbc0cc902501f624e48a290ad1205058e0e2818902c60bba0c4c67103110bbe0e4886f063e40cc102895d039221bc18f807700ea066407d8f8f111e2304169c2c324dd0716102895d039221bc18f807700f601e449084e105a622a40e289590bca30f2169c07500f2082419987b70ea507160e4886f00ee01d449084e1063e0b4c8128939033203ec1778903243a19ac0e242ef839221bc03b84e1063e08144ae807b0ce61e1c3db948085a7072443784e1040a257403b807b00ea01e439687270eb21edc1048787097e22a4481841105a624441648938840b072443782051272409439387b705de0b4c49042ef839221bc1028939204a1cb43f8873109ce0c7c03d807905de251c19089590bd20b62190c72d0eb20724437831f00ea01e407b8d6911510bbe0e4886f040a24e4812872f09ce0c7c12dc6710be620a2102c1c910de00844a38205124213bc177895904b6115c45442ef8bf2081476a8920840b00844a386d1039221bc18f807700ea12cc27082ef0f7a1f043ac87f10e62426c0cb895903c64eb4481888f040a452445442ef839221bc270807700f61e1c25e84bf120613f42088d4f12210726795807b00ee0cc43a987b7039224841908f2b0392248419887530f6e01ec03b878712063c84177433380ee01ec17f8657097d072619887590ee63cac0e488a9063a0ccc4ae82bf240a4182199cf2b05de0cc43a987eb0042251c84d832512b10cc679581c911520bbc03a80790412257401089472292223a0e4c2ef1e5601dc03a8079039205dc84c89590662327c651845b12ba35c43048ca486633cac0e4909912b20cc43f8883d05de01cc046808b109213f4287851118be02f4460824d2509072679581c912410cc679582ef00f601e484d8947004241ac4ae41c986621ef43ca8f2b09be0bbc03d807508b625742f783d906b6098c10a81c912050cc61778f2b00ee01ec3c3890305920c862608910861f13cc0bb90970426254c1278cf7056a49648b690d885ff0c7403a807905fd) (q (ReplayFast.packedGroup 6 0x31041b94027811e0d4c1a8834f003e00ac013802d061631247fe85a519921a2c85590e5072602a47b282df1146039c2dc8215189e15d474a8bb72099023e185808e81d32c3c2ab821a811f023c7b280a917d20e32047c8a3011e03d40748eef0b3646fc2378fd11e360b7c09d81410a8625c2074c0f501d216e207ac8610d9a48e479b839108d2117ca28408f9146023c2db80e987220e3c0578136811f03a445188611dde166c91e8e6308de50fc7718f2b02f202a416f808f184103a645188610b7616f42ab859b01ea3a0a073c68b0b2e16ea020c5610081037685c80c281b70e4c8728e37017602a429f40d384e60c5205fc201009a33e205ac4af189a51f47b28941028902869758203161d0266841842c812b0afc997407b84263072037c5590f1e2c241c390e48077088c019c311016d000e61d8f650142029c05280a9017e037406d807b00de0b7c0aa813d000609746f5820320561d2c49390fc8007363469a8e4f0a6233540018181031a00cc1e68e4a800706f437c9445000600ec39b8e410e2a164480b407b9c8e3d9406d8d8d01ba38040698e4f073a002c16f813d1a6a0acc7a0407984f21d2a03bc17302c101d685e802122fd01ce4f4860913cd01768319190807b121401e4055863a322a01bd1410fca1fa47a5883d25b9002602c8055047d00060009093006e01d403980e70132205475387550e52002405a889d204a2132004c0950002234c00480311e4a0c541918f3b1c0e017454a889c80eb01d4073875501d101d603980e70eaa01d403c8209080a2272039c0e701321ee43aa809500ee01ec03a807909ea4c0c03988d31e4203a4104889b0982225a074c07500f2229c9c380c880e7025427a930300ea01e407480730ffa229c9bb80c880e701cc03a80790412227c1088219088103a6081800081cf0264106809520f2085412985fd0f7203a4015817d01ee077c0b18001012a01cc109820d183a19b42af81930cf215340734163842a01dc03d890b0982245a07bc0950cce0a72074c0e905be02541298f19042640b40398a97115e0ab4a1240e9812a01cc09187510215026640a8ea70132058c0748755016a227c03d80770f721e1c3aa80b511361ca407b884d204a34c444e85ef0042229a07bc09500e603da074c07b00ee1ee40b18787012a00040398215041a084c48b867704a640b483c8323136603a44a241638eaa23cc05a8215112902d603a8079063a35a204cc0010f22058c2f988210eee02540398099016a3ed427688591af205dc6d1831b04b220b205ac095063a0c7c44a909910b1026600085f3102a3a9c40c80950cde23b4976831d048e225204ac09502fe00dc40b87910132058c47c4099812a05fc2f98001001e01ec03a87d90f2202641ad835d0ad60f640c9854d09be1a3c6f4891a81331ee40c480b5013106260bf807700f6102c20b891b09be12fa04cc09502fe17cc000807b00ea017449888a506f2139404c88f90d3a205c3948791204a0f64434835b04c505fe15580948133000400784951a4e23e204ac001001e025403b8f85102e1ee4394893f00e601ec0bf89570bfe00844988c89204a246c434809902ee418459c90f71ac60bdc4d0417f82fe064c00080950cee182c2f790cd058622220bfc001012a24fc7c288170eaa0624172821511490256000809520d21fba04ac0950002003c0bf81930d1e19bc03b807b00f206440c48f850bd2205c2e387b90a9a197c75789171bd223cc69884e910ca1fdc18e8639113d0626000800f0d1e01ec03a80790aae16ac71c8189217e37bc672827720550626000800f00e606220c8c001001e05fc0c9807300ee01ec03c89450bd23e142e388170cbe1ee4757891f0313338c988417f80f601e42e441758bca1fda0b1c07b00ea17cc84840f782ea35e462040e98d8e402c30393e303250256000807b00f23d447c240379f0a0002004c0010d2a0682000c0090002058c18f803710e20c4404a88911d46227481281e90e5e1dd48c2926b114d0256000803702c60c440048077064e02540f181e9113a31340a2889709b213bc864889a812b002418f816300ee01d4074920a806f002418f800100ea01e404a803703c607a444180f70e5a1d6410480c9004245a413740f782c6002418f807700ea03dc43e84eb10cd03de0b184f5028900de04a8009063e058c03b8075006e40940cb81911106138427580fb10fe3a9443e40378e5e1dd404a803710e6482c00440e98ede3c9c39480fb0321025600482b9063e01d403c82690eb61cbc812803702c6025418880e90eb21dcca1b40e980ea22d445f8021006a03a445b40958572058c18880010c660b3c0e480752456330201bc009063e00040b181c900e601dc03a80790d1600dc31982bf04120b3c3ac8773066a0c8c1868d59060a0c0c0bf9180806f002418f8163039201d403c803701920ae4134875b0e5e3a8c957403782c61a2c004831f00ea01e418688f72472064c01b85f50a9e4cfc2b6403780ea01e444282b904d21d5c3ac87450ee608ec9cc833480130724004803710a1002604a81c91096000442682b900122164339816300f601d403c830d01ee21ac16782ff198237ec6f086ab0b9e428a07bc1c910960004426816300ea23dc91c886501d3064c2a787e0812b072400488590ce60004426816309b2) (ReplayFast.packedGroup 6 0x1fc4ce8b0d064607a418b8f9102d21dbc3948f32813f17fc07a80390bfe1b04079816d01b501c60e5809f00e248941fc80aa813f01c404f8f1508c2490a07ac6310c8d02ae0558071839616c43668fc301ea17fc10a809f00e20edc32340dba18a0c52038c0f7095a16c43668fc3013e036c07a8071042a1bf42ac8cdf1fda3c4c7848139062204aa07bc5b1020103d62d885ff0d9a192430380211a963f0ca368f270c4e202418880fb0cce1aac358857b000e12141ad936301ee03d421a87a11d4e46e2094c2990852070c11181e91339049e2f98143024e04a45d986010ce22bd419381411762003c21486cd029620e43dc813f174a052488389c327462e74218823716d1052e0a0800f08522bd462f84fd0292052c49789c2829704a45d981270c022bd462f81491daa2e740a08bb10ce20c7c270877b0fba3d1c4778b6882932bd4193812702522ecc3008671174a010c5df910708524e8c4e14141824e04a40eb8bb2827f049c22d8f47138634c45b441299466049c2f6812902862bd41938f7f063e270c4c78805176104be41e86e50f3104a651985ed024e1dc43b9877710321b947c28799085218245d885fd0252063c18f89c30286263a094c4d921462024355412795360c740948bab025e2ecc15f8127026f09c43b7412f825e2a6c0e58a3315ea50dc3b78a9b057204a41138baa825f10a409b8a9a82532a6c18e812900422ecc15f85f1025e0b3c7518af5095e0c444048149180a2da44e184eb24dd04be097842882532a6c0948429026f19dc5b18127946650dc093412f8cee28cc12481ab176104a654d812913860c7451982b918922bd409785ff23264e8c5df412f976610145d2412994662e940f48f910ede20245b4867327e5049e0a18af4824b0c4436a41178aae21d42d0406b844601aa081d03103cd03de01086331406061c50340f58042013c3198187144103b6129949b284e48ec94d40e78932013a000c001025103960008fae817f0004a0b408f800245ba03dc0010e01016e0008706804f2dc401240138616004c03d94a9007201ec1008e63011e1a3c2c7866d19f230746e78027007201eca0f82011cc61a3c2c7866d183a33e4047805b0c9e02fc19180e705be03ec0728057042a312474a40e5818e03941428b5f0d021ba2073c0392356313c2de40e5818e19ec08b91f9164a471459f40bf8d1e01ec01c82011cc6163c67c868f05be457c18b8c492841023e03d805b0072023c10a85b9041a084c2c78e630b49023e16f807b1cc6486c026820101d23aaa03dd1d3189200e402d80bf01ee1a3c731923d0afa01ec01382df1a4e0464084813d027606c4664808f0422008448a8cf5059e09d46fd8c531bf237dc91583e512fa403a047c0390b7a377477e808f024e1b0205fc2df1892009c03d870b01f6031c02d8039023a12c40d8848d0d5638f4340816719a20f5c6af86d719d101ee02d8039004e002c16f8215009a015c2dc85bd041a1a3c91e830301da398c0ee802f1afa332430a8ffd23564bd403d85a9027a0504624863f2942238c9ae81f9050e02fa02dc0e5042a398c0a5868b01ca0b7c026805b0606398c106830701da077400282150072009c005813d28ce312477285b71afa146c119942118ca41e4422919680b73a8c34580e51cc6083401c8daf0b1e19b403d840b004e085402b8035283e203451a82df01f6002c107805a81cb1a2c07282cf0d9a48e435691032285039601380e500ae00e400582e105be01343a5821b1f6607f40028ee50b6e21e413a857d1bc208ac147873f0e9a091412591b30fb220040ec40e59cc604dc47b82cf004e09d401c868b004e0864108857119f23a8c28d82331bfd02fe4d794b316bd023e013870b0016178c2ff85f900ae19c40478f392519023e6ee8027134a524447094591b4e1a3c10e403986160b7c69380390d1e009c04788791892002c05f8215288203941618e0081cb3db449e4039811e00e40728c490616009c0d380bf042a0b7c10e913d0ea235ca05fc2cf04ea3802047c027011e069c063803901ca0c2c69380031c9e123401086d1025e087406d85f9064a391c0a9844d1ca5023e693830b05be1a3c01c80e51c9e02fc10682152882390467a8f711a4e0c2c16f804d1cc6023c0f888ca817f00e41858e4f05be04240268d270d1e0394731808f0c2a12340108fb31bba4b4201cc0e700720c2c8a14039861600e407a820101ce0b7c67a804d021205040a88e63008243f405f8cc9161616941a88a8b22be528409540f581ce0c2c0ad40e785fa0c2c16f868f0d161a44333830b004e002c0aa811d028205449b184b106020a7c07382cf04fe085492682a281cf1a3c3458691004e0084368821d1172036c51440278616009a047d1d3034e08040208b0e804f023c0138621011e009c01c80f501ce0b7c09e8155247a038c07bc5b9004216ea07ac68b1f6e0c1a073cf650072474c6f6808f004e0b7c09e8155023a31bc536408f81ce0c2c0478125004e0144a5a8f8f01f604740a08fd90d161a3c2dc80f481cf023c1858fb7011e0c2c092802701ce39f476c868b05be03ec0a08bcb01eb391c63383a1027d039e3478ed91cf9023e047868b0d1e0c2c5e580030616009c440408f86160c1c7318ed9040233ca013c0271cc60d1c679834700520074731830b1e36))))) (q (q (q (ReplayFast.packedGroup 6 0x50443c80f902b605d40448ad882b70504022857d10ae104c046c08d182103e6022857d10ae21e403786b502b603e4005414180de011400b807100ae0504990815b863e26aa0a0c01700e2015c3388013008a01ac2be87f70bce05020a9c013008a340456c406f8026054c037808910f1054e03788790006005c8148149880a2b4a037c003002e4e8c0a98ad100de13f4280892f15a501be00b80032746054c56881490c2201c402b854f00de1ad433f83b30fd9054e0a48611002e002c038858500ad052600b857d008a0506005812580762b62065c5e500d605d481d406f801601140378ad90c22032c43c85e501f30b0c7d140cb808a2b64308806b0006005c03893a300ae2b441d990ce80df15f400b803b00150116005804500264d1c76481d710f10116035857d0006005c065807110f203e418e82bf028219fc305804500160b3c884812510f619cc6028c0d00de1ffc3538c091d4e302c36284fd089a031c8cc80131599050600b80cb00e221e407c82bf063a01ac2be841310ae002c092d24b059e303a07cc017019601c443c800b1d920c9c0098a5e819701ac2be801700ae002c02a80130076297a035c06b00160b842be803b002d022619384ff001501ae26c8003002e004c36086cf0d560fa468a400380d6002c0018879002e072c044807100ae19c42f180cb01f2312c56b40f98196000c43c801700e2015402b40cb8016000c43c80170396022430085f90bc6297c53e803714fd01ae00580cb002e13a427680f900d6022400b8b2307d226a207cc00310f2005c0e58acd07d22632065c017000621e40e58f448113005c00185e110f1000e0098f45001618cc06580890b6e0234001827f26c5023618880168113005c04483110ac6398c020408981f2005c34380cb011a004c7a2800b0c6619b40928ad905860c9c0a086a705be09fc5138d610c5a478404491ec8283005c34386bb2141049600b86870d7e17f418880131e8a0b7c9fa934921ce0c546ee804d0176189474c8fbb0f6903e600b8687038d032e04680131e8a002c31986bf0d76005c2fd879315b229fc02586071f06215a046c013001618cc35f86bb0bc6005c304808d00ae1e4c13a8fa301962b5c3dd8a7c81971aec092408d811a4bbc400408d801618242f187988117022c046902d2382379200bc0f9063a03e435a814902b6068443c801702a609d406586770d32004c1088219028217ec73086b714ee29f45b28bd1018d056e00981490282005c02b8235008617e48184153802605244c78140829303e400b80130e16079c0ed4141802e040e009800e81f3004c00b800f002e03e408180130469040e07c80170bf2004c081413fa1c208ba095c87b10b64c2207cc01700160854009812b10f200840d08f8510421ddc07c813f1f220c9c56981e9131900e610a8013158e00e209fd37101f104ae0058f8502562794410412b842a004c33b83270356297a00bc01710f2004c0058add05861a0c19384ff085205044d7831f247e01145af86070abe04ac9c18243027e40e487f8a828257005c0098add10f2002c1938141135e0c7c7bf876f00ae19c42f69107025634c45a68b430c862ca20a0c00b0026005c43c8141063a2a0c4c78b5f042a182440180568283005c0098add10f2002c19384ff08521a0c161923f232601145af84fd0c0e157c0a088bd1e8a49cc1424141802e21e40098add064e002c34182c3008a181c8c984fd247e2d7c27f84290bf64e0c45e825904322f44142413f827e005e009801716862b740a4805702a60c9c0a08b4d0a0245341638839131e1f643dc8b5f18fa0d6c73b826304522ca20a0c14902b6054c30080571e8e40c40e78141119626bc03a831f1a55056e0a9814900ae15442a78b5f285a10a20a9cadd0292015c3388a830bea0c9c00b8b430016137c14a414980422d3400b8b43034214041634017802e26bc0a48a830016004c56e8151a86e1dbc3aa814b85722e9a00bc1491506002c0098add286e1dbc0d080572856005c73a414980264b0456e8b4d029226bc18f93c10ede48540ed4149802635da0a0ce7509ca50345a6413f8bde21e2081c0570206010a073c49701cd014e27b8052827320648f5412b89c21fda07ac0031101036e010937e813f0ae413394368073027c35e802100e2068401c85ff001e19dc2ac8fed125a392406d80f50d2e205c41087550eee04ac15c831d26e20c8c18a82430bee09aa095c0390cee1a5c4108777103a1d1c07c81011bae0e7c11e41018202042e1ff8a6682030c9c111905b1562230c4c240f994be25e49e08a7881ef17dc9b540f58432084401c8e63090a03d40c18aff04424dc207ad0870216347a06dc039001e3fb41ad8219042215642ff8e6301ea181c9c185d906ae32fc351857f04ae042c654842b01f1027e06d85ff013e191c3038fed06b600e407a90a9007219dc03881a1004225dc07b8ad7133229ac5838499212903de03881a1007219bc7f6835b0ab200842ff80f714ce06744ca40f780e248c4410877703420ffc52f9043131903d6337855900e206842ff90a913d606744b140f3a1f23e4c91840db8bfe191c3038071085201c40d08d3f004200e42ff80db141a0a6419391b910821ddc19c82af0ca1036e0388d3f004201fc55b898b14e202ae9c893c080ff008403882b90096) (ReplayFast.packedGroup 6 0x70429780be816f025402f8063042a2aac18e80c0812b017c0318023012a0324580867d0d3220843bb9437131e2aaa04ac05f016e023c04a40b780be02dc06380630bda008c33b80692199031e03186770d32205c063822714c9031e03180430cee17b4866860f0d3220843bb88151d4e0f8c293802303020c9c62f93d70676070444c80bf81a2039205bc05f00c62bf48db88210eee023c9858516811f263c011406786c2000a031c08f00c62f345218aad150e0ae40338315064604dc9b840678046023c0188066816b169c93e90350fad023e0118c49011d01de30a810d00ed023e5818683041a018c5e6808f16f60d9401182130be6248c4c792a717a631f43eb8ea70fd6317c1ba92dd17aa10a430090311d8a4bd4656408f8046084c491820d183a000c9a183ff1789018e031806780ae2f52031c1a10045017e624802280770d8c00140358cde205c40a88210fee3a9c3bb86351de9008e001805f0046018c5e6808f20ba0d84019c5f31dd1008e0018063011e20241888023090a00ec2448493006a00cc5cd8c4d177900d65178c4d147500ce188801300ce00d406a81270066088c577406780060d8c18882610d563bac5e1403b86222024009803b0005008e18888090026000c011803b80761a1c01a88db16f2101c027403b94462b8401d8b7480470c444048003011e019c05a82f123c6032401a8023147d02d603383110026023c05a8993064e02fc7bf89cf006a031c05b40bfa4aa1dba05ac4eb0006019c04785f30a65019e18888090026018c04789c915fa019c19380bf03c607a45de84af016a313486d8e30817f004c57e8311000649fc90584fd0ede1ca43d18f290462066c0ca842f173602140b4840b0d12129c681847d0276362204ac0950c75018e10a80bf00c6015c7a440638026000c05f8401059e2aac4e780c9160218ec0318087064e046c14a40bf80be01c455689d11486004c58194370ede1d540a58aac80c717dc555405f80be004c0f3405f8206018c05f8677011e08540658699102e20743aa86e50256017c4bf40cb92d219bc04781391f09018e0098063002a2bf2031c0130006023c10a80c10042018c4b48a3b1e6a2812031c2151f0a20843bb8063132629948218afa80c70854047806305720c9c4bf8ef91545030631d8063160102fe8eb801506162bf2047c31f063a25fc05f89d1018227240f38f85102a3a9c35a80cb011e2732065c6770e463ae205fc0cf0d0e0c7c05f859f139d02fe18f80cf017e032c35a80e1061a109c4c9880513990386060831f1392032c8eb82bd1399033e067831f1395033e06580c10d6e1ad418f89c900aa25fc0678993006e0c9c4e68ec903ae273a067c0c1063e27240e5830d0d16100c4e740cb863e25a2063c2231395030610a80bf863e0c744bf408f9f0a205c3ec91b3011e0c7c4e4408f8d6a3e1440a8ea7102e3d2c2df821504224b74874931102850186816825300b742e406e8e26802b005419382e103ce003c33e866f0d321da48e688151042206430387630eee016c19a8e15063e4df44ed405b80b625b414082b9130650b44ed405b851a0fb419385bf063e482c0e080cf00b247ac30c40598ed61f2402d808f00b20bb200ac32705c2003c34a857d0182018415780150bf21b443b486070b72192200ac06105c2079c1939465001e19f406489f71286277c34c8769239a088c2fe831f103a205430b90450fd23a9c3b18253038202fc99882ed28961c5400a406185c2079c19394650cfa031c4ef8699063e0182063c2e101820c9c0f3800f0cfa1a644108777066a073c70a40c183ce0c9ca32857d0cfa003c34c8769239a2084303877701824f04281850113be27044e485f9059a25b449694970426088c0028d4305ba2352060c67d0d3220843bb88150ec620743f483270ed2185c8e6892513a60c7c905833503ca02fc38a8a4504464cc41768661002b0b6c00a8586814329a42f880a1062e282418d8323142102860bb8a690be20c7433b8f8909be2bf2046c3652241015e2008002808b348c5ca401784a6002a006c2f9035d002e18a831b064605a48874003802e000c022800b0d9e12bc18886ad0d0e015c0068b3c80af011400b800b0d9e0c4425786ad0d0e004c56b832710122c8c02b89a909d60c7ca2380c7016a1414864927f02d2078c044d0db062d002e009800a80df4bd42538f27062243f488581190212158c35e8fbb014101ae188813280af3cac00b400b8016005c02b82151e561c2a02bc06b002e0c4401a887900160c7c18e80890d060c9c02b82df022a25e42138f6f1355002e044832700de01ac00b88090622002c355803510f20b0c13e8ec327aa514a044c089029221e2044c0170bc201aa037c06b002e01bc044887900e2038402b85e715b102262f685f100ae085452f406f8d6a01ac00b8687064e1a0c0378089129a2d742d682750182045a044c01700e203847a9406f80d6085400b868700ae17b42cf887880d7011456b832700d6015c3388b47002e17cc8838f2b135101ae00b8809008a2b5c00b832700e221e43558b230ce6147410a8a7c808b01bc00980890fca002c022914100d60c7c4c640458016004c022857d024a005a035c017011a01c402b806b24a102360448839008a15f443c841310ae03e40a9808d01950226009804500d6)) (q (ReplayFast.packedGroup 6 0x1efc20784bd1ace2e32063c0a1018e2fb43008013264e02940f79152818f481c00484df017e0c6c18b83230a3a09e455f40a1a40e002406390550141031e8188bed240e002426f8095017e05a40b980c71e422e340658787075a033c55f831d0a3a0afc1918315079a090c61440cf82e6094c0f594270bba01b42af82a08197002426f89490f7e20a418e8abf0426263c1288f9c818f40c45f69207012a2fac88080c11e4a2e32060c60902d2002498b92d70f7a1efc32c87f1107e48dc83540a1a0622fb427b84df012a02845d780bf0a3a2afc259894920f22fac88092690852254c10992f5056902fe790925a8143137c259844b0d02141486486c902d220e442087b90eee453c83c8a5526e22afa04ac5e3206218ba047c52709fa140c0788c51175d01765898bed14aa0b0c02e89e1062a40b41218beb1b2618247d184290d1e2ff47a58ceb270a2e342a68de880bb481c84c8baf17d61a04304805c80f720e43dc914e80c338fc71d84b71ab9016663b80028073137c00440058026001201ac12d08ee3442007c9c71551001600781030ab2398c34a8005006a15dc01c81bb0432084460e811d222a4d4201cc003001e040c00280350d2a16ec02c80390cee06aa01cc003001e040c00280350d2a16ec02c8e630432084404785771fba085401c906f13d625840b5844113e900e610a82cf058600e43a488211f09016610c8211011e15f410a82cf0aee3f742df867701921a6440e881510421d1c75387630eee00e415982b9058229bc4c4832718be46e490583ed0c32070402c40398aee2bdc1204035800a003c0818e63042a1a5400180390cee1a6440e881510421d1c753877700f600d42ac8219042230747f6866d0bf6421c62082cf1f42000c03082b926e23e44120832303c6412c36986c108760ea40c240619fda17ec2ac8a6f18be46e427e86072706313c10385a31c921a4c5618105026a406a01ac003001e040c00280391fda398c10a8219042219dc7d081ab20962ad2002c00f02061a5401a8005012a16ec0078103014200d410882190aee023c030800309ee18847688c3b1bb102860028035001e040c34a80950b76003c08182190422023c2bb8215000a0b3c01a80030c4251f476890b9017e028400782150cde000c24b8cff231a4a24a4640bf8422086408185fb17a101860078215000a0b3c01a82110432040c34a800301ce01842bb85bb011e1884a3e8ed1217202861329354811f17ec5e889c680c3023c0014005806a040c00782150d2a000c0d081bb004224b47c2800510421ddc0508061286e0402050c695001e068410a8977020606ec7c288210eee00d4496800500421aac0018fb500c217dc0804035801e084473182190206156401a800919f23e1440a8ea70d2a085400180a1034206ec01086930d5602fc4bb8fb50bee042a05fc2dd0422086408185fb2372181c46a8d428143028401a80091f0a205475388170f46003c16e82110432040c2fd8559042a1a5400180bf211243042fb85ef23723c2c3038a9f189e2f4446740bf9f0a20843bb8401017e0c74a1b821715d502fe54888eb063e51544c440a19f0a20843bb800300c201ee20080c880c3003c10a869500060684010927b20de039c9b585f713d627d49e08960806b3e1400782151cc6040c10c82110cee17ec2ac8695000612cc01a80610192068401083af20de039c07b807a806b3e1440c800f042a19bc00180a1006a430497684011d3900d605084b3001e085408186950bf6156400181a1037600841d7897b01ce03dc01a40a19f0a205c3d1931b000501ee4f780eb13e901867c288151d4e06ac4f58c5f1a0214144fc80e913e100d67c288150ec63a9c0808f9705820acc00a8a6101d6299a00acc5f064e46e478683ed0a0a142417682db00f5003e001800f1f0a205c3ec85f306c215ba007c015001e17f44c78060802b19bc01a8015132e28249448a68806b003c7c288151d4e00d47308f25045a0744703883518be028201ac003018e02fc06583270cfa1a644108777102a3a9c01a800f066a03048a68e61001102fe0658003001e00d4063867d0d32205c3d188df1cc202fa065c003001e263c01a40c7806a003c5728a091f0a125c410877701423aa49b886071a7a29a2050c00f06464d1c18a80a100622c4201ac015132e2b94275831f1f0a125c9b588170bc61e8c06381e9160a032c01a8b111daa02fa065c00f268e085c53440c7802a3e1441087770cee265c18f8a09001e41147c8934714d103064fb85f920622e8c52240bfa6360022025c32700960eec87f40b78bf64fe404a9087188200a43894095800615642fd86cb011f3fb47e580f480c71884001405f84a617f4021c31521ce35841568cc6804704bc8dc400980463cac02180230012018c02f800f03422bf419385f920622ef45318b9b011e2f1c31e861b2026157c346938b04b23b1c92f408f80460024031805f011e06840218afd01e628f2047c09500c6017c047800e812b010c004802303422a92021c00900c6017c00785f9004640c4021400980c6002402f800e8013018c02f8009140a19f405b8095042a06ac4f94009816e018c04a805f1f0a205c40e87550dca002410a81a914c9002605b82c300c63e144108777103a1d1c00488151d4e008c0c083272372317c19d860d0c1e) (q (ReplayFast.packedGroup 6 0x5401381d30c0207ec06b814f05060c4c0634027802a074c3008f7b03f6035c141831300260be200ac6d10c02472429b853d03f21932000c001042a0052000c00103be050c01e815b004e0584029814b28e200ca029c0151e8e0002013c0010072009a01ec001002a003401e816105d610140a5403d81ca0b0c2f9867100020c7c276926f0067349c0a94015802a015c0ad4015802a05840938033029600e61ff8002806713b418e8021001a0b4c3ae919b01c9009e5eb814a802b009c00480010342003433881a9024e0c7401284df10221edc79080150285009e00081a1001a00f40134001800206240738001806600240ae867300a605840e48d310ede00e4093800102a60c9c9e0814b2582039493a815a800300e4093815d0ce6014c0d881c902c200cc00482e100ea4b040a591070646486c000814280eb039401c812702ba014c0b08d310ede06c401980090292056c7bf82c306460c546b9830b084642d448e8195263d00e60ae867300a606c40e4803880a7014c093803300120574339807520c20c8c14a80e480eb13a40ae4053806600240a480c08067057401980530966063c0a5840f0ce601d40b0884724e2441a03acc49029619cc0a98327220e443c0b08169004a0c5c005932704ee0454746405383b208540c440338066014c0d480210319014e0198127063a057426e867300731fdc35c876f0eba138c072403382ba014c03a84dd0ce600e410a845b001a06c41b28032807303940a983270292056c93a84ff02c2079c27b821312a618541068b0f007205a418d82f921bd014e03a815d09ba19cc0a48c49036220443db80150166050a00ac505002a479a002c00500a500e60028038802f001400b4045800a0112006c0050019032e00280ca812b001404a4129800a04a203fc00500fd036e00280da80eb001403a4201800a33a2039c00500e507f6002829883e3001414b41a3800a068a0f3c00508510796002917883bb001470941db800a48620ecc0052179074600294ba839f001480441cb800a41720e4c0051fc1071e0028ed6838b001469f41c3800a2ba20e0c005187d06f600288ca8377001481e41b1800a390a0d7c0051d8906ae0028c328353001490f41a7800a45620cec00528ed066e0028e8e832f0014a414195800a515a0c9c00521f50646002917e831f001483d418d800a4af20c4c00525b5061e00292a0830b00149414183800a364a0c0c00512bd05fe0028b6e82f300145dd4175800a2ea20b6c00512e905ae00289d882cf00144f44163800a262a0b0c00513cd05760028b9482b700145fa4153800a2c5a0a5c00517bd0526002895a828700145dc4141800a2bb209cc005149904de0028a92825f0014565412b800a2ada093c0051591049600288aa822f00145f04111800a2c32086c00514e1042e0028b18820b00145504103800a28e2080c00513f903e60028a0c81ef00144e240f5800a2672079c005145903c600289bc81d700145cb40e9800a23fa073c005042a42f2072c00514b503860028acb0c122b22068cd6d0011033e20b8008818f0b7c18582f8808717e47308031008502fe34780ec81670e240d340a18166002203dc4cf0011017679281f51c4612ac112841b0515014e58c92e3162d00e68648bb8802f2e5402291c2802b0c8c8b88ca0801b005c004805d0072014c5d7800d268e34b483c400d802e014c4498baf001a00544f084f700ba115c5f6800917d601ec49b4053801a00544f08053018d003600a89e101422f6c02e800d175e3de441c87b9002e3124078898f229d017600a89e114aa005c55f805d01e24774838405d957e00544f08a55002e00e406780bf1126477402e4039802e00e2067c31d2906471a00ac017002a03c45ed945d00bb004c58940158302295400b805d002a42f49a38fdb1f1e073c2138bed1d9210a200ac94900ba060400b8213011e496c5c6800909c20c7c675881110721edc3f5801502124bec7ed802f17d64b7421492f51126453a00ac31f1292017400b8213011e2e3467588390ede1d9492d800909c229547c78b13064e49bc8dc8f7f055e0b04159860717da00543688601039e08e4465836d2202354c1c58c74811f0474106904a80bb295400b8abf2906017492d8d2720322c4c44991dc80bb005c00484e1063e034200bc0cf002e023c4f0831f0c8629545c6925b09d634c43b780d1157e4b045f682c31efe49bc191805c81a3471c52a40cf97b603445d780cf064e2c4c04790511b3a1f3c6938b8c81a3033c193944d1625033e047905117b6278418f8949066e1db47538f79175e032c8838f1d24b5032e31790bd2906094c83c820d042626ca047c949011e03062798177212e41846bb8877049a0c3c2878c7125fa3792047c4f302ee044484b401789de18bc22b9482801b31245898f25171a00340508bdb011e3cb48c988390f72023c5898a550a320ae40048abf0452005c880400d81422f6c18e8abf1e4a2e346248115162635dc004910f001605a4797800c81430c9c838405381962fb4903809501421aec0678f2500a62e345f591010181033e05086bb240e002426f809501962fb405f84f7157e181428e831d06461fdc3b7832702ba2c4c0f18691062a173422e866c8197481c00480bf09ee115c3689303157e2fac88084df018e0c740b492331492) (ReplayFast.packedGroup 6 0x49c0b48e63008a0ecc93481e70426185493940458c2605e2019c005006601142059342808b0c5400b812702d20854006824304a600042a880448067005c0938169000a116c10a800d205a0c5400082430aa200cc022ca99037100ce000840f01d60114a1d8f4b10020d040794017862e00140198085042a003483c80010aa2116c27e80691cc601dc205831b0486093c0dc8c1d0fe6005c3df823680ef0014019808509ee254c03b408583c2398c27b94310e7a10e40fb8539264e37941fa805880ef001422d8215006641e40f084fd064600349938001039a0c6c12181951ec500ce0028033268600140fa8077000a13dc0d980ab264e02140028215012a01a4006807d06360004121855103721fcc3cb84df265902ae10a81bc80ef00140f7800509ee261c0d94033a0f20c6c121866b0cd20c8c034800508b6085400680770156107c1a58ffd083203040638607008a16a41b28032818f003400085510306090c2e187ef0fe21f6c41e80c7038224dc477817e818f090c17340c1800200340f381950cfe4082055c0051cc60c6c127827709ee0b5203bc35502f501a60028e6309ee0c5c109895306360ad412680fd02c200240a781e118e24bf46494005800a049c09f800501ca049c36986c1062e085400680690be600140728127064601dc127827b036606d417c81d30182037c0b08fbd01fa039c05540c180020eb493481e70d1e193c98e83c301a202ae0898eec80ef049c18d4069800a049c83c4005800a41e4002813f042a003400085f309be01a40028181022e14041d9926303ce0304085831b0486093c7a787f30f7e084c0558077161d03061d98501042a00342a886710d06031c331914b062e1efc191883f229901a60028215001a01a4000860902a60ecc06087a702ea1fbc79287db11de013a0a9c0010c12085400685010636090c82a8f6280d341e4002c15d000a045c0b482150da604e416180691e4a3ffc49981870b7a09fc7144069842a003409c85ed039e013c207927d06fa200400080690681031e1d987f9018e103c0bc8f2501d50016624815d02d2263c26d8001000a05dc41c87b902a505de2808c5e82bb05a40ae808d0001057610a800d09be00542a881530f7a1fc484681b882a70ecc64491e9262e05d4792804e827f005418b406d80da2a5a09ac5e30322085487b40df824e03940bb40cd85be0854066800d0486094c6908000819b3c6418d80ef276902de043810c8157045c74b817880f7038c03d4065819e038c221402781be1564065915b27f20194053802702a242e418b8143005e0964873402780ca02942ac80cb22b6009c0a19326804f4fe47ea8259005e009c03881e701561564065915b00e2313c3038215034219fc05b83770252088c0668588825301c40e2807f021902de2bb829280cb019430e815b189d01962ac93f900ca02dc0a9813e816f032c18d820304ae00bc05e8151259a0572032c5590196456c9fc8064815701c406d4065828600ac014932721fa04d2013c5590196456c03881a10bfe079c010821501b6071401386bd0c8e181c03f812b02c602ac086402780e217fc9fc85590422062c0f380db0042032c336867f042a06842bd80b705ba063c0d6807b189e13f42318607004e019436281e7107621043a28777047a088c0948f910219063e06581430c89062e0719087146106261d68f7103cd000e1cf8002830b12cc290417d89660f120bdc4b3078d0026268800882ef134c004416189aa00220aec4d70011056e1de800882a705ec0044151877e00220a7c3b90011052e287800882931434004414382fa0022093c177001103f6211800881cf109400440e589e60022071c4f10011035e27780088197107400440c78d0211ea037ce6300dd01062b180408117137c2e0407d80fa022a060c3b30a0a06fa05ac4df1f5102ce4d193848137072c0cd86430309023600a902c80eb07f40098075042a071403081e9057203d48c994370a061404294876f01ee00243fb86731e3a03c203ac1fd022205ac10a8151025501860f4816280b7038c001403d84aa000a013c3f70005005601e8d2700ea00f40308215001a000400a80270c02398c02d826301820c6c1ad8009035e05a48904075807a00543008f2500b5018601e8d2703ad017e2078cdc807b009c35580150646398c18d8215042608340b4800d007a03040b98009005e018402f80012192188c0f392f5001206bc046817e80c3312401ec015004e0c8c300805b007a4bac7c7403d842a496c006820d04260c6c73189b3019603f4000803d1afa0d9405a81e6802b094c48e8014807b00f4027403385ea018200ac0270006094c18982a5048600543008013065e0854006807504ee3a340d981230d7a00ca03ac001030a0ffc2a885e702d6014e18f8c6c807b441c0784027804e00f48f8860120623d1c76a8021037a014c943831b1d3e162c2dc4053804e18043688021001a090c1298001245a0b9a01ec0270c023b54010800d1e8e40c476d824304a606f400081cb18fa1f5c3f58f4f0136068a019c001001a193430381bd05cd009e013832d0596030a013c6011daa40c4832802100660cba00ac1d3002a431400a8601004e00848188ed500670c2c7c782732491009e0e980151892342200ac027002a074c300830b065e0be40cf818a802b)))) (q (q (ReplayFast.packedGroup 6 0x1404d831501660c8c34180f524ea03e200bc215002e065420985b50561005e0058e63000a35cc18590b5019a03f2005c2150306003433880050136059c18f877b0fba002c0008d27038231f2005c2150306001404d800d0ce2059c18f877b0dca06040858327220e045c109808f0382026c0008ee703b60c7c0b38073068100260138029004a005c35f8009005a002c18e801109ba19cc0148001026a1ae440887eb003e103c3398a4902d200c200fc011002e17fc0058013003d00c61d9808b252e41aa016c027002e00442ff800700ae03aa004c0cb0292049c0044027805a079c0138e63013607140d382cf006200cc0978055001a156464d800701d619cc09781a7021617dc9374033804e00b401a8673037600ca01ac027034e071401681e7000e03cc4118ec91c1a0502019c1a703ce026c0e2877b0dca41fa018c1e7000206340ca8413181e00c2016c02d0aae0ca473192f5188100b6013809b000e003492d81ab005a00040e2877b00661b9412f810101c20d02016c0270356001c92d92f50d1a157c194866d019600b412182591cc6026c0e281a7006a49bc01f40358136071475940338192471c09740278066009c3468f710abe18f43368013040e0272013c043006600d40138559006e398c00381c51936079c06d8045013e01fc0a081111e2e181c207850103d21f346274045813e03d2021c033006a156401380371cc6058c095850128ba326c0864035800e00d201fccf3021900d60f3809b038a065c006854f24b61dec3ee9223006900de0f3809b0042065c006854f038a31b201acc8b026d00ce0008e630066213c00681c501364942019c007038a079c01980010026036c01a85eb01b2043201ac013038a00cc0008611006e04a2019c0010136496c0d480318ef605bc408402f81620002003c1df023a202437f81c3000e15dc1d84007823a4454250836b023a1bfc83e86bd01c615cc003802f0d1a44b4018818503aa4cda018c5ff210e1054693847d08f200d404080ad21cd00be08e907d0d7a1bfc2ff90871012001c0d08147005e057c24081d51a121942017c11d0bfe421c1b5907d01c615cc096803100664fe401740338d7a3e92018c0af179100b678c93b5063500a600885fb002f002c18e800b0bee00746248029021600140d38033002e011426e8673143a002a014c01d000a069c0198017008a13740ab401f8eee042ca1b80c8803b06840084019834e3b0a00bc4f91cc6004410c8fdd0026048c1b482111a0900460088017001600342fa8671000a00640d3831d237500660168033003201142078011002e0014005800d0bea19c4018831b02d20c748e391610a0204e200cc029023e0b7c0288049003e006400e84f9228e05646d6402d800a004401285f90d7e00a400f8019003a005c005800d0bea19c40248dad034e078c18e86b90eee0cf2014c00500220094731802d006600a410d402d800a004401285f9034e005c005800d0bea19c43a5831506464b7a014c029005a159c01740178d56001401284df043e005a008c03f1cc6001402184f726060b3c0d381f5022a3b0400881bd0b7a383a021c00500b900be01782591336177c1f980a2807f0034002826d090a00fc01986bb024e13dc731831706364a7c152801d1d360b440d98c710296150201fc001001a002c26f934c8017002c0028043025e00840068b71090a00fc034812702d2002c010800d09ee4c0c00080051e42017c09b4069801613dc98180768087312400584f7000a010c99382f9014a3fba021c005189204341938f450bde18cc02181e70202002c0928169024e05cc26f90c9020a3c8497a81371882003402f80230002181c886404b81463f8a021c005008631240864043800a040400584f705c207d408a83271d8206dc27f8093025e029c9818e5a802f049c067812109f2049c00b84c3021e3a6a005c005004a002c3698c49000a010a005c0050256012c0198fff008a3124086800b0062064a025c005004a17e40c94045800a04dc025903103420114355800d00aa079a025c0f3000a04dc07582bb0096079c33f860b10f620040e3875523220c8c0f68314809703ac07980051cc601a427b81c7009607d476081070c29012e0028137057617c40098141247e012c0004069808a03ac202804e808b00144a890f68067049c73180e50d8200cc03480770986005c02280e7062e0c6c01782a505e5011607280170986002429d804480ef00147814069a062001405c814b01be0eb40ad83ef07e60c5c993800103224a7c191929924d2079a019c0e5000a0094034803302b6037c0b083f920b101a69c5831a806703940028025002e130c0198045a862041c017403381ca00cc06f81d51f7900ce002802501ca005c26180331b2a32bc01790b90636034407385d722b63062019c0bd03a60c5a00bc0fd02a20582002c00508b613dc731801702e205cc0198313008a00042fe8069065601f47dc8ecf1d8201b645680bf13ad01a62fe8e63218a20cc0364045802e001401983130646049c0b8816908b6085400685bf0026358419790c50c5a0aa40be804500d20b2457c83b30c120dd47a687a680d315442f3825d0c120ecc5cc92d71c4237c46ed85090a0e03a416281fe808b005c002803302e2004c19782a90b7e116c6b0862d042a00342f3832302e6) (ReplayFast.packedGroup 5 0x340338197038a026c0068671002d006600c80230136065c0068671052a071400480070206026c0068671052a00248f380cf023a48740f84023832e071404d800d0ce20024003810502c620dc340910703c63dd409584fd1a8d00660cb81c5013600343388018803b04bc0438166803700f42bb8058802b033c03d400b8256140c08240098002006c00480050136002c0758167025e0c7c33980c903a246ea005c0050136002400a80f1063e03cc0058137059e0b0c50e81e5023500560048005013619cc00a819d0016071450e8162802b19cc002809b0012006c00a800b003a49d4339851d02010076191831702d2002400581a7000a026c00d831f0ce649bc35c87310332004c05b401581f60c7c33980050136002400d800b05be069c1858a1d1d860c9c08640059892001401480150022086472d811503ea029c049901080130004004401799161eac0c4802e8013006c00e81c50136005c92d877b0fba00240068371026e4a240784017803a0714004801b0042005c09b80f10402013c15c802303d20b8c2ce86fd1a122fda00bc01d0012006c0e28673002e008e04d91c6803f423472c400981e6040418e84e90012077200dc0010376065c2fb8137002f0084095801d0012058c082850300c251743e78d9d0219005601480050049000e0018c668003001404d8215001a002c00d8017003e008c00a816b009e0c7c00085e7007600ba00ac00d000215442f380050136014c00a8317028600040068027019600140b680150002084c18c80050e12079c18480d901e9009e00280f1013203da011c11d0016005418a824f002e0c5c0a1821301c6033c10a800d003600042a885e7000a026c223835b194e01ec009856b005e13f43eb80231d4e317a00fc0d708ad005e0058015062a090c00f8169042a003400d80010aa2001404d8027063e06e43f987bf268a4c5c00b40278016005418a8243003e05a410a800d003600042f380b4802f005c00380f080470c7c07a401f827e002a00dc08d00170014005801f20f2006c077804d004d006e005801b1f72094c00f9285205a17f404182df05ee3eb47f1864f1ae5006e005801f0036008c16f4027a0f2094c94291f70bfa020c45681eb13ae03fc8594023a0f2094c94285fd010603bc023806c8037002c00f907904a64a142fe8083000a008c00d802b02860244054804a804740b417b80ed009222b200fc01f2172001400582530bfa389c00582532521007e816800a802f0c7c07b400b801608540c18001000a005c00f860903b60c7c01180f4803f005c0058215001a00042a881830ce2001404d877b10221fc475393850486)) (q (ReplayFast.packedGroup 4 0x3c9c00981a52145001e0008f270026001c0d2800110120c44130836d0d9e31347938145239207cc0a68ddd1fa2018a003c00106223c9c08481191e5620240098f451cc6002c873820327ea43f400386ad0512082c48a86cd0b6e01048f7806321623d92003c0011e4e398c18880131e56002c873820321fa4fd408c80790012202433486671da61b9c003400d801a1a2406a806f026216dc99382911f9d003616f813d027642bc044400b814e333c7b281648013004c06e80d2800f000434f864d00021a7c3438689018a1c0c9008358800b10f4144400180020854005801700120474000801100420014003800d09fa061c00a80e3019e028403283ad012e0d6c0ac803902d6021c3d585f700ea2fda006c00d000200440108013064e00e4088400d801600040088021000a0024003801315f21b244208777001a4dc40fe400d800a071419b400b8002004401080050012004c003800b0019005e78d80088023001400880570039004602b81bb059e069c00281c50136004c085832724de301c5fc90b921a100360b1812b28ba0432000c0110002006400b8023032e071400681a7004a0c8c338801e804b026c0068671143a059a011c019064e04346938008802f00640048017064e349c0864017832e07140068017013619c48e3816c802f) (q (ReplayFast.packedGroup 3 0x202408480031eca05540528ded28121abc02d93270d7a19a482091a0800700041888007000a000c723400b8002001483940099e560002003c00106220004002813300020b7c026800500263d1473180070d0e0e4c82f80a91eca030c14d40079ffa4d94a1f92cf01723cf476540058002004c00386a70d420b7c02684a702120014a1f89150176080c87340058002001c35382df02aa1a840028062800f0004009800706223cac00640078002398c009880906223c9c7958109000e01c410a88cd188215dc2ba8571110e00240058e5b001e0044360869f0c9e0a9c0548f650035004600086bd0d5a13ec1ac40098002) (ReplayFast.packedGroup 0 0x4002806b00020024003800500260c4416f804d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33557 : (runProg 6 (evenMask 217) (s33557,get4 s33557 0) p33557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h38 h40 h52 h63 h64 h76 h82 h84 h90 h93 h94 h100 h102 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u96 := (R u32 Z1606 32)
  have u104 := (R u40 Z2030 40)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33557 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z5092 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z6309 u28 28),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u126 Z2813 126),(R (R Z7695 u28 28) u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u82 Z1121 82),(R Z5255 u100 100),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2240,Z6865,Z2240,Z2240⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7827,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4582,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1388 u89 89),Z5485,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u63 Z2404 63),(R Z7130 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3385⟩,⟨⟨Z652,Z4930,Z652,Z652⟩,⟨Z1788,Z5770,Z1788,Z1788⟩,⟨Z2632,Z7443,Z2632,Z2632⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,(R Z5148 u84 84),Z924,Z924⟩,⟨(R u121 Z2125 121),Z6725,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2857,Z7722,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z318 71),Z4235,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z5283,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2272 76),Z6925,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3105⟩,⟨⟨Z484,Z4643,Z484,Z484⟩,⟨(R u62 Z1520 62),(R Z5666 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2451 u127 127),Z7239,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3445⟩,⟨⟨Z682,(R Z4993 u100 100),Z682,Z682⟩,⟨Z1827,Z5794,Z1827,Z1827⟩,⟨Z2661,(R Z7466 u52 52),Z2661,Z2661⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5169 u84 84),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R Z2183 u122 122),(R Z6783 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2913,(R (R Z7746 u28 28) u52 52),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z335 7),Z4363,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u32 Z1199 32),Z5303,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R Z2321 u61 61),(R Z6982 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u76 Z576 76),Z4680,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u1 Z1663 1),(R Z5684 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u104 104),Z7266,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3505⟩,⟨⟨(R u7 Z714 7),Z5023,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1919 u102 102),Z5819,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2740 u61 61),(R Z7589 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4094,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5212,Z1079,Z1079⟩,⟨Z2220,(R Z6841 u28 28),Z2220,Z2220⟩,⟨(R u57 Z2946 57),(R Z7785 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4501 u100 100),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1341,Z5465,Z1341,Z1341⟩,⟨(R u62 Z2358 62),Z7021,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3328⟩,⟨⟨(R u76 Z595 76),(R Z4904 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u38 Z1724 38),(R Z5705 u100 100),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2547 121),(R Z7359 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3547⟩,⟨⟨(R u71 Z751 71),Z5045,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5850,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R Z2771 u125 125),(R Z7633 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3832,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z5096 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z2055 40),Z6505,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u63 Z2827 63),(R Z7703 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z268,(R Z4175 u84 84),Z268,Z268⟩,⟨(R u7 Z1135 7),Z5270,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2244,Z6878,Z2244,Z2244⟩,⟨(R u121 Z3047 121),Z7837,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4595,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1393 u89 89),Z5490,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u63 Z2417 63),Z7154,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3412⟩,⟨⟨Z660,Z4934,Z660,Z660⟩,⟨Z1805,Z5775,Z1805,Z1805⟩,⟨(R Z2638 u52 52),(R Z7449 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R Z5153 u84 84),Z940,Z940⟩,⟨Z2136,(R Z6738 u28 28),Z2136,Z2136⟩,⟨(R Z2873 u127 127),(R Z7730 u52 52),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4247,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z5288,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2280,(R Z6936 u28 28),Z2280,Z2280⟩,(R Z3118 u122 122)⟩,⟨⟨(R Z515 u12 12),Z4651,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u63 (R u32 Z1562 32) 63),(R Z5670 u100 100),(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨Z2458,(R Z7246 u52 52),Z2458,Z2458⟩,Z3452⟩,⟨⟨Z689,(R Z4997 u100 100),Z689,Z689⟩,⟨(R u40 Z1836 40),Z5800,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2665,(R Z7472 u52 52),Z2665,Z2665⟩,Z3713⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3947,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1047 u29 29),(R Z5174 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2188 u122 122),Z6810,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2926,(R Z7753 u28 28),Z2926,Z2926⟩⟩,⟨⟨(R u7 Z339 7),(R Z4477 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1212,Z5308,Z1212,Z1212⟩,⟨Z2334,Z6991,Z2334,Z2334⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z581 76),Z4688,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1692 65),(R Z5689 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2505 u104 104),Z7274,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3515⟩,⟨⟨(R u7 Z722 7),Z5030,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1923,Z5824,Z1923,Z1923⟩,⟨(R Z2745 u61 61),(R Z7594 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3756⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4107,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1097 u18 18),Z5216,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2224,(R Z6847 u28 28),Z2224,Z2224⟩,⟨(R u121 Z2956 121),(R Z7796 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4506 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z5469,Z1358,Z1358⟩,⟨(R u62 (R u38 Z2365 38) 62),Z7033,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3341⟩,⟨⟨Z599,(R Z4913 u84 84),Z599,Z599⟩,⟨Z1746,Z5756,Z1746,Z1746⟩,⟨Z2560,(R Z7381 u52 52),Z2560,Z2560⟩,Z3579⟩,⟨⟨(R u32 Z774 32),Z5054,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u7 Z1995 7),Z5857,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z7639,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3839,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 (R u82 Z899 82) 90),(R (R Z5129 u84 84) u100 100),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u57 Z2095 57),(R Z6565 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z2836 63),Z7711,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4195,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1143 7),Z5274,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2250,Z6894,Z2250,Z2250⟩,(R u121 Z3060 121)⟩,⟨⟨(R u90 Z476 90),Z4615,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5496,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2431,(R Z7178 u28 28),Z2431,Z2431⟩,Z3422⟩,⟨⟨Z673,Z4957,Z673,Z673⟩,⟨(R Z1815 u100 100),Z5781,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2644,Z7453,Z2644,Z2644⟩,Z3672⟩⟩,⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨(R Z964 u84 84),(R Z5158 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2160,(R Z6746 u52 52),Z2160,Z2160⟩,⟨(R Z2877 u127 127),(R Z7737 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4339,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u32 Z1184 32),Z5293,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2289 u100 100),Z6945,(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R Z3123 u122 122)⟩,⟨⟨(R u76 Z526 76),Z4659,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u32 Z1608 32),(R Z5675 u100 100),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u40 Z2472 40),(R Z7253 u28 28),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3458⟩,⟨⟨(R Z701 u94 94),Z5012,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u38 Z1876 38),Z5807,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z2703,(R Z7484 u52 52),Z2703,Z2703⟩,Z3725⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4063,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1056,(R Z5179 u84 84),Z1056,Z1056⟩,⟨Z2198,Z6822,Z2198,Z2198⟩,⟨(R Z2930 u104 104),(R Z7765 u28 28),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4485 u100 100),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1231 u84 84),(R Z5446 u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2344 u125 125),(R Z6997 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z585 76),Z4703,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1700 65),(R Z5694 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),(R Z7288 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3524⟩,⟨⟨(R u71 Z736 71),Z5034,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u40 (R u38 Z1939 38) 40),Z5832,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨Z2757,(R Z7603 u52 52),Z2757,Z2757⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4123 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1102 u18 18),Z5220,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2232,(R Z6854 u52 52),Z2232,Z2232⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7801 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4564,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),Z5474,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2380 126),(R Z7097 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3355⟩,⟨⟨(R u93 Z628 93),(R Z4917 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5761,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u82 Z2590 82),Z7427,(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3616⟩,⟨⟨(R u76 Z791 76),(R Z5064 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u71 Z2018 71),Z5864,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2787 62),Z7677,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 (R u82 Z910 82) 90),(R (R Z5133 u84 84) u100 100),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u121 Z2117 121),Z6716,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2848,(R Z7716 u52 52),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z304 7),Z4221,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z5279,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2259,Z6910,Z2259,Z2259⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4631,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5506,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2440,(R Z7217 u28 28),Z2440,Z2440⟩,Z3428⟩,⟨⟨Z677,Z4961,Z677,Z677⟩,⟨Z1820,Z5789,Z1820,Z1820⟩,⟨Z2648,(R Z7459 u52 52),Z2648,Z2648⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,(R Z5163 u84 84),Z976,Z976⟩,⟨Z2171,Z6764,Z2171,Z2171⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7741 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4351,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u32 Z1193 32),Z5298,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2316 u61 61),Z6971,(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z545,Z4667,Z545,Z545⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5680 u100 100),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2487,Z7258,Z2487,Z2487⟩,Z3472⟩,⟨⟨Z705,Z5017,Z705,Z705⟩,⟨Z1908,Z5812,Z1908,Z1908⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7576 u52 52),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4083,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1067 93),(R Z5185 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2212,Z6835,Z2212,Z2212⟩,⟨(R u57 Z2939 57),Z7769,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4492 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1250 57),(R Z5450 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2348,Z7003,Z2348,Z2348⟩,Z3321⟩,⟨⟨(R u76 Z591 76),Z4715,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1706,(R Z5699 u100 100),Z1706,Z1706⟩,⟨(R u121 Z2538 121),(R Z7343 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3531⟩,⟨⟨(R u71 Z745 71),Z5040,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u38 Z1949 38),Z5839,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R Z2766 u125 125),(R Z7621 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4143 u84 84) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u82 Z1109 82),(R Z5251 u100 100),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2236,Z6860,Z2236,Z2236⟩,⟨(R u57 Z3020 57),(R Z7815 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z436 u89 89),Z4575,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1377,Z5479,Z1377,Z1377⟩,⟨(R u126 Z2393 126),Z7121,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3373⟩,⟨⟨(R u93 Z637 93),(R Z4925 u100 100),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1770,Z5765,Z1770,Z1770⟩,⟨(R u82 Z2605 82),Z7436,(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3620⟩,⟨⟨(R u76 Z802 76),(R Z5068 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u71 Z2023 71),Z6057,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2800 126),(R Z7690 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z5093 u84 84),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u40 (R u38 Z2043 38) 40),(R Z6409 u28 28),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u126 Z2816 126),(R Z7696 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4163 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5256 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2241,Z6866,Z2241,Z2241⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7828 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z462 u12 12),Z4583,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1389 u89 89),Z5486,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u63 Z2407 63),(R Z7133 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3386⟩,⟨⟨Z653,Z4931,Z653,Z653⟩,⟨Z1790,Z5771,Z1790,Z1790⟩,⟨(R Z2634 u52 52),(R Z7444 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R Z5149 u84 84),Z926,Z926⟩,⟨(R u121 Z2126 121),Z6727,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2858,Z7727,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z319 71),Z4237,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z5285,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2274,Z6926,Z2274,Z2274⟩,Z3107⟩,⟨⟨(R u90 Z485 90),Z4644,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1553,(R Z5667 u100 100),Z1553,Z1553⟩,⟨(R Z2452 u127 127),Z7240,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3446⟩,⟨⟨Z683,(R Z4994 u100 100),Z683,Z683⟩,⟨(R u40 Z1829 40),Z5796,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2662,Z7467,Z2662,Z2662⟩,Z3708⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3899,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1023,(R Z5170 u84 84),Z1023,Z1023⟩,⟨(R Z2185 u122 122),Z6785,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2917,(R Z7750 u28 28),Z2917,Z2917⟩⟩,⟨⟨(R u7 Z336 7),(R Z4473 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u32 Z1200 32),Z5304,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2325,Z6983,Z2325,Z2325⟩,(R u63 Z3231 63)⟩,⟨⟨(R u76 Z578 76),Z4681,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u1 Z1672 1),(R Z5685 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2502 u104 104),Z7269,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3509⟩,⟨⟨(R u7 Z716 7),Z5024,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1920 u102 102),Z5820,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2741 u61 61),(R Z7590 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4095,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1084,Z5213,Z1084,Z1084⟩,⟨Z2221,(R Z6844 u28 28),Z2221,Z2221⟩,⟨(R u57 Z2947 57),Z7791,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4502 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1352,Z5466,Z1352,Z1352⟩,⟨(R u62 Z2360 62),Z7024,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3333⟩,⟨⟨(R u76 Z596 76),(R Z4906 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1726,Z5753,Z1726,Z1726⟩,⟨(R u121 Z2548 121),(R (R Z7360 u28 28) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3572⟩,⟨⟨Z758,Z5047,Z758,Z758⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5853,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2772,Z7634,Z2772,Z2772⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z5099 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2083,Z6517,Z2083,Z2083⟩,⟨(R u63 Z2830 63),Z7705,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z287,(R Z4178 u84 84),Z287,Z287⟩,⟨(R u7 Z1137 7),Z5271,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2245,(R Z6879 u52 52),Z2245,Z2245⟩,⟨(R u121 Z3048 121),(R Z7840 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4599,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5491,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2423,(R Z7156 u52 52),Z2423,Z2423⟩,Z3413⟩,⟨⟨Z663,Z4935,Z663,Z663⟩,⟨Z1808,Z5776,Z1808,Z1808⟩,⟨Z2640,(R Z7450 u28 28),Z2640,Z2640⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R Z5154 u84 84),Z943,Z943⟩,⟨Z2151,Z6740,Z2151,Z2151⟩,⟨Z2874,(R Z7732 u52 52),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z324 71),Z4248,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z5289,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2281 76),Z6937,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R Z3119 u122 122)⟩,⟨⟨(R Z518 u12 12),Z4652,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u93 Z1590 93),(R Z5672 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u40 Z2459 40),Z7247,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3454⟩,⟨⟨Z693,(R Z4998 u100 100),Z693,Z693⟩,⟨(R Z1842 u52 52),Z5802,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2693,Z7473,Z2693,Z2693⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4051 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1049 u29 29),(R Z5175 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2189,Z6811,Z2189,Z2189⟩,⟨(R Z2927 u104 104),(R (R Z7757 u28 28) u52 52),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4478 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,Z5310,Z1224,Z1224⟩,⟨Z2336,(R Z6993 u28 28),Z2336,Z2336⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z582 76),Z4695,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u65 Z1694 65),(R Z5690 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2506 u104 104),(R Z7276 u52 52),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3517⟩,⟨⟨(R u7 Z723 7),Z5031,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5825,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z2746,(R (R Z7595 u28 28) u52 52),Z2746,Z2746⟩,Z3757⟩⟩,⟨⟨⟨Z164,Z4111,Z164,Z164⟩,⟨(R Z1098 u18 18),Z5217,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2226,Z6848,Z2226,Z2226⟩,⟨(R u121 Z2961 121),Z7797,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4554,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1361,Z5470,Z1361,Z1361⟩,⟨(R u62 Z2367 62),Z7061,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3351⟩,⟨⟨(R Z620 u29 29),(R Z4914 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1758,Z5757,Z1758,Z1758⟩,⟨(R Z2581 u52 52),(R Z7413 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3613⟩,⟨⟨(R Z780 u12 12),(R Z5058 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u7 Z1996 7),Z5858,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2781 62),(R (R Z7650 u28 28) u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 (R u82 Z907 82) 90),(R (R Z5130 u84 84) u100 100),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u57 Z2097 57),Z6569,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u63 Z2839 63),Z7712,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4206 u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1145 7),Z5275,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2253,Z6902,Z2253,Z2253⟩,(R Z3069 u127 127)⟩,⟨⟨(R u76 Z477 76),Z4623,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u93 Z1487 93),Z5497,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2432,(R Z7192 u28 28),Z2432,Z2432⟩,Z3424⟩,⟨⟨Z674,Z4958,Z674,Z674⟩,⟨(R Z1816 u100 100),Z5783,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2645,Z7454,Z2645,Z2645⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R Z5160 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2161,Z6756,Z2161,Z2161⟩,⟨Z2878,(R Z7738 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z328 71),Z4342,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u32 Z1187 32),Z5294,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2295,(R Z6961 u28 28),Z2295,Z2295⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 Z529 76),Z4662,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u32 Z1614 32),(R Z5676 u100 100),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2477 u64 64),(R Z7254 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3469⟩,⟨⟨(R Z702 u94 94),Z5013,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u38 Z1879 38),Z5808,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2713 u100 100),Z7485,(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3729⟩⟩,⟨⟨⟨Z88,(R Z4074 u100 100),Z88,Z88⟩,⟨(R u93 Z1058 93),(R Z5180 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2207,(R Z6829 u28 28),Z2207,Z2207⟩,⟨(R u57 Z2933 57),(R (R Z7766 u28 28) u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4486 u100 100),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1232 u96 96),(R Z5447 u100 100),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2345 u125 125),(R Z6998 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u76 Z586 76),Z4704,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1701 65),(R Z5695 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),(R Z7290 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3527⟩,⟨⟨(R u71 Z739 71),Z5036,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z5833,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨Z2758,Z7605,Z2758,Z2758⟩,Z3762⟩⟩,⟨⟨⟨Z194,(R Z4131 u84 84),Z194,Z194⟩,⟨(R u82 Z1103 82),(R Z5248 u100 100),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2233,Z6856,Z2233,Z2233⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7802,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4567,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1366 u28 28),Z5475,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2384 126),Z7107,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3357⟩,⟨⟨(R u93 Z631 93),(R Z4918 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1762 u100 100),Z5762,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u82 Z2596 82),Z7433,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3617⟩,⟨⟨(R u76 Z795 76),(R Z5065 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u71 Z2019 71),Z5866,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7684,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u82 Z913 82) u84 84),(R (R Z5134 u84 84) u100 100),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u121 Z2119 121),(R Z6721 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2852,Z7717,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z314 7),Z4223,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),Z5280,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2267 u12 12),Z6911,(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u76 Z481 76),Z4635,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5663 u100 100),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2448 u127 127),Z7220,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3430⟩,⟨⟨Z678,Z4962,Z678,Z678⟩,⟨Z1822,Z5790,Z1822,Z1822⟩,⟨Z2649,Z7461,Z2649,Z2649⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5165 u84 84),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z2173,Z6771,Z2173,Z2173⟩,⟨Z2905,(R Z7742 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R u71 Z332 71),Z4355,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1195,Z5299,Z1195,Z1195⟩,⟨(R Z2318 u61 61),Z6975,(R Z2318 u61 61),(R Z2318 u61 61)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z573 76),Z4675,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5681 u100 100),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2490,Z7261,Z2490,Z2490⟩,Z3475⟩,⟨⟨(R u7 Z707 7),Z5018,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1909,Z5814,Z1909,Z1909⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7578 u28 28),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4086,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1072,(R Z5188 u84 84),Z1072,Z1072⟩,⟨Z2213,(R Z6837 u52 52),Z2213,Z2213⟩,⟨(R u57 Z2940 57),Z7772,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4494 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1251 57),(R Z5451 u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u62 Z2351 62),Z7009,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3322⟩,⟨⟨(R u76 Z592 76),Z4716,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1712,(R Z5700 u100 100),Z1712,Z1712⟩,⟨(R u121 Z2541 121),Z7346,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3533⟩,⟨⟨(R u71 Z746 71),Z5042,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1977,Z5841,Z1977,Z1977⟩,⟨(R Z2767 u125 125),Z7622,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4144 u84 84) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,(R Z5252 u100 100),Z1112,Z1112⟩,⟨Z2237,(R Z6861 u52 52),Z2237,Z2237⟩,⟨(R u57 Z3021 57),Z7820,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z440,Z4576,Z440,Z440⟩,⟨Z1384,Z5481,Z1384,Z1384⟩,⟨(R Z2396 u102 102),Z7124,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3375⟩,⟨⟨(R u93 Z641 93),Z4927,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1773,Z5766,Z1773,Z1773⟩,⟨(R Z2607 u122 122),Z7437,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3627⟩,⟨⟨(R Z808 u96 96),(R Z5070 u84 84),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u40 Z2035 40),(R Z6061 u28 28),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u126 Z2803 126),(R Z7691 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z5094 u84 84),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z6493 u28 28),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R Z2821 u102 102),Z7698,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z247,(R Z4167 u84 84),Z247,Z247⟩,⟨Z1129,Z5268,Z1129,Z1129⟩,⟨Z2242,(R Z6867 u52 52),Z2242,Z2242⟩,⟨(R u57 Z3033 57),Z7829,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4593,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1390 u89 89),Z5488,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u63 Z2413 63),Z7145,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3388⟩,⟨⟨Z654,Z4932,Z654,Z654⟩,⟨Z1791,Z5772,Z1791,Z1791⟩,⟨(R Z2635 u52 52),(R Z7445 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R Z5150 u84 84),Z935,Z935⟩,⟨(R u121 Z2128 121),Z6732,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2864,(R Z7728 u52 52),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z320 71),Z4239,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z5286,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2275 76),Z6931,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3114⟩,⟨⟨Z493,Z4649,Z493,Z493⟩,⟨(R u32 Z1559 32),(R Z5668 u100 100),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R Z2453 u127 127),Z7241,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3449⟩,⟨⟨Z685,(R Z4995 u100 100),Z685,Z685⟩,⟨(R u40 Z1831 40),Z5797,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2663,Z7468,Z2663,Z2663⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3903 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1044 u29 29),(R Z5172 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2186 u122 122),Z6786,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2922,(R Z7751 u28 28),Z2922,Z2922⟩⟩,⟨⟨(R u7 Z337 7),(R Z4474 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u32 Z1202 32),Z5305,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2330,Z6985,Z2330,Z2330⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z579 76),Z4683,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1680,(R Z5687 u100 100),Z1680,Z1680⟩,⟨Z2503,(R Z7270 u52 52),Z2503,Z2503⟩,Z3510⟩,⟨⟨(R u7 Z719 7),Z5027,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1921 u102 102),Z5821,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2743 u61 61),(R Z7591 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3753⟩⟩,⟨⟨⟨Z141,Z4099,Z141,Z141⟩,⟨Z1090,Z5214,Z1090,Z1090⟩,⟨Z2222,(R Z6845 u28 28),Z2222,Z2222⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7792 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4503 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1353,Z5467,Z1353,Z1353⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z7025 u52 52),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3335⟩,⟨⟨(R u76 Z597 76),(R (R Z4909 u84 84) u100 100),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u38 Z1729 38),Z5754,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u121 Z2550 121),Z7370,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3574⟩,⟨⟨(R u32 Z761 32),Z5049,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u7 Z1990 7),Z5854,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2774 62),Z7635,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 (R u82 Z895 82) 90),(R Z5100 u84 84),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u57 Z2086 57),(R Z6525 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 Z2833 63),Z7708,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z290,(R Z4180 u84 84),Z290,Z290⟩,⟨(R u7 Z1139 7),Z5272,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2247,Z6880,Z2247,Z2247⟩,⟨(R u121 Z3058 121),(R Z7849 u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u90 Z472 90),Z4603,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1424 90),Z5492,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2428,Z7157,Z2428,Z2428⟩,Z3415⟩,⟨⟨Z666,(R Z4954 u100 100),Z666,Z666⟩,⟨(R Z1813 u100 100),Z5777,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2642,(R (R Z7451 u28 28) u52 52),Z2642,Z2642⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3876,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,(R Z5155 u84 84),Z958,Z958⟩,⟨Z2157,Z6741,Z2157,Z2157⟩,⟨(R Z2875 u127 127),(R Z7733 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4322 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z5290,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2284 76),Z6939,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u76 Z523 76),Z4654,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u93 Z1591 93),(R Z5673 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2461,(R Z7249 u28 28),Z2461,Z2461⟩,Z3455⟩,⟨⟨Z696,(R Z4999 u100 100),Z696,Z696⟩,⟨Z1871,Z5803,Z1871,Z1871⟩,⟨Z2694,(R Z7477 u52 52),Z2694,Z2694⟩,Z3719⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4055,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u93 Z1051 93),(R Z5176 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2194,Z6814,Z2194,Z2194⟩,⟨(R Z2928 u104 104),(R Z7763 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4480 u100 100),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5444 u100 100),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2339,(R Z6994 u28 28),Z2339,Z2339⟩,(R u126 Z3301 126)⟩,⟨⟨(R u76 Z583 76),Z4698,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1695 65),(R Z5691 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,Z7277,Z2507,Z2507⟩,Z3519⟩,⟨⟨(R u7 Z725 7),Z5032,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5826,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2752,(R Z7596 u28 28),Z2752,Z2752⟩,Z3758⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4114,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1100,Z5218,Z1100,Z1100⟩,⟨Z2228,Z6849,Z2228,Z2228⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7799,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4559,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1362 u28 28),Z5471,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z7074,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3352⟩,⟨⟨Z621,(R Z4915 u84 84),Z621,Z621⟩,⟨(R (R Z1759 u100 100) u102 102),Z5758,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R Z2582 u18 18) u52 52),Z7416,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3614⟩,⟨⟨(R u76 Z785 76),(R (R Z5061 u84 84) u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u7 Z1997 7),Z5860,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2783 62),Z7672,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R Z5131 u84 84) u100 100),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u121 Z2112 121),Z6713,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 Z2840 63),Z7714,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z297 u102 102),Z4215,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1146 7),Z5277,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,Z6906,Z2254,Z2254⟩,Z3071⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4624,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5501,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2434,Z7194,Z2434,Z2434⟩,Z3425⟩,⟨⟨Z675,Z4959,Z675,Z675⟩,⟨Z1817,Z5784,Z1817,Z1817⟩,⟨Z2646,Z7457,Z2646,Z2646⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R Z5161 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2162,Z6757,Z2162,Z2162⟩,⟨Z2882,(R (R Z7739 u28 28) u52 52),Z2882,Z2882⟩⟩,⟨⟨(R u71 Z329 71),Z4343,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1189,Z5295,Z1189,Z1189⟩,⟨Z2297,Z6964,Z2297,Z2297⟩,(R u62 Z3192 62)⟩,⟨⟨Z532,Z4663,Z532,Z532⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z5677 u100 100),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨Z2481,(R (R Z7255 u28 28) u52 52),Z2481,Z2481⟩,Z3470⟩,⟨⟨(R Z703 u94 94),Z5014,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1883,Z5809,Z1883,Z1883⟩,⟨(R Z2714 u84 84),(R Z7486 u52 52),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4075 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1060 93),(R Z5181 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2208,Z6831,Z2208,Z2208⟩,⟨(R u57 Z2935 57),(R Z7767 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4490 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5448 u100 100),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2346 u125 125),(R (R Z6999 u28 28) u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3318⟩,⟨⟨(R u76 Z587 76),Z4709,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1703 65),(R Z5696 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),Z7300,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3528⟩,⟨⟨(R u71 Z740 71),Z5037,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u38 Z1942 38),Z5835,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2761,Z7612,Z2761,Z2761⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4141 u84 84) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5249 u100 100),Z1105,Z1105⟩,⟨Z2234,Z6857,Z2234,Z2234⟩,⟨Z3018,Z7812,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),Z4568,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,Z5476,Z1372,Z1372⟩,⟨(R u126 Z2386 126),Z7117,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3359⟩,⟨⟨Z632,(R Z4919 u84 84),Z632,Z632⟩,⟨(R (R Z1764 u100 100) u102 102),Z5763,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u82 Z2599 82),(R Z7434 u28 28),(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3618⟩,⟨⟨(R u76 Z797 76),(R Z5066 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u71 Z2021 71),Z5869,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2790 62),(R Z7688 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R (R Z5135 u84 84) u100 100),Z917,Z917⟩,⟨(R u121 Z2121 121),Z6723,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2854,Z7719,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z316 7),Z4227,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),Z5281,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2269,Z6916,Z2269,Z2269⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4636,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R Z5664 u100 100),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2449,Z7227,Z2449,Z2449⟩,Z3441⟩,⟨⟨Z679,Z4964,Z679,Z679⟩,⟨(R u40 Z1823 40),Z5791,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2652,Z7464,Z2652,Z2652⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5166 u84 84),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z2177,Z6772,Z2177,Z2177⟩,⟨Z2909,(R Z7744 u28 28),Z2909,Z2909⟩⟩,⟨⟨(R u71 Z333 71),Z4358,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u32 Z1196 32),Z5300,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2319 u61 61),Z6976,(R Z2319 u61 61),(R Z2319 u61 61)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u76 Z574 76),Z4677,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z5682 u100 100),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨Z2493,Z7264,Z2493,Z2493⟩,Z3498⟩,⟨⟨(R u7 Z710 7),Z5019,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1911,Z5817,Z1911,Z1911⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z7586 u52 52),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4087,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z5190 u84 84),Z1076,Z1076⟩,⟨Z2216,(R Z6839 u28 28),Z2216,Z2216⟩,⟨(R u57 Z2941 57),Z7778,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4495 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5452 u100 100),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u62 Z2354 62),Z7018,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3324⟩,⟨⟨(R u76 Z593 76),Z4723,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u38 Z1713 38),(R Z5702 u100 100),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u121 Z2542 121),(R Z7354 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3534⟩,⟨⟨(R u71 Z748 71),Z5043,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5845,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R Z2769 u125 125),Z7627,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4151 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u82 Z1114 82),(R Z5253 u100 100),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2238,Z6862,Z2238,Z2238⟩,⟨(R u57 Z3022 57),(R Z7821 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z447,Z4579,Z447,Z447⟩,⟨Z1385,Z5482,Z1385,Z1385⟩,⟨Z2401,Z7127,Z2401,Z2401⟩,Z3382⟩,⟨⟨(R u93 Z644 93),Z4928,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1782,Z5768,Z1782,Z1782⟩,⟨Z2613,Z7440,Z2613,Z2613⟩,Z3633⟩,⟨⟨Z811,(R Z5071 u84 84),Z811,Z811⟩,⟨(R u40 Z2038 40),Z6073,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u126 Z2807 126),(R Z7693 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5095 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z2047 40),Z6497,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2825,Z7701,Z2825,Z2825⟩⟩,⟨⟨(R u38 Z267 38),(R Z4171 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1132 7),Z5269,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2243,(R Z6872 u52 52),Z2243,Z2243⟩,⟨(R u121 Z3046 121),(R Z7830 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4594,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1391 u89 89),Z5489,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u63 Z2415 63),Z7148,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3390⟩,⟨⟨Z657,Z4933,Z657,Z657⟩,⟨Z1802,Z5774,Z1802,Z1802⟩,⟨(R Z2637 u52 52),(R Z7446 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,(R Z5151 u84 84),Z938,Z938⟩,⟨Z2131,Z6733,Z2131,Z2131⟩,⟨(R Z2872 u127 127),Z7729,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4243,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5287,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2278 76),Z6935,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3117⟩,⟨⟨(R Z514 u12 12),Z4650,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u63 (R u32 Z1560 32) 63),(R Z5669 u100 100),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2454,Z7244,Z2454,Z2454⟩,Z3451⟩,⟨⟨Z687,(R Z4996 u100 100),Z687,Z687⟩,⟨Z1833,Z5798,Z1833,Z1833⟩,⟨Z2664,Z7471,Z2664,Z2664⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3927 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R Z5173 u84 84),Z1046,Z1046⟩,⟨(R Z2187 u122 122),(R Z6808 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2925 u104 104),(R (R Z7752 u28 28) u52 52),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4475 u100 100),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1205,Z5307,Z1205,Z1205⟩,⟨Z2332,Z6988,Z2332,Z2332⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z580 76),Z4687,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1689 65),(R Z5688 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2504 u104 104),Z7271,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3512⟩,⟨⟨(R u7 Z720 7),Z5029,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1922 u102 102),Z5823,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2744 u61 61),(R Z7593 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3754⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4103,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1092,Z5215,Z1092,Z1092⟩,⟨Z2223,(R (R Z6846 u28 28) u52 52),Z2223,Z2223⟩,⟨(R u121 Z2955 121),(R Z7794 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4504 u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1355,Z5468,Z1355,Z1355⟩,⟨(R u62 Z2364 62),(R Z7032 u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3339⟩,⟨⟨(R u76 Z598 76),(R Z4911 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1736,Z5755,Z1736,Z1736⟩,⟨(R u121 Z2551 121),Z7376,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3575⟩,⟨⟨(R u32 Z772 32),Z5052,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u7 Z1992 7),Z5855,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2777 62),Z7636,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z897 82),(R (R Z5128 u84 84) u100 100),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u57 Z2089 57),Z6529,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z2834 63),(R Z7710 u52 52),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z294,(R Z4183 u84 84),Z294,Z294⟩,⟨(R u7 Z1141 7),Z5273,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,(R Z6881 u52 52),Z2248,Z2248⟩,⟨(R u121 Z3059 121),(R Z7852 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z473,Z4607,Z473,Z473⟩,⟨(R u76 Z1430 76),Z5495,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2429,(R Z7168 u52 52),Z2429,Z2429⟩,Z3417⟩,⟨⟨Z667,Z4956,Z667,Z667⟩,⟨(R Z1814 u100 100),Z5779,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2643,(R Z7452 u28 28),Z2643,Z2643⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z961,(R Z5157 u84 84),Z961,Z961⟩,⟨Z2159,Z6744,Z2159,Z2159⟩,⟨(R Z2876 u127 127),(R Z7734 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4337,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,Z5292,Z1182,Z1182⟩,⟨(R u76 Z2287 76),Z6943,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u76 Z525 76),Z4655,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5674 u100 100),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u40 Z2463 40),(R Z7250 u28 28),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3456⟩,⟨⟨(R Z699 u94 94),(R Z5000 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u38 Z1873 38),Z5805,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2697,Z7483,Z2697,Z2697⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4056,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1054 93),(R Z5178 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2196,Z6821,Z2196,Z2196⟩,⟨(R Z2929 u104 104),(R (R Z7764 u28 28) u52 52),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4482 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5445 u100 100),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2342 u125 125),(R Z6995 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z584 76),Z4699,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u65 Z1698 65),(R Z5693 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),(R Z7281 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3521⟩,⟨⟨(R u71 Z733 71),Z5033,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5830,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨Z2755,Z7601,Z2755,Z2755⟩,Z3759⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4115,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1101 u18 18),Z5219,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2230,Z6852,Z2230,Z2230⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7800,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4562,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),Z5473,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2377 126),Z7075,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3353⟩,⟨⟨(R Z623 u29 29),(R Z4916 u84 84),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5759,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2586 u18 18) u52 52),Z7423,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3615⟩,⟨⟨Z788,(R Z5063 u84 84),Z788,Z788⟩,⟨(R u71 Z2016 71),Z5863,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u38 Z2786 38) 62),(R Z7676 u52 52),(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z909 82),(R (R Z5132 u84 84) u100 100),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u121 Z2115 121),Z6715,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 Z2842 63),Z7715,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z298 u102 102),Z4219,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1148 7),Z5278,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2256,Z6909,Z2256,Z2256⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u76 Z479 76),Z4627,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5504,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2438,Z7195,Z2438,Z2438⟩,Z3427⟩,⟨⟨Z676,Z4960,Z676,Z676⟩,⟨(R u40 Z1819 40),Z5786,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2647,Z7458,Z2647,Z2647⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R Z5162 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2164,(R Z6762 u52 52),Z2164,Z2164⟩,⟨(R u40 Z2888 40),(R Z7740 u28 28),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u71 Z330 71),Z4347,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u32 Z1191 32),Z5296,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2310,Z6967,Z2310,Z2310⟩,(R u62 Z3193 62)⟩,⟨⟨Z535,Z4666,Z535,Z535⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z5678 u100 100),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨Z2484,(R Z7256 u28 28),Z2484,Z2484⟩,Z3471⟩,⟨⟨(R Z704 u94 94),Z5015,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1897,Z5811,Z1897,Z1897⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z7568 u28 28),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4082,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1064 93),(R Z5184 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2210,Z6832,Z2210,Z2210⟩,⟨(R u57 Z2936 57),(R (R Z7768 u28 28) u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4491 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5449 u100 100),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R Z2347 u125 125),Z7002,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3319⟩,⟨⟨(R u76 Z588 76),Z4711,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1704 65),(R Z5698 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),(R Z7322 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3530⟩,⟨⟨(R u71 Z742 71),Z5038,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u38 Z1943 38),Z5838,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2764,(R Z7616 u52 52),Z2764,Z2764⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4142 u84 84) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z1108 82),(R Z5250 u100 100),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2235,Z6859,Z2235,Z2235⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7813 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4571,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1374,Z5477,Z1374,Z1374⟩,⟨(R u126 Z2390 126),Z7119,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3372⟩,⟨⟨(R u93 Z635 93),Z4922,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1765,Z5764,Z1765,Z1765⟩,⟨(R u82 Z2602 82),Z7435,(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3619⟩,⟨⟨Z799,(R Z5067 u84 84),Z799,Z799⟩,⟨(R u71 Z2022 71),Z6041,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7689 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,(R (R Z5136 u84 84) u100 100),Z922,Z922⟩,⟨(R u121 Z2123 121),Z6724,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2855,(R Z7721 u52 52),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z317 7),Z4231,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z5282,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2271,Z6920,Z2271,Z2271⟩,Z3102⟩,⟨⟨(R u90 Z483 90),Z4639,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R Z5665 u100 100),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R Z2450 u127 127),Z7237,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3443⟩,⟨⟨Z680,(R Z4992 u100 100),Z680,Z680⟩,⟨(R u40 Z1825 40),Z5792,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2660,Z7465,Z2660,Z2660⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5167 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2180,Z6775,Z2180,Z2180⟩,⟨Z2911,(R Z7745 u28 28),Z2911,Z2911⟩⟩,⟨⟨Z334,Z4359,Z334,Z334⟩,⟨(R u32 Z1197 32),Z5301,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2320 u61 61),Z6981,(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z575 76),Z4679,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1659,(R Z5683 u100 100),Z1659,Z1659⟩,⟨Z2499,Z7265,Z2499,Z2499⟩,Z3500⟩,⟨⟨(R u7 Z713 7),Z5021,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1914,Z5818,Z1914,Z1914⟩,⟨Z2719,(R Z7588 u28 28),Z2719,Z2719⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4091,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1078,(R Z5210 u100 100),Z1078,Z1078⟩,⟨Z2217,(R Z6840 u28 28),Z2217,Z2217⟩,⟨(R u57 Z2945 57),(R Z7780 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4498 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5464,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z7020 u52 52),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3326⟩,⟨⟨(R u76 Z594 76),Z4724,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u38 Z1723 38),(R Z5703 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u121 Z2544 121),(R Z7358 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3545⟩,⟨⟨(R u71 Z749 71),Z5044,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5848,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R Z2770 u125 125),(R Z7630 u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4159 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u82 Z1115 82),(R Z5254 u100 100),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2239,Z6863,Z2239,Z2239⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7822,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z458,Z4581,Z458,Z458⟩,⟨Z1386,Z5484,Z1386,Z1386⟩,⟨Z2402,(R Z7129 u28 28),Z2402,Z2402⟩,Z3384⟩,⟨⟨Z647,Z4929,Z647,Z647⟩,⟨Z1787,Z5769,Z1787,Z1787⟩,⟨Z2629,(R Z7442 u52 52),Z2629,Z2629⟩,Z3637⟩,⟨⟨(R u1 Z823 1),(R (R Z5090 u84 84) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z6305,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u126 Z2809 126),(R Z7694 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33557 ok33557)
