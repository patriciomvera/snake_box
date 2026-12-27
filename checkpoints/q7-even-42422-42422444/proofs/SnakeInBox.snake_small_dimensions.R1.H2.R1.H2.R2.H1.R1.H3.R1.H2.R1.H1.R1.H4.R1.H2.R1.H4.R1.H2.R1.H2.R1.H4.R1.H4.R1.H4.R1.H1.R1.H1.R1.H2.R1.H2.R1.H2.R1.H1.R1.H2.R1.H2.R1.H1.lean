import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s39471 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309887) (lf 7231889370199221420052) (lf 155653)) (node (lf 90068884532267569981440010) (lf 1080973869248479243) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027399367) (lf 8855274919476792344620) (lf 14027399367) (lf 14027399367)) (node (lf 13208400242012121219142) (lf 1035953272311824484) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 900799099506311300) (lf 3391851) (lf 101165808435226) (lf 900799099506311300)) (node (lf 62125695672337) (lf 1117021359777448042) (lf 62125695672337) (lf 62125695672337)) (node (lf 7449862223) (lf 8043645207327418089526) (lf 7449862223) (lf 7449862223)) (node (lf 16175177963) (lf 747682208390889498) (lf 16175177963) (lf 16175177963))) (node (node (lf 1204243) (lf 123154362794008) (lf 936839987327189028) (lf 1204243)) (node (lf 136352328261814) (lf 1117002666804314136) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510330785941) (lf 8633977048683239768122) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007715) (lf 792721504474628104) (lf 1007715) (lf 1007715))) (node (node (lf 6375596055) (lf 1053942377691824182) (lf 891813893100847152) (lf 6375596055)) (node (lf 5570601027) (lf 954868679756480552) (lf 5570601027) (lf 5570601027)) (node (lf 1576312652513787934) (lf 8634058116775067467840) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3244301) (lf 6272568601973985820684) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3227975) (lf 7674737328758622568468) (lf 1335431)) (node (lf 24741897609229) (lf 136353133191288) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979607107) (lf 8412616112101741101100) (lf 58829979607107) (lf 58829979607107)) (node (lf 1044962122311188646) (lf 8634085149367948017748) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 95117487743109) (lf 3359091) (lf 1044926383350136858) (lf 95117487743109)) (node (lf 1080961229026328720) (lf 136347495235608) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53331750363153) (lf 954875283403079734) (lf 53331750363153) (lf 53331750363153)) (node (lf 110620845065368920025317422) (lf 127554489901094) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 13691346984) (lf 130854232637476) (lf 1220629)) (node (lf 104466155389082) (lf 1080987063388209176) (lf 104466155389082) (lf 104466155389082)) (node (lf 122059885166742) (lf 8855392020763685584954) (lf 122059885166742) (lf 122059885166742)) (node (lf 7986798647) (lf 7305658325498614562824) (lf 7986798647) (lf 7986798647))) (node (node (lf 123158188531870) (lf 1026922976333217799) (lf 127556503666756) (lf 123158188531870)) (node (lf 55530236715075) (lf 123158993305640) (lf 55530236715075) (lf 55530236715075)) (node (lf 1585320401457348688) (lf 9150666030031676768320) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408153) (lf 891800696545394700) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3375445) (lf 882793497961725974) (lf 2483200005)) (node (lf 129754184654988) (lf 1080983766396960858) (lf 129754184654988) (lf 129754184654988)) (node (lf 8634058124478159274122) (lf 8855392013067104190508) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117020816129425608) (lf 8486529214475047567450) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1187975) (lf 3391869) (lf 891803996422455334) (lf 1187975)) (node (lf 12550824099) (lf 1026920777309929496) (lf 12550824099) (lf 12550824099)) (node (lf 132505178579089) (lf 8634058111277509328950) (lf 132505178579089) (lf 132505178579089)) (node (lf 8855513644349823500462) (lf 7231754255613330292744) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 819742003734659206) (lf 900814492534374444) (lf 1044931881713664038) (lf 819742003734659206)) (node (lf 11732417495893935505438) (lf 981879282806915112) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 104576584825608357357961242) (lf 8634112156672061128762) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 761917) (lf 7305766411889671651336) (lf 761917) (lf 761917))) (node (node (lf 55528357437477) (lf 1026926274868150279) (lf 8191291225207982391364) (lf 55528357437477)) (node (lf 125907840311429) (lf 1026943867054456872) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778806339) (lf 8265123239698251857992) (lf 6778806339) (lf 6778806339)) (node (lf 3211559) (lf 1044942875085275148) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3440993) (lf 7305703369191469744150) (lf 1237127)) (node (lf 11745452199) (lf 1080989263955099748) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898132676) (lf 9150638997438796218412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407411962059) (lf 9150666047623862812768) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473613) (lf 9328459800) (lf 891817190561988670) (lf 3288473613)) (node (lf 101717107957911) (lf 954868679756480536) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916739) (lf 7379562422871689527354) (lf 14295916739) (lf 14295916739)) (node (lf 132507057856689) (lf 1044916486537379848) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 981886983952621706) (lf 837769595309211702) (lf 1044943976341749798) (lf 981886983952621706)) (node (lf 1441187619047702576) (lf 1053942375476805672) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241869909) (lf 981896881838440512) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 720657313635139596) (lf 3318163) (lf 3318163))) (node (node (lf 1035923583015338118) (lf 112163608944712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007486189767) (lf 8043600165833586163756) (lf 127007486189767) (lf 127007486189767)) (node (lf 13134604257418382426180) (lf 8855473093253559795784) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178801) (lf 882793497827508244) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3440961) (lf 1044931880505704468) (lf 286731)) (node (lf 129204227498147) (lf 116561923858516) (lf 129204227498147) (lf 129204227498147)) (node (lf 128106595147913) (lf 7822284272944942678060) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407277777123) (lf 1080990368097239142) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 106507) (lf 3539307) (lf 936836693758705690) (lf 106507)) (node (lf 91880723694654925561987088) (lf 100059182333976) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16040730831) (lf 8633941017687197483062) (lf 16040730831) (lf 16040730831)) (node (lf 16175177957) (lf 96767761670192) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422740499) (lf 128651921014808) (lf 882798990016725028) (lf 3422740499)) (node (lf 32439015923739) (lf 136353133035544) (lf 32439015923739) (lf 32439015923739)) (node (lf 14295802005) (lf 981896881435787322) (lf 14295802005) (lf 14295802005)) (node (lf 811059) (lf 936836692550746120) (lf 811059) (lf 811059))) (node (node (lf 12819112095) (lf 1080963975456096310) (lf 7305793455477668479024) (lf 12819112095)) (node (lf 6644392003) (lf 1053947873035026472) (lf 6644392003) (lf 6644392003)) (node (lf 15101321435) (lf 8486511185782886891584) (lf 15101321435) (lf 15101321435)) (node (lf 3211535) (lf 1044917586317459468) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3408201) (lf 7674755343157132083220) (lf 1597579)) (node (lf 26941055082509) (lf 1026937272333533268) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385788735498) (lf 9150485875051465343020) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835916005) (lf 8634103163766457532500) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 918813498284261508) (lf 3539315) (lf 7453250302382673575962) (lf 918813498284261508)) (node (lf 1466419) (lf 900814488306286616) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540187664) (lf 1035940076695896118) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507192090855) (lf 855780694075883568) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10182981044251920580612) (lf 123154362794024) (lf 936857579513495588) (lf 10182981044251920580612)) (node (lf 4094124077) (lf 1080989262411497496) (lf 4094124077) (lf 4094124077)) (node (lf 1843401) (lf 8486484160886587736122) (lf 1843401) (lf 1843401)) (node (lf 206716307161204) (lf 7231889363602151653384) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1335331) (lf 1035930178205564986) (lf 127556637884486) (lf 1335331)) (node (lf 11953868501719538221060) (lf 136353133035560) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 123710025212113) (lf 1026932878649098312) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195163) (lf 127552744357900) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 127554087469078) (lf 10000343173)) (node (lf 4228259887) (lf 1026943869403299936) (lf 4228259887) (lf 4228259887)) (node (lf 114912724082829) (lf 8855419034664868462636) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030211084363) (lf 8634112174264247173210) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1302667) (lf 3506557) (lf 127554758639658) (lf 1302667)) (node (lf 12349489300) (lf 864793387331960856) (lf 12349489300) (lf 12349489300)) (node (lf 8265082710607389065360) (lf 8634085132875273601078) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129722499121) (lf 5534689829625983565832) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 153933305774088) (lf 954857688331354156) (lf 891813892429758502) (lf 153933305774088)) (node (lf 106115691405471) (lf 1053936877918584872) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610379350219) (lf 9150639005135377612858) (lf 122610379350219) (lf 122610379350219)) (node (lf 16040845503) (lf 8191237149027105013768) (lf 16040845503) (lf 16040845503))) (node (node (lf 10773348921001831055364) (lf 1053947873035026439) (lf 1044949476047454278) (lf 10773348921001831055364)) (node (lf 8412634141899923931268) (lf 1117015860944044072) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504023779) (lf 8855419050058031251528) (lf 15504023779) (lf 15504023779)) (node (lf 3326247) (lf 7231799298206673846292) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541666164741) (lf 3375461) (lf 936849887629803542) (lf 22541666164741)) (node (lf 16040452263) (lf 1053968763756265483) (lf 16040452263) (lf 16040452263)) (node (lf 8707854107422429315212) (lf 918836590779252790) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071986469458690250) (lf 9150639028225121796196) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5436219409) (lf 100064886702104) (lf 936856485370658884) (lf 5436219409)) (node (lf 105015642841255) (lf 1035933474257109016) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728659) (lf 8265006138411358617658) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587504) (lf 828744803935240200) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 4093861909) (lf 112162400985142) (lf 1044931881982099498) (lf 4093861909)) (node (lf 175926223011888) (lf 900822184887795752) (lf 175926223011888) (lf 175926223011888)) (node (lf 761941) (lf 1080976073640771648) (lf 761941) (lf 761941)) (node (lf 3482023) (lf 6493920523659648335884) (lf 3482023) (lf 3482023))) (node (node (lf 26940786663461) (lf 981894679258415176) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503843527) (lf 8633895976193365557292) (lf 15503843527) (lf 15503843527)) (node (lf 128108474425541) (lf 9150666034429723279432) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359031) (lf 127554087452692) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 127555698065428) (lf 548899)) (node (lf 8633913991695816810634) (lf 123158993657952) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13490495625) (lf 8486367059599694495788) (lf 13490495625) (lf 13490495625)) (node (lf 131407277777063) (lf 1117024662674407536) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155211) (lf 3342703) (lf 765696601867190298) (lf 1155211)) (node (lf 132503030849709) (lf 13690535960) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966972615) (lf 7822320307239519846454) (lf 14966972615) (lf 14966972615)) (node (lf 15906676909) (lf 108862389575750) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 100064618266664) (lf 882802288551657508) (lf 10403094675)) (node (lf 94905178115550791936065562) (lf 1053958868151468056) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1728711) (lf 1053954475473846330) (lf 1728711) (lf 1728711)) (node (lf 1859763) (lf 792708304429416456) (lf 1859763) (lf 1859763))) (node (node (lf 14966579355) (lf 900822189115768890) (lf 1044943977012838448) (lf 14966579355)) (node (lf 15235326147) (lf 954873077803057192) (lf 15235326147) (lf 15235326147)) (node (lf 14967070927) (lf 8486529200181396406336) (lf 14967070927) (lf 14967070927)) (node (lf 3326223) (lf 6493947545257412608012) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 720660612841160726) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 1080980467862077524) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410282221763) (lf 1035940076024807468) (lf 120410282221763) (lf 120410282221763)) (node (lf 136904835915977) (lf 8855473099850629562452) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 253969) (lf 3424633) (lf 96767761055780) (lf 253969)) (node (lf 3959840787) (lf 1080958476085461016) (lf 3959840787) (lf 3959840787)) (node (lf 132505178595533) (lf 8043735279319965663286) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058031) (lf 114361558278224) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 128652189450280) (lf 127558247759908) (lf 1237015)) (node (lf 499757) (lf 1117021358502264856) (lf 499757) (lf 499757)) (node (lf 16711950537) (lf 8412724206189379584058) (lf 16711950537) (lf 16711950537)) (node (lf 1007723) (lf 7305703361494888349704) (lf 1007723) (lf 1007723))) (node (node (lf 2886000675) (lf 1080966174479351866) (lf 127557308973136) (lf 2886000675)) (node (lf 117111747289283) (lf 1053958868151468072) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101305041) (lf 1117004871196672072) (lf 15101305041) (lf 15101305041)) (node (lf 3375389) (lf 1044928581433901068) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 891795194289356822) (lf 13221666949)) (node (lf 7449468971) (lf 1053965467436007520) (lf 7449468971) (lf 7449468971)) (node (lf 121509793849485) (lf 8486529189186280128556) (lf 121509793849485) (lf 121509793849485)) (node (lf 61030076604459) (lf 9150639022727563657306) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433735) (lf 9060024331) (lf 127555161292848) (lf 1433735)) (node (lf 30239992635415) (lf 981886979388424216) (lf 30239992635415) (lf 30239992635415)) (node (lf 8855446076609772716176) (lf 8634103147273783115830) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1657386792661942320) (lf 6493920521460625080328) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 6107389979) (lf 1035922481355735084) (lf 127555698212902) (lf 6107389979)) (node (lf 12953575583) (lf 864791188308672552) (lf 12953575583) (lf 12953575583)) (node (lf 122610245001371) (lf 8043681241621995257920) (lf 122610245001371) (lf 122610245001371)) (node (lf 15973728446) (lf 8191246156226359771144) (lf 15973728446) (lf 15973728446))) (node (node (lf 56628540137507) (lf 1080969473014235200) (lf 1071984268622544976) (lf 56628540137507)) (node (lf 1630279) (lf 1080992560946429992) (lf 1630279) (lf 1630279)) (node (lf 15772475619) (lf 8634085142770878251080) (lf 15772475619) (lf 15772475619)) (node (lf 3162411) (lf 720660612706942996) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926082057) (lf 3506533) (lf 7674728322658879438870) (lf 40134926082057)) (node (lf 35737416622125) (lf 1080990363735162982) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465223) (lf 8412553067204515938358) (lf 5436465223) (lf 5436465223)) (node (lf 1071985919098699946) (lf 9150666050922397696102) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14026940557) (lf 102263909990424) (lf 127556637687878) (lf 14026940557)) (node (lf 855785096552530070) (lf 112163608395800) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 51132995625029) (lf 8855301948771138011194) (lf 51132995625029) (lf 51132995625029)) (node (lf 974965) (lf 1044917586049024008) (lf 974965) (lf 974965))) (node (node (lf 1279072875734843404) (lf 981884783653765174) (lf 999900283755282474) (lf 1279072875734843404)) (node (lf 106115288670369) (lf 1008908577555300392) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305045) (lf 8412670166292385923136) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 7305577262904345001996) (lf 3178761) (lf 3178761))) (node (node (lf 1333091880732508196) (lf 1026930675263766600) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 40136939708425) (lf 7379535393577343860780) (lf 40136939708425) (lf 40136939708425)) (node (lf 127558718603460) (lf 1117009269511618644) (lf 127558718603460) (lf 127558718603460)) (node (lf 3359035) (lf 891794094777729044) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 7674728321559367811092) (lf 1204357)) (node (lf 26941055131685) (lf 128656551796842) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638012041) (lf 918844286689673260) (lf 15638012041) (lf 15638012041)) (node (lf 127008828350631) (lf 8855419056655101018196) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155085) (lf 3457393) (lf 127553683882010) (lf 1155085)) (node (lf 132503030833297) (lf 125351036780568) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712209) (lf 8486403093894271664182) (lf 1712209) (lf 1712209)) (node (lf 62129856929895) (lf 96764875374628) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013723795) (lf 105562176487464) (lf 107764488110116) (lf 12013723795)) (node (lf 105015911211163) (lf 1080983764853276696) (lf 105015911211163) (lf 105015911211163)) (node (lf 1630359) (lf 8265096210403906191418) (lf 1630359) (lf 1630359)) (node (lf 958565) (lf 127552475922440) (lf 958565) (lf 958565))) (node (node (lf 123708011454623) (lf 954865384912748602) (lf 936853188446388286) (lf 123708011454623)) (node (lf 14161633475) (lf 1053952271081603112) (lf 14161633475) (lf 14161633475)) (node (lf 1826975) (lf 8855473088855513284672) (lf 1826975) (lf 1826975)) (node (lf 3227927) (lf 747685508469276684) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3211601) (lf 1044919786011836438) (lf 4630585349)) (node (lf 96768634470540) (lf 1008926172627337306) (lf 96768634470540) (lf 96768634470540)) (node (lf 8043708269824413548682) (lf 8043735273822407524396) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905372803273) (lf 9150666041026793046100) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 385055) (lf 3539321) (lf 765703206855852070) (lf 385055)) (node (lf 1466515) (lf 900819985864507416) (lf 1466515) (lf 1466515)) (node (lf 132505178579145) (lf 8634031089679745056822) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040943823) (lf 720652915320127496) (lf 16040943823) (lf 16040943823))) (node (node (lf 10256524826167014998022) (lf 136348770959400) (lf 828759099599880230) (lf 10256524826167014998022)) (node (lf 35738356244511) (lf 864785690750451752) (lf 35738356244511) (lf 35738356244511)) (node (lf 51133398212635) (lf 9150593969139103825978) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007709) (lf 891813890416492552) (lf 1007709) (lf 1007709))) (node (node (lf 12013887651) (lf 900825487919087680) (lf 7453376426261984362564) (lf 12013887651)) (node (lf 125908377215173) (lf 1026940568519524392) (lf 125908377215173) (lf 125908377215173)) (node (lf 1013431976714698912) (lf 8486457146985404858440) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522845) (lf 891813890684928012) (lf 3522845) (lf 3522845)))) (node (node (node (lf 188423) (lf 3318163) (lf 7674593214670058078230) (lf 188423)) (node (lf 11879702699) (lf 1117015862219309152) (lf 11879702699) (lf 11879702699)) (node (lf 121510062301325) (lf 8634112148975479734316) (lf 121510062301325) (lf 121510062301325)) (node (lf 109412288167125515646877738) (lf 8855473106447699329120) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1695919) (lf 109960223064075) (lf 114361558630480) (lf 1695919)) (node (lf 11437512784544503578646) (lf 1053944574500093976) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107586579) (lf 9150620988537844842550) (lf 6107586579) (lf 6107586579)) (node (lf 132507192074449) (lf 7305577260705321746440) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 120409073901723) (lf 1080958477629521964) (lf 1044942876830105638) (lf 120409073901723)) (node (lf 12819292335) (lf 981884780365135912) (lf 12819292335) (lf 12819292335)) (node (lf 990912328639266970) (lf 8633977051981774651456) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195139) (lf 1044949471886704648) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120682653817520134) (lf 1116998270033264704) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736542807803314182) (lf 7084369473998944649260) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15772442787) (lf 8634103157169387765832) (lf 15772442787) (lf 15772442787)) (node (lf 3326251) (lf 765699907515662356) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760605869319544422404) (lf 3424615) (lf 87971265282074) (lf 79791760605869319544422404)) (node (lf 26941055115281) (lf 1080992562758418538) (lf 26941055115281) (lf 26941055115281)) (node (lf 6375989323) (lf 9150422830154240180278) (lf 6375989323) (lf 6375989323)) (node (lf 7315742765) (lf 87970058035208) (lf 7315742765) (lf 7315742765))) (node (node (lf 11879587985) (lf 13691314200) (lf 765703198936973348) (lf 11879587985)) (node (lf 12953526455) (lf 1026930672914726936) (lf 12953526455) (lf 12953526455)) (node (lf 12544308438262509764628) (lf 8043681238323460374586) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007735) (lf 7305604282303086018568) (lf 1007735) (lf 1007735))) (node (node (lf 2080595991) (lf 1026920779927552054) (lf 7674737340853250474026) (lf 2080595991)) (node (lf 106115221553312) (lf 1080966172666970152) (lf 106115221553312) (lf 106115221553312)) (node (lf 1826911) (lf 9150539929242110165056) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 1044916486805815308) (lf 3293449) (lf 3293449))) (node (node (lf 58827831877675) (lf 1053952273028038728) (lf 58827831877675) (lf 58827831877675)) (node (lf 1477224663142137864) (lf 8264979109117012951084) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 56631493189671) (lf 1026943874033811552) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506491) (lf 7305658332095684329492) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 7231916391796985692180) (lf 286725)) (node (lf 102816082665643) (lf 1080973871060746312) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107132035271) (lf 9150422824656682041388) (lf 128107132035271) (lf 128107132035271)) (node (lf 13208400242012121219110) (lf 1053967670821339236) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 109960357789828) (lf 3441003) (lf 855771900465889306) (lf 109960357789828)) (node (lf 35737416572945) (lf 1117024658043895920) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027448523) (lf 8265006136212335362102) (lf 14027448523) (lf 14027448523)) (node (lf 15906726117) (lf 765696606900404250) (lf 15906726117) (lf 15906726117))) (node (node (lf 1543675923) (lf 123154631229464) (lf 127554489204772) (lf 1543675923)) (node (lf 1531963) (lf 123158993305624) (lf 1531963) (lf 1531963)) (node (lf 117112149942421) (lf 8855337977568157040698) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007699) (lf 101165808287752) (lf 1007699) (lf 1007699))) (node (node (lf 6375858207) (lf 1080963973643681799) (lf 936849889374634032) (lf 6375858207)) (node (lf 5033746499) (lf 981890277923356712) (lf 5033746499) (lf 5033746499)) (node (lf 1576312102422429726) (lf 8855419045659984740416) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3293453) (lf 6493929530858903093260) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597575) (lf 3260743) (lf 8191246162823429537812) (lf 1597575)) (node (lf 33538124898317) (lf 981901276059746388) (lf 33538124898317) (lf 33538124898317)) (node (lf 12175256455500754599946) (lf 8486403088396713525292) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1071984270166769830) (lf 8855446078252865290324) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 112711552868493) (lf 3391859) (lf 6494019610548032061466) (lf 112711552868493)) (node (lf 8855301943827497320592) (lf 819749693805658136) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62127843385361) (lf 981896881167351862) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503521126143666798638) (lf 101166479269930) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 5704425491) (lf 116557292929064) (lf 127556100014116) (lf 5704425491)) (node (lf 102816283967642) (lf 1117015860944044056) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843413) (lf 9150539925943575281722) (lf 1843413) (lf 1843413)) (node (lf 2039929) (lf 7674593206973476683784) (lf 2039929) (lf 2039929))) (node (node (lf 1008911880453079184) (lf 1026922976333217803) (lf 909835988728627270) (lf 1008911880453079184)) (node (lf 55531042021443) (lf 125358016593960) (lf 55531042021443) (lf 55531042021443)) (node (lf 193520556818512) (lf 954875284611039304) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424537) (lf 936836692819181580) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 891800697216483350) (lf 4630683653)) (node (lf 1433647) (lf 1080983766665396314) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 9150539918246993887276) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117024664621465800) (lf 8634103167064992415834) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1302673) (lf 3416479) (lf 127554490204198) (lf 1302673)) (node (lf 12550824083) (lf 1053942375476805656) (lf 12550824083) (lf 12550824083)) (node (lf 132505178546321) (lf 8855419040162426601526) (lf 132505178546321) (lf 132505178546321)) (node (lf 1974385) (lf 7305541231908302716936) (lf 1974385) (lf 1974385))) (node (node (lf 13745439023113) (lf 900814492802809900) (lf 8781442903887011250214) (lf 13745439023113)) (node (lf 11732412989545260630046) (lf 1008900880973791272) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 104576584825608357357895706) (lf 8855473085556978401338) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020074998952721350716) (lf 7305793433487435923464) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 55528088969221) (lf 1026926274868150283) (lf 1044949475913236548) (lf 55528088969221)) (node (lf 125908377182341) (lf 1035951066443415592) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181492323) (lf 8412697192288196706376) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 7674737324360576057356) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3490145) (lf 7674638250666331865110) (lf 1368199)) (node (lf 12819226795) (lf 1080989264223535204) (lf 12819226795) (lf 12819226795)) (node (lf 8117504253868195217548) (lf 9150666019036560490540) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407411962027) (lf 8855473108646722584676) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5435957261) (lf 94567060045848) (lf 127556100816958) (lf 5435957261)) (node (lf 105015777091751) (lf 981890277923356696) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 918839889582620730) (lf 14295916691) (lf 14295916691)) (node (lf 132507057660081) (lf 8781316786604770230280) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 981886983751221386) (lf 837769595577647158) (lf 1044949473899970598) (lf 981886983751221386)) (node (lf 175926223028284) (lf 1080963973643681832) (lf 175926223028284) (lf 175926223028284)) (node (lf 761947) (lf 1008918479602712640) (lf 761947) (lf 761947)) (node (lf 3326211) (lf 666609713080860684) (lf 3326211) (lf 3326211))) (node (node (lf 1035927981061849222) (lf 954873081225707592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503794375) (lf 8264961094718503436332) (lf 15503794375) (lf 15503794375)) (node (lf 13134604257418382426148) (lf 9150620998433449492552) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3211569) (lf 891800697082265620) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3473729) (lf 882806691967041556) (lf 548875)) (node (lf 129205167038635) (lf 116561923891284) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027399365) (lf 8043645201829859950636) (lf 14027399365) (lf 14027399365)) (node (lf 128108608643271) (lf 1117019165116268646) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 221195) (lf 3162479) (lf 999887088542007322) (lf 221195)) (node (lf 91882494582086001678942224) (lf 102258474024984) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13893198023) (lf 8855301946572114755638) (lf 13893198023) (lf 13893198023)) (node (lf 16175177933) (lf 12349341813) (lf 16175177933) (lf 16175177933))) (node (node (lf 5570224147) (lf 131950455947288) (lf 127554757672996) (lf 5570224147)) (node (lf 94905178124558541550665770) (lf 1008922871206674456) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510330671253) (lf 1008918479200059450) (lf 121510330671253) (lf 121510330671253)) (node (lf 679987) (lf 999887087334047752) (lf 679987) (lf 679987))) (node (node (lf 14966595743) (lf 1116992771199516679) (lf 1044942877501194288) (lf 14966595743)) (node (lf 13356277955) (lf 1080969471201902632) (lf 13356277955) (lf 13356277955)) (node (lf 1843423) (lf 8634085138372831739968) (lf 1843423) (lf 1843423)) (node (lf 3244303) (lf 693631310845132812) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3424585) (lf 8191291198819703324692) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 1035944471588290644) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 113813212455107) (lf 954875282731991084) (lf 113813212455107) (lf 113813212455107)) (node (lf 128108608659657) (lf 8855464092651374805076) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 936849887898239002) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 1008900880973791256) (lf 3959873587) (lf 3959873587)) (node (lf 12396716473473078771728) (lf 1053954475205410870) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194347) (lf 936845487368699952) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295408787) (lf 126452897726504) (lf 127556636950564) (lf 14295408787)) (node (lf 499771) (lf 1117018059967332376) (lf 499771) (lf 499771)) (node (lf 2040033) (lf 8634058113476532584506) (lf 2040033) (lf 2040033)) (node (lf 25233924212) (lf 7305676339897124077576) (lf 25233924212) (lf 25233924212))) (node (node (lf 2617548835) (lf 1053944576715079738) (lf 1071965575314260038) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 981901273039798312) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101321425) (lf 1035940077903855688) (lf 15101321425) (lf 15101321425)) (node (lf 3244315) (lf 828753600296828940) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 3539285) (lf 765694402843934742) (lf 13221568645)) (node (lf 7449485359) (lf 1026943869671735392) (lf 7449485359) (lf 7449485359)) (node (lf 121509793849541) (lf 9150566939844758159404) (lf 121509793849541) (lf 121509793849541)) (node (lf 59930565173323) (lf 8855473103149164445786) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1433739) (lf 3539325) (lf 101166882226224) (lf 1433739)) (node (lf 1458324) (lf 900822184887795736) (lf 1458324) (lf 1458324)) (node (lf 8855378520966094717072) (lf 8855446061760190873654) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1657386792662171728) (lf 720657313366704136) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1269787) (lf 981879286095626284) (lf 909828290939273254) (lf 1269787)) (node (lf 12953575611) (lf 1080958476085461032) (lf 12953575611) (lf 12953575611)) (node (lf 122610379350171) (lf 9150666026733141884986) (lf 122610379350171) (lf 122610379350171)) (node (lf 1949918) (lf 1044942874816839688) (lf 1949918) (lf 1949918))) (node (node (lf 1368103) (lf 1053947873035026443) (lf 8781587036667273412678) (lf 1368103)) (node (lf 8412670170696942895236) (lf 1080989262411497512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772459235) (lf 9150566955237920948296) (lf 15772459235) (lf 15772459235)) (node (lf 3408169) (lf 7305586274501646270484) (lf 3408169) (lf 3408169)))) (node (node (node (lf 40133852209157) (lf 3391845) (lf 127555698081814) (lf 40133852209157)) (node (lf 16040583343) (lf 1053968765970890854) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898083468) (lf 7822257256844736544822) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1071986469458690218) (lf 9150666049822886068324) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 9731940489) (lf 102258473893895) (lf 999906880153960516) (lf 9731940489)) (node (lf 105015642841239) (lf 1053947873035026456) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569923) (lf 8412580091001303466042) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919390896) (lf 7231799291609604079624) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 4093812749) (lf 954863185621057590) (lf 8781442906086034505770) (lf 4093812749)) (node (lf 106115691389105) (lf 112162668757032) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305051) (lf 1117004870659801152) (lf 15101305051) (lf 15101305051)) (node (lf 3514795) (lf 828743704692031500) (lf 3514795) (lf 3514795))) (node (node (lf 22542605918217) (lf 1008916276754251848) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486430125394151096454) (lf 8855256905078282829868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307766132933) (lf 1008922878454530132) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408183) (lf 747678904554389524) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 7305766418486741418004) (lf 77978150488493595035746308)) (node (lf 8633913990596238000266) (lf 125358016880740) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595131529) (lf 8633941012189639344172) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608413863) (lf 8265123246295321624660) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1269899) (lf 3375473) (lf 792718200034066458) (lf 1269899)) (node (lf 132504104607919) (lf 116553870016536) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040714439) (lf 8043681236124437119030) (lf 16040714439) (lf 16040714439)) (node (lf 15906480301) (lf 114359947665488) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 100059182333963) (lf 891809487940616228) (lf 12013707411)) (node (lf 94905178124557991190806554) (lf 1008926169741606936) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1728663) (lf 1080976073238118458) (lf 1728663) (lf 1728663)) (node (lf 1728691) (lf 101164196855816) (lf 1728691) (lf 1728691))) (node (node (lf 12819095703) (lf 900822189384204346) (lf 1044949474571059248) (lf 12819095703)) (node (lf 13624729795) (lf 981894675969933352) (lf 13624729795) (lf 13624729795)) (node (lf 1827035) (lf 8634103152771341254720) (lf 1827035) (lf 1827035)) (node (lf 3195157) (lf 828747003226963980) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3293515) (lf 693636808403271702) (lf 872488965)) (node (lf 130304007577771) (lf 1117009264881107028) (lf 130304007577771) (lf 130304007577771)) (node (lf 129206375243971) (lf 1053954474534322220) (lf 129206375243971) (lf 129206375243971)) (node (lf 136905372803301) (lf 9150621005030519259220) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 253963) (lf 3449251) (lf 12349341732) (lf 253963)) (node (lf 1499315) (lf 1116987273641295896) (lf 1499315) (lf 1499315)) (node (lf 132505178595529) (lf 8265096208204882935862) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194319) (lf 114361558327376) (lf 16175194319) (lf 16175194319))) (node (node (lf 30238247673875) (lf 131950455947304) (lf 130857453862948) (lf 30238247673875)) (node (lf 1564735) (lf 1117024657037197336) (lf 1564735) (lf 1564735)) (node (lf 136354475966664) (lf 8486511182484352008250) (lf 136354475966664) (lf 136354475966664)) (node (lf 1007707) (lf 7674638242969750470664) (lf 1007707) (lf 1007707))) (node (node (lf 11476983971) (lf 1116994971229945914) (lf 1071971072872398928) (lf 11476983971)) (node (lf 125907840311491) (lf 1080980466318344232) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101304993) (lf 8043735289215570313288) (lf 15101304993) (lf 15101304993)) (node (lf 3391773) (lf 828759097855049740) (lf 3391773) (lf 3391773)))) (node (node (node (lf 882786900221427845) (lf 3490139) (lf 936831191234150422) (lf 882786900221427845)) (node (lf 4228243495) (lf 1080987064931844192) (lf 4228243495) (lf 4228243495)) (node (lf 121510062301381) (lf 8634103141776224976940) (lf 121510062301381) (lf 121510062301381)) (node (lf 109412288176133265261609034) (lf 9150666044325327929434) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695879) (lf 100064886702087) (lf 104465953980478) (lf 1695879)) (node (lf 34638307581975) (lf 1008908577555300376) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728595) (lf 8855464076158700388406) (lf 1728595) (lf 1728595)) (node (lf 1657386792527724592) (lf 828743704423596040) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 50031738740763) (lf 1035922479140667403) (lf 1071957877524906022) (lf 50031738740763)) (node (lf 12819325111) (lf 900819985864507432) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253867210) (lf 8265042170506912530496) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 15973728446) (lf 1044943974328483848) (lf 15973728446) (lf 15973728446))) (node (node (lf 56628540203047) (lf 1116998268757737479) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630151028807) (lf 1117021358502264872) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007363) (lf 8855446071655795523656) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 7231817312605183361044) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79790579942186610048679940) (lf 3539301) (lf 7674737329858134196246) (lf 79790579942186610048679940)) (node (lf 35737416622121) (lf 1117019160485757030) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376005711) (lf 8486340043499488362550) (lf 6376005711) (lf 6376005711)) (node (lf 1941613) (lf 9150666053121420951658) (lf 1941613) (lf 1941613))) (node (node (lf 10805715081) (lf 105562176487448) (lf 127556906123338) (lf 10805715081)) (node (lf 828762948696850582) (lf 954873077803057176) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12544308438262509879364) (lf 9150449853951027707962) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 958563) (lf 720660611901636616) (lf 958563) (lf 958563))) (node (node (lf 10478164998019837231116) (lf 1008906381149601846) (lf 127555698245674) (lf 10478164998019837231116)) (node (lf 106115624272048) (lf 1026922976333217832) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101305037) (lf 8486457142587358347328) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 7453151215494289850380) (lf 3211529) (lf 3211529))) (node (node (lf 1333088032240467976) (lf 1026930672914726923) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 44535120453641) (lf 918836590108164140) (lf 44535120453641) (lf 44535120453641)) (node (lf 129757741859012) (lf 1026940575498928218) (lf 129757741859012) (lf 129757741859012)) (node (lf 3391803) (lf 936830091722522644) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1044942875622146068) (lf 1335429)) (node (lf 33538393350187) (lf 131955086647408) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560226109437932765320) (lf 7822320301741961707564) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407143297191) (lf 9150566961834990714964) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3020038157) (lf 3482023) (lf 6272640667264605274138) (lf 3020038157)) (node (lf 132504104607889) (lf 126450682626072) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750412361) (lf 8633977046484216512566) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856929839) (lf 792724801734443046) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013756563) (lf 109960223064104) (lf 108863999754276) (lf 12013756563)) (node (lf 102816351084699) (lf 1117012562409111576) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967005383) (lf 8412670162993851039802) (lf 14967005383) (lf 14967005383)) (node (lf 958549) (lf 6272640657369000624136) (lf 958549) (lf 958549))) (node (node (lf 123708011454609) (lf 981886982677020730) (lf 127556101013566) (lf 123708011454609)) (node (lf 15235375299) (lf 1080973869248479272) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 9150620994035402981440) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 765699906978791436) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 792721505414152214) (lf 1409392645)) (node (lf 129754184655018) (lf 1026940571136852058) (lf 129754184655018) (lf 129754184655018)) (node (lf 8634004080183119200394) (lf 8265096202707324796972) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063176) (lf 8412724223781565628506) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 647199) (lf 3187075) (lf 792724804620124198) (lf 647199)) (node (lf 12550856883) (lf 112162400288792) (lf 12550856883) (lf 12550856883)) (node (lf 114912724066449) (lf 8855392018564662329398) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040943791) (lf 630578717038575624) (lf 16040943791) (lf 16040943791))) (node (node (lf 10256632915856606773254) (lf 819749699509993516) (lf 7305703377987562766374) (lf 10256632915856606773254)) (node (lf 35738356211743) (lf 900814488306286632) (lf 35738356211743) (lf 35738356211743)) (node (lf 52232909840411) (lf 8634103149472806371386) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007677) (lf 936849886690279432) (lf 1007677) (lf 1007677))) (node (node (lf 15235113123) (lf 954868683179196480) (lf 7674737355146901635140) (lf 15235113123)) (node (lf 125907571875973) (lf 1053962166686400552) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859683) (lf 8634031099575349706824) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 127555697999884) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3342687) (lf 1044926383081701398) (lf 319495)) (node (lf 11879702695) (lf 1035953265466703883) (lf 11879702695) (lf 11879702695)) (node (lf 130306155323533) (lf 8855473077860397006892) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288176132714901618730) (lf 9150621011627589025888) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 7600842271574581133446) (lf 116557292929035) (lf 122058140024926) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 1080966172666970136) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12470404363979179180050) (lf 8855491097756464660534) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 132507192074417) (lf 7453151213295266594824) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120409073868947) (lf 1080958477897957420) (lf 7453376409769309945894) (lf 120409073868947)) (node (lf 12819292319) (lf 1008906378532012072) (lf 12819292319) (lf 12819292319)) (node (lf 999919527894007962) (lf 8855337980866691924032) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227907) (lf 1071984263790706696) (lf 3227907) (lf 3227907))) (node (node (lf 88859811120685952419553286) (lf 112163608395783) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12027736546106405347334) (lf 7379517379178834346028) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8634112179769926238370) (lf 8855464086054305038408) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391789) (lf 792721505279934484) (lf 3391789) (lf 3391789)))) (node (node (node (lf 79791760605869320014209030) (lf 3457383) (lf 747685509408800794) (lf 79791760605869320014209030)) (node (lf 62125695672361) (lf 1117021358502264839) (lf 62125695672361) (lf 62125695672361)) (node (lf 7449731147) (lf 7379562420672666271798) (lf 7449731147) (lf 7449731147)) (node (lf 7584194661) (lf 936830094205911060) (lf 7584194661) (lf 7584194661))) (node (node (lf 14027071633) (lf 116557292929048) (lf 792724797103849508) (lf 14027071633)) (node (lf 16711622839) (lf 1035937872303685656) (lf 16711622839) (lf 16711622839)) (node (lf 14832804051) (lf 8265042167208377647162) (lf 14832804051) (lf 14832804051)) (node (lf 974947) (lf 87970057322504) (lf 974947) (lf 974947))) (node (node (lf 4228112411) (lf 1053942375476805639) (lf 1044949474168406058) (lf 4228112411)) (node (lf 1597507) (lf 1116994970222805032) (lf 1597507) (lf 1597507)) (node (lf 53332690034767) (lf 8265123235300205346880) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326217) (lf 8781316788803793485836) (lf 3326217) (lf 3326217))) (node (node (lf 58827831861283) (lf 1053952273296474184) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912455614661) (lf 8412553061706957799468) (lf 114912455614661) (lf 114912455614661)) (node (lf 65428391780423) (lf 1035951073288568928) (lf 65428391780423) (lf 65428391780423)) (node (lf 3522875) (lf 7674593213570546450452) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 7305703368091958116372) (lf 548869)) (node (lf 129204361732267) (lf 1117002667811340360) (lf 129204361732267) (lf 129204361732267)) (node (lf 15638012103) (lf 7379562415175108132908) (lf 15638012103) (lf 15638012103)) (node (lf 13208400238163494748198) (lf 1080989268585611364) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 109960827576454) (lf 3457387) (lf 882793498230161434) (lf 109960827576454)) (node (lf 62126769446953) (lf 1117024658312331376) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027448519) (lf 8412580088802280210486) (lf 14027448519) (lf 14027448519)) (node (lf 15906726093) (lf 101165405528090) (lf 15906726093) (lf 15906726093))) (node (node (lf 1812111379) (lf 125353386082328) (lf 792726996127137828) (lf 1812111379)) (node (lf 34638710399003) (lf 125358016593944) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832804037) (lf 9150485882748046737466) (lf 14832804037) (lf 14832804037)) (node (lf 1007667) (lf 882793497022201864) (lf 1007667) (lf 1007667))) (node (node (lf 10805829787) (lf 1080963975187660854) (lf 127555698294832) (lf 10805829787)) (node (lf 5570617411) (lf 1008911876090232872) (lf 5570617411) (lf 5570617411)) (node (lf 15101321435) (lf 9150566950839874437184) (lf 15101321435) (lf 15101321435)) (node (lf 3326221) (lf 7305586270103599759372) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3293511) (lf 1044943975133790228) (lf 1204363)) (node (lf 59926403964941) (lf 981901276328181844) (lf 59926403964941) (lf 59926403964941)) (node (lf 12175328513094792527882) (lf 8633977040986658373676) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1071983720075411622) (lf 9150593983432754987092) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112711552835717) (lf 3424627) (lf 828755800259641370) (lf 112711552835717)) (node (lf 1080969475564880016) (lf 837764092583575576) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 62128917192721) (lf 1008918478931623990) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503521126143398363182) (lf 101166881873968) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5704458261) (lf 119855827861544) (lf 891820483057057828) (lf 5704458261)) (node (lf 855786745484361882) (lf 1035953265466703896) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1745097) (lf 8265123232001670463546) (lf 1745097) (lf 1745097)) (node (lf 206716307161204) (lf 1044926382142177288) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1008911880453079184) (lf 1026922978950807610) (lf 936857586492899398) (lf 1008911880453079184)) (node (lf 55531042054213) (lf 128656551526440) (lf 55531042054213) (lf 55531042054213)) (node (lf 193520556802128) (lf 981896882375311432) (lf 193520556802128) (lf 193520556802128)) (node (lf 3490073) (lf 101164465291276) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 936836693490270230) (lf 4630814725)) (node (lf 3288719403) (lf 1117012563415990362) (lf 3288719403) (lf 3288719403)) (node (lf 121510062301387) (lf 8412697176895033917484) (lf 121510062301387) (lf 121510062301387)) (node (lf 1117024664621449416) (lf 8855464095949909688410) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1433745) (lf 3441021) (lf 101166479573034) (lf 1433745)) (node (lf 12416606357) (lf 1080963973643681816) (lf 12416606357) (lf 12416606357)) (node (lf 132506252353681) (lf 9150566945342316298294) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856946257) (lf 7674476113383164837896) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 153933305790484) (lf 112161729863724) (lf 855785095410728998) (lf 153933305790484)) (node (lf 106115691405495) (lf 1026915279751708712) (lf 106115691405495) (lf 106115691405495)) (node (lf 104576584816600607743361050) (lf 9150620990736868098106) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1941725) (lf 7453367386077380771848) (lf 1941725) (lf 1941725))) (node (node (lf 10773096719422698307588) (lf 1026926277485690944) (lf 7674755370644922777670) (lf 10773096719422698307588)) (node (lf 8412670172896167502018) (lf 1053965465221333032) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913024067) (lf 8486484168583169130568) (lf 6913024067) (lf 6913024067)) (node (lf 3260711) (lf 1044949472155140108) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3514795) (lf 1044931880639922198) (lf 1630343)) (node (lf 16040452267) (lf 1117018060974129252) (lf 16040452267) (lf 16040452267)) (node (lf 8707800064226900869260) (lf 7084387493895012302902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407411765419) (lf 9150621013826612281444) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473609) (lf 94567328481304) (lf 891820489096872004) (lf 3288473609)) (node (lf 105015777091735) (lf 1008911876090232856) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794259) (lf 7822284280641524072506) (lf 1794259) (lf 1794259)) (node (lf 132506789224625) (lf 5682272789415183171592) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 8043618172539877081226) (lf 864791193341919286) (lf 1071984265803972646) (lf 8043618172539877081226)) (node (lf 1441187619047702576) (lf 1116992771199516712) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321749) (lf 1026932878112227392) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 6124985642184786214924) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981531652230) (lf 954873081494143048) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893165251) (lf 8412535047308448284716) (lf 13893165251) (lf 13893165251)) (node (lf 13134604253569890156580) (lf 8855491107652069310536) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244337) (lf 936836693356052500) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 891813891221798932) (lf 286739)) (node (lf 6862972516324592599178) (lf 119860458774618) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128107132035269) (lf 8265006130714777223212) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608643239) (lf 1080992567120494698) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 352267) (lf 3285391) (lf 127554087501850) (lf 352267)) (node (lf 91882494649641645491159056) (lf 105557411561496) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14966972619) (lf 9150449851752004452406) (lf 14966972619) (lf 14966972619)) (node (lf 16175177901) (lf 107762877947972) (lf 16175177901) (lf 16175177901))) (node (node (lf 5570256915) (lf 136348502523928) (lf 101166881308708) (lf 5570256915)) (node (lf 94905178124558541550665754) (lf 1026937269984591896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 990909030104334484) (lf 1026932877709574202) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 111830139851395718072385586) (lf 127554087354376) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671579287) (lf 1116992772206690358) (lf 7674737344151785357360) (lf 10671579287)) (node (lf 13624713411) (lf 1116998268757737512) (lf 13624713411) (lf 13624713411)) (node (lf 15101321423) (lf 8855446067257749012544) (lf 15101321423) (lf 15101321423)) (node (lf 3260687) (lf 6125012663782550487052) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 3457353) (lf 1044949472692011028) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 1035944469373550603) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 120410416455883) (lf 981896880496263212) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803303) (lf 9150611997831264501844) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918828891648401546) (lf 3375481) (lf 91270202834980) (lf 918828891648401546)) (node (lf 3691405331) (lf 1026915279751708696) (lf 3691405331) (lf 3691405331)) (node (lf 114912858317001) (lf 1080976072969682998) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194343) (lf 127555160940592) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295408773) (lf 126450682626059) (lf 127556905418788) (lf 14295408773)) (node (lf 4362575917) (lf 1117019159478976536) (lf 4362575917) (lf 4362575917)) (node (lf 2040009) (lf 8855419042361449857082) (lf 2040009) (lf 2040009)) (node (lf 16712016057) (lf 828759097586614280) (lf 16712016057) (lf 16712016057))) (node (node (lf 2885984291) (lf 1080966172666970119) (lf 127556906319946) (lf 2885984291)) (node (lf 11953940565910847266820) (lf 1008922871206674472) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15101321377) (lf 1053954476413370440) (lf 15101321377) (lf 15101321377)) (node (lf 3277083) (lf 7305658327697637818380) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 792716001010810902) (lf 10000375941)) (node (lf 3154468903) (lf 1035951068658057312) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871749) (lf 8634085127377715462188) (lf 130305886871749) (lf 130305886871749)) (node (lf 59930565173291) (lf 9150621008329054142554) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1695883) (lf 3383707) (lf 882802294725836848) (lf 1695883)) (node (lf 1507476) (lf 112162668757016) (lf 1507476) (lf 1507476)) (node (lf 8855446076609906966672) (lf 9150593966940080570422) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1657386792662171696) (lf 666607514057605128) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3959676955) (lf 1008900883591462956) (lf 936849888703545382) (lf 3959676955)) (node (lf 12953575607) (lf 1116987273641295912) (lf 12953575607) (lf 12953575607)) (node (lf 122610245066955) (lf 918844288031850560) (lf 122610245066955) (lf 122610245066955)) (node (lf 1949886) (lf 8781532959386884407304) (lf 1949886) (lf 1949886))) (node (node (lf 30239724216359) (lf 1053947875249963072) (lf 8191291228506517274698) (lf 30239724216359)) (node (lf 8412670172895966150788) (lf 1117018059967332392) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789635) (lf 8412724213885960978504) (lf 15369789635) (lf 15369789635)) (node (lf 3457321) (lf 7674521155976508391444) (lf 3457321) (lf 3457321)))) (node (node (node (lf 22541666230281) (lf 3424613) (lf 7305766419586253045782) (lf 22541666230281)) (node (lf 8781505959783715651750) (lf 1080990363466727526) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 8043618185729653817398) (lf 1695823) (lf 1695823)) (node (lf 1071986469458493610) (lf 8855491124144743727206) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10805715085) (lf 102263641554968) (lf 127556503470148) (lf 10805715085)) (node (lf 105015642742935) (lf 1080969471201902616) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569875) (lf 8486367067296275890234) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367650955440) (lf 7305586267904576503816) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1279055281267048460) (lf 954863185889493046) (lf 909828291207708714) (lf 1279055281267048460)) (node (lf 106115691389089) (lf 954865381221548072) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832853205) (lf 8043735284817523802176) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 7010429357724455305228) (lf 3547567) (lf 3547567))) (node (node (lf 26940786663433) (lf 1008916277022687304) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 9150404810258172526636) (lf 1646665) (lf 1646665)) (node (lf 1062977070778040516) (lf 1026937276964044884) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3424567) (lf 765693303332306964) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 7305793440084505690132) (lf 1106053)) (node (lf 8633913991695749628042) (lf 125358016913508) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15638077641) (lf 8855301941074556616748) (lf 15638077641) (lf 15638077641)) (node (lf 131407143526599) (lf 8412697198885266473044) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1400971) (lf 3408241) (lf 101165404815386) (lf 1400971)) (node (lf 106114751766673) (lf 119852807553048) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040845519) (lf 8265042165009354391606) (lf 16040845519) (lf 16040845519)) (node (lf 8855504637150434525356) (lf 15570567285) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161191059) (lf 100064886702120) (lf 936845484885409828) (lf 14161191059)) (node (lf 105015911276715) (lf 1026940568519524376) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827015) (lf 1117004870257147962) (lf 1827015) (lf 1827015)) (node (lf 15168323762) (lf 882780298319003656) (lf 15168323762) (lf 15168323762))) (node (node (lf 14966841503) (lf 112162669420602) (lf 1071984266475061296) (lf 14966841503)) (node (lf 14161600707) (lf 1008916274136809512) (lf 14161600707) (lf 14161600707)) (node (lf 14967070927) (lf 8855464081656258527296) (lf 14967070927) (lf 14967070927)) (node (lf 3162391) (lf 7010456379322219577356) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 6272586621870053474326) (lf 1409359877)) (node (lf 130303739125901) (lf 1117009265149542484) (lf 130303739125901) (lf 130303739125901)) (node (lf 129207314784459) (lf 1080976072298594348) (lf 129207314784459) (lf 129207314784459)) (node (lf 132506789388489) (lf 8855491114249139077204) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 385035) (lf 3473785) (lf 108862389141540) (lf 385035)) (node (lf 1532083) (lf 837769590141796376) (lf 1532083) (lf 1532083)) (node (lf 132506252353743) (lf 8412670160794827784246) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194287) (lf 15570763899) (lf 16175194287) (lf 16175194287))) (node (node (lf 30238650343447) (lf 131950724382760) (lf 6494019617145101828134) (lf 30238650343447)) (node (lf 35738356244535) (lf 819749693805658152) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794139) (lf 8634085135074296856634) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 1044931879700398088) (lf 1007675) (lf 1007675))) (node (node (lf 12013854883) (lf 1116994971498381370) (lf 130857454469230) (lf 12013854883)) (node (lf 125908377182403) (lf 1117009263874179112) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709890896033) (lf 8265096218100487585864) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440925) (lf 7010555458514021908492) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3539291) (lf 828753600967917590) (lf 1105927)) (node (lf 7449468967) (lf 1080987063388209163) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323589) (lf 8855464070661142249516) (lf 130306155323589) (lf 130306155323589)) (node (lf 109412288176133265261609002) (lf 8634103170363527299168) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1433759) (lf 100064618266635) (lf 107764488863812) (lf 1433759)) (node (lf 65424633159703) (lf 1026922976333217816) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107603027) (lf 9150611981338590085174) (lf 6107603027) (lf 6107603027)) (node (lf 132507192107241) (lf 7010429355525432049672) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 50031738707987) (lf 1053936879865249836) (lf 7305766428382346068006) (lf 50031738707987)) (node (lf 12819325103) (lf 112162400288808) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253867162) (lf 8412616123096857378880) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162371) (lf 8781541966586139164680) (lf 3162371) (lf 3162371))) (node (node (lf 88858040197222780681601030) (lf 1116998269764829248) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027628456416746422278) (lf 1117024657037197352) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15504007331) (lf 9150593976835685220424) (lf 15504007331) (lf 15504007331)) (node (lf 3260715) (lf 87970862628884) (lf 3260715) (lf 3260715)))) (node (node (node (lf 79791760533807327459983364) (lf 3359079) (lf 8191246163922941165590) (lf 79791760533807327459983364)) (node (lf 62125695688745) (lf 1117019160754192486) (lf 62125695688745) (lf 62125695688745)) (node (lf 7449747535) (lf 8633913996089433210934) (lf 7449747535) (lf 7449747535)) (node (lf 7584194667) (lf 666607519493423112) (lf 7584194667) (lf 7584194667))) (node (node (lf 11879456905) (lf 109960223064088) (lf 127557308776528) (lf 11879456905)) (node (lf 855785096552431766) (lf 981894675969933336) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12544308438262509879316) (lf 918844287629197370) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958547) (lf 6272586614173472079880) (lf 958547) (lf 958547))) (node (node (lf 1279072875734794252) (lf 1008906381418037302) (lf 7305793452179133595690) (lf 1279072875734794252)) (node (lf 106115624272032) (lf 1035930175722176552) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832804045) (lf 8634031095177303195712) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 7674512144379207122956) (lf 3227913) (lf 3227913))) (node (node (lf 1333091880732491784) (lf 1026930675532202056) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 44535120437257) (lf 7822257251347178405932) (lf 44535120437257) (lf 44535120437257)) (node (lf 129757943210180) (lf 1035947774753685594) (lf 129757943210180) (lf 129757943210180)) (node (lf 3440955) (lf 828753600833699860) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 8781532965983954173972) (lf 1597573)) (node (lf 26941055131661) (lf 131955086680176) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 8043681230626878980140) (lf 1663051) (lf 1663051)) (node (lf 1071984270166999238) (lf 8412724220483030745172) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 3020005381) (lf 3506545) (lf 6494001596149522546714) (lf 3020005381)) (node (lf 864788446912544912) (lf 128649974317080) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 62128917192783) (lf 8855337975369133785142) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856897103) (lf 101166210785318) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14161240211) (lf 109960491499560) (lf 111063023042596) (lf 14161240211)) (node (lf 104466155454634) (lf 1026943867054456856) (lf 104466155454634) (lf 104466155454634)) (node (lf 14967005335) (lf 8486457139288823463994) (lf 14967005335) (lf 14967005335)) (node (lf 8121147495) (lf 828753600028393480) (lf 8121147495) (lf 8121147495))) (node (node (lf 105563922088080) (lf 1008908580172857402) (lf 891820490707484740) (lf 105563922088080)) (node (lf 8338874188302428700867) (lf 1117002666804314152) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457348688) (lf 8855491103254022799424) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293463) (lf 855771899526365196) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 101165808402454) (lf 2483134469)) (node (lf 1062946280693907596) (lf 1035947767908483083) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8634058124478226456714) (lf 8412670155297269645356) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1117024664621465828) (lf 8855446081551400173658) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 81605370723245044590002182) (lf 3219847) (lf 101166211137574) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 954863182198259736) (lf 12282388643) (lf 12282388643)) (node (lf 132506252353741) (lf 9150539923744552026166) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040911055) (lf 6272523563778688778248) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159251) (lf 837764098019508268) (lf 7453277330577507614758) (lf 12282159251)) (node (lf 34638576148527) (lf 112161729118248) (lf 34638576148527) (lf 34638576148527)) (node (lf 50033349713947) (lf 8855464078357723643962) (lf 50033349713947) (lf 50033349713947)) (node (lf 893021) (lf 127555697967112) (lf 893021) (lf 893021))) (node (node (lf 1017911383730471075) (lf 981890280943468608) (lf 1044943978355015748) (lf 1017911383730471075)) (node (lf 125908377247941) (lf 1080983764853276712) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 8855392028460266979400) (lf 6913040483) (lf 6913040483)) (node (lf 3227941) (lf 1044939576550342668) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3375457) (lf 6494019608349008805910) (lf 581639)) (node (lf 12819243183) (lf 1053967666190827620) (lf 12819243183) (lf 12819243183)) (node (lf 121509793800333) (lf 9150620983040286703660) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407546245323) (lf 8855491120846208843872) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187857) (lf 123154362793995) (lf 15570763936) (lf 1187857)) (node (lf 105015777091763) (lf 1116994970222805016) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745107) (lf 9150639002936354357302) (lf 1745107) (lf 1745107)) (node (lf 132507191877809) (lf 7674512142180183867400) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 837756402512576650) (lf 1116987274648551468) (lf 7674737338654227218470) (lf 837756402512576650)) (node (lf 7084410014100092207262) (lf 1026920777309929512) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1810525) (lf 9150485886046581620800) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 5534689831825006821388) (lf 3252619) (lf 3252619))) (node (node (lf 88859811120685952352403462) (lf 112163608911944) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736546106338197510) (lf 918834391084875820) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876069) (lf 9150611991234194735176) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 101165808386068) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79174032212100) (lf 3539303) (lf 765699907918315546) (lf 79174032212100)) (node (lf 35737416605713) (lf 1117021359509012586) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989319) (lf 918839889314185270) (lf 6375989319) (lf 6375989319)) (node (lf 7584194605) (lf 936830094608564244) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027202705) (lf 119855827861528) (lf 101166210138148) (lf 14027202705)) (node (lf 136902151184567) (lf 1053952271081603096) (lf 136902151184567) (lf 136902151184567)) (node (lf 14295916741) (lf 8412616119798322495546) (lf 14295916741) (lf 14295916741)) (node (lf 974931) (lf 747685508200841224) (lf 974931) (lf 974931))) (node (node (lf 6375596059) (lf 1053942377423388726) (lf 855785096081817648) (lf 6375596059)) (node (lf 4765294659) (lf 900825483422728232) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034719) (lf 8412697187890150195264) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178765) (lf 5682272791614206427148) (lf 3178765) (lf 3178765))) (node (node (lf 90067113590792198824411146) (lf 1080973869248479239) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512069) (lf 8486340038001930223660) (lf 13490512069) (lf 13490512069)) (node (lf 61029808136231) (lf 1080987069562355808) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244351) (lf 1044926382947483668) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 155659) (lf 3408193) (lf 7674638249566820237332) (lf 155659)) (node (lf 102815948431523) (lf 1117002668079775816) (lf 102815948431523) (lf 102815948431523)) (node (lf 13490512009) (lf 918839888643096620) (lf 13490512009) (lf 13490512009)) (node (lf 13208400242012120989734) (lf 1117018065604640868) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1138699) (lf 3506539) (lf 891800697484918810) (lf 1138699)) (node (lf 62125695639569) (lf 94560953106456) (lf 62125695639569) (lf 62125695639569)) (node (lf 14966989007) (lf 8486367065097252634678) (lf 14966989007) (lf 14966989007)) (node (lf 15906726061) (lf 96767761621040) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812127763) (lf 126452897726488) (lf 855777391849848868) (lf 1812127763)) (node (lf 34638576050203) (lf 131955086458904) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803989) (lf 954875283671515194) (lf 14832803989) (lf 14832803989)) (node (lf 811091) (lf 891800696276959240) (lf 811091) (lf 811091))) (node (node (lf 10805829783) (lf 1080963973643681803) (lf 7305766433879904206896) (lf 10805829783)) (node (lf 6644359235) (lf 1026926274868150312) (lf 6644359235) (lf 6644359235)) (node (lf 123710025195727) (lf 8412724209487914467392) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162383) (lf 7674521151578461880332) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3342663) (lf 8781541973183208931348) (lf 1335435)) (node (lf 33538393350181) (lf 1008922874092453972) (lf 33538393350181) (lf 33538393350181)) (node (lf 12175328519692063694858) (lf 8855337969871575646252) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 132506789404901) (lf 8486529211176512684116) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 774698310208405636) (lf 3473779) (lf 7010528444612839030810) (lf 774698310208405636)) (node (lf 1080969475564863632) (lf 864785690750451736) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12396644407632502259728) (lf 1026932877441138742) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13503516619794991923246) (lf 101166881923120) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5704425477) (lf 119856096297000) (lf 127556502716452) (lf 5704425477)) (node (lf 4362575931) (lf 1053967664244621336) (lf 4362575931) (lf 4362575931)) (node (lf 2040021) (lf 8412697184591615311930) (lf 2040021) (lf 2040021)) (node (lf 206716307161204) (lf 6494019600652427411464) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 123158188531856) (lf 1035930175722176523) (lf 999907981276201030) (lf 123158188531856)) (node (lf 55531042021381) (lf 131955086458920) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101321437) (lf 1008918480139583560) (lf 15101321437) (lf 15101321437)) (node (lf 3522841) (lf 855760899175383052) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9463472261) (lf 3473749) (lf 999887088273571862) (lf 9463472261)) (node (lf 3288719399) (lf 1117012563684425818) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323595) (lf 8634058105779951190060) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 9150612001129799385178) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 3473789) (lf 891806195445710890) (lf 1695889)) (node (lf 1507506) (lf 1116992771199516696) (lf 1507506) (lf 1507506)) (node (lf 8855446076609906966728) (lf 8412724203990356328502) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856716849) (lf 1044912088490803208) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1261021641035644936) (lf 112161729896492) (lf 882806693175001126) (lf 1261021641035644936)) (node (lf 106115691405487) (lf 1035922479140667432) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610379350227) (lf 8855491099955487916090) (lf 122610379350227) (lf 122610379350227)) (node (lf 1933532) (lf 7674728314962298044424) (lf 1933532) (lf 1933532))) (node (node (lf 88255274378863047984037892) (lf 1035933474257109003) (lf 8191264204709729747014) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 1080987063388209192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913024035) (lf 8634058121173113978952) (lf 6913024035) (lf 6913024035)) (node (lf 3309863) (lf 720658413683654676) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3539297) (lf 891813891356016662) (lf 1122313)) (node (lf 12819226791) (lf 1117018061242564708) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898132620) (lf 7379535399074901999670) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 129207851638955) (lf 8855491123045232099428) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957257) (lf 100064618266648) (lf 909834887606386756) (lf 5435957257)) (node (lf 101717107859607) (lf 1026926274868150296) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728707) (lf 8043645209526441345082) (lf 1728707) (lf 1728707)) (node (lf 1085498367919587536) (lf 720658412878348296) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1812111373) (lf 900819990092513334) (lf 828759099868315690) (lf 1812111373)) (node (lf 175926223028272) (lf 864793387331960872) (lf 175926223028272) (lf 175926223028272)) (node (lf 794717) (lf 1053954475876499520) (lf 794717) (lf 794717)) (node (lf 3449251) (lf 6272559594774731063308) (lf 3449251) (lf 3449251))) (node (node (lf 8486322024707295297670) (lf 981894678989979720) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503777987) (lf 8486322023603420708908) (lf 15503777987) (lf 15503777987)) (node (lf 13134604257418382180388) (lf 9150639012831959007304) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3309873) (lf 999887088139354132) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 936849887495585812) (lf 548883)) (node (lf 8633859947400709554314) (lf 123158993625184) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638012101) (lf 8412580083304722071596) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777095) (lf 1117021364139524202) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 614411) (lf 3309935) (lf 747682203089272858) (lf 614411)) (node (lf 106114751783085) (lf 109955994943512) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714443) (lf 918844287360761910) (lf 16040714443) (lf 16040714443)) (node (lf 15906676941) (lf 108862389526598) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 94567328481320) (lf 855780690384781348) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 1035944469373550616) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827027) (lf 1035940076964331578) (lf 1827027) (lf 1827027)) (node (lf 1859795) (lf 765686706262540296) (lf 1859795) (lf 1859795))) (node (node (lf 12819095707) (lf 1116992772475125814) (lf 8191246178216592326704) (lf 12819095707)) (node (lf 14161584323) (lf 112163608395816) (lf 14161584323) (lf 14161584323)) (node (lf 15101321375) (lf 9150593972437638709312) (lf 15101321375) (lf 15101321375)) (node (lf 3293455) (lf 6272586616372495335436) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597603) (lf 3195211) (lf 1044957169273520148) (lf 1597603)) (node (lf 90673421238057828838834188) (lf 1053958870366240852) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 129206509478091) (lf 1026932876770050092) (lf 129206509478091) (lf 129206509478091)) (node (lf 132506789404873) (lf 8634112170965712289876) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828891447050372) (lf 3408249) (lf 93469226123300) (lf 918828891447050372)) (node (lf 3959840803) (lf 1053936877918584856) (lf 3959840803) (lf 3959840803)) (node (lf 123709085573325) (lf 1117004869988712502) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058063) (lf 127555160989744) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 116558232961156) (lf 126453166161960) (lf 127557308121124) (lf 116558232961156)) (node (lf 532541) (lf 1080992560946429976) (lf 532541) (lf 532541)) (node (lf 16711950549) (lf 9150566947541339553850) (lf 16711950549) (lf 16711950549)) (node (lf 16712007864) (lf 7231916385199915925512) (lf 16712007864) (lf 16712007864))) (node (node (lf 3422855203) (lf 1080966174210916410) (lf 999913478834339920) (lf 3422855203)) (node (lf 125907571876035) (lf 1026937269984591912) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025113761) (lf 1080976074177642568) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293467) (lf 1044926382410612748) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 101165136379926) (lf 13221601413)) (node (lf 4228243499) (lf 1053965467167572064) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 8855446056262632734764) (lf 112713566560397) (lf 112713566560397)) (node (lf 59930564976683) (lf 8855491117547673960538) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1302663) (lf 9059893259) (lf 891809493980594224) (lf 1302663)) (node (lf 1499191) (lf 954865381221548056) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906933904) (lf 8486529194683838267446) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510795824) (lf 6124985639985762959368) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3959644179) (lf 1008900883859898412) (lf 999900283486847014) (lf 3959644179)) (node (lf 12953575599) (lf 837769590141796392) (lf 12953575599) (lf 12953575599)) (node (lf 122610245066907) (lf 7822320312737077985344) (lf 122610245066907) (lf 122610245066907)) (node (lf 1818814) (lf 7674737322161552801800) (lf 1818814) (lf 1818814))) (node (node (lf 56628540153895) (lf 1080969472745799744) (lf 1044949476315889738) (lf 56628540153895)) (node (lf 8412670172896167501956) (lf 1117019159478976552) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789603) (lf 8486511190180933402696) (lf 15369789603) (lf 15369789603)) (node (lf 3522857) (lf 1044917586854330388) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40133852274697) (lf 3457381) (lf 7305793441184017317910) (lf 40133852274697)) (node (lf 1450033) (lf 1080990361923141643) (lf 1450033) (lf 1450033)) (node (lf 5436465227) (lf 8264979114614571089974) (lf 5436465227) (lf 5436465227)) (node (lf 1062978719843958954) (lf 9150639029324633423974) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11879456909) (lf 102258473893899) (lf 936857584882286662) (lf 11879456909)) (node (lf 855785096552530086) (lf 1116998268757737496) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1744981) (lf 8633941019886220738618) (lf 1744981) (lf 1744981)) (node (lf 1085497268139327664) (lf 7674521149379438624776) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1279072875734843412) (lf 981884783385329718) (lf 936849888971980842) (lf 1279072875734843412)) (node (lf 106115691323553) (lf 981886979388424232) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832853197) (lf 8265096213702441074752) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 7231790286609372577804) (lf 3383707) (lf 3383707))) (node (node (lf 26940786647049) (lf 1026930672914726919) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453701) (lf 7084387488397454164012) (lf 44535120453701) (lf 44535120453701)) (node (lf 129757943210210) (lf 1080980472492589140) (lf 129757943210210) (lf 129757943210210)) (node (lf 3522871) (lf 792714901499183124) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 7453367392674450538516) (lf 1138821)) (node (lf 1417261) (lf 126457528238091) (lf 1417261) (lf 1417261)) (node (lf 14027399305) (lf 9150449846254446313516) (lf 14027399305) (lf 14027399305)) (node (lf 131407143526567) (lf 8634058127770183745620) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 3441009) (lf 855768595756777498) (lf 1663115)) (node (lf 132504104607917) (lf 123151745089560) (lf 132504104607917) (lf 132504104607917)) (node (lf 8781650092566125297862) (lf 8412616117599299239990) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 15570567291) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 102263909990440) (lf 127555160375332) (lf 10403111059)) (node (lf 105015911276699) (lf 1053962166686400536) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826967) (lf 8043735281518988918842) (lf 1826967) (lf 1826967)) (node (lf 991349) (lf 936823494652755976) (lf 991349) (lf 991349))) (node (node (lf 8191210140627843104918) (lf 954865384644313146) (lf 891817192172601406) (lf 8191210140627843104918)) (node (lf 15235342531) (lf 1026930672914726952) (lf 15235342531) (lf 15235342531)) (node (lf 1827023) (lf 9150611986836148224064) (lf 1827023) (lf 1827023)) (node (lf 3211543) (lf 87970325757964) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 828747003898052630) (lf 2483101701)) (node (lf 130304007577741) (lf 1008926172358901850) (lf 130304007577741) (lf 130304007577741)) (node (lf 129207314768067) (lf 1117004869317623852) (lf 129207314768067) (lf 129207314768067)) (node (lf 136904835899593) (lf 9150639019429028773972) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 385031) (lf 3506553) (lf 15570567204) (lf 385031)) (node (lf 1466531) (lf 864791188308672536) (lf 1466531) (lf 1466531)) (node (lf 123709085556937) (lf 8486457137089800208438) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040943847) (lf 5460866824533992112136) (lf 16040943847) (lf 16040943847))) (node (node (lf 84022336846697872777953286) (lf 136348502523944) (lf 828755801064947750) (lf 84022336846697872777953286)) (node (lf 35738356244527) (lf 837764092583575592) (lf 35738356244527) (lf 35738356244527)) (node (lf 51133398278171) (lf 8855446063959214129210) (lf 51133398278171) (lf 51133398278171)) (node (lf 1007725) (lf 882806691161735176) (lf 1007725) (lf 1007725))) (node (node (lf 15235080355) (lf 900825487650652224) (lf 1044949475510583358) (lf 15235080355)) (node (lf 125907840344261) (lf 1008926169741606952) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101206689) (lf 8412670170690432434248) (lf 15101206689) (lf 15101206689)) (node (lf 3490077) (lf 1044931879968833548) (lf 3490077) (lf 3490077)))) (node (node (node (lf 73735) (lf 3277151) (lf 7305658333195195957270) (lf 73735)) (node (lf 7449600047) (lf 1117015861950873696) (lf 7449600047) (lf 7449600047)) (node (lf 114912724033677) (lf 9150611975841031946284) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133265261412394) (lf 8634112177562782056544) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1695903) (lf 102263909990407) (lf 108864000491590) (lf 1695903)) (node (lf 11437512784544503578662) (lf 1035930175722176536) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107586627) (lf 8855473083357955145782) (lf 6107586627) (lf 6107586627)) (node (lf 132507192107185) (lf 7231790284410349322248) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85232590957989897410068490) (lf 1053936880133685292) (lf 7305793449980110340134) (lf 85232590957989897410068490)) (node (lf 12819325087) (lf 954863182198259752) (lf 12819325087) (lf 12819325087)) (node (lf 999920078253801626) (lf 8486403099391829803072) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3187075) (lf 8191291192222633558024) (lf 3187075) (lf 3187075))) (node (node (lf 88859811084653856798556166) (lf 1116998268757737483) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 6863008545114027376684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442819) (lf 8486529204579442917448) (lf 15772442819) (lf 15772442819)) (node (lf 3309867) (lf 747685509006147604) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79791760605864921497911300) (lf 3408231) (lf 1044949472826228758) (lf 79791760605864921497911300)) (node (lf 35737416605737) (lf 1080992562489983082) (lf 35737416605737) (lf 35737416605737)) (node (lf 5302214727) (lf 8855274924974350483510) (lf 5302214727) (lf 5302214727)) (node (lf 7315742821) (lf 666607519896076296) (lf 7315742821) (lf 7315742821))) (node (node (lf 14026940553) (lf 109960491499544) (lf 127558248300638) (lf 14026940553)) (node (lf 855784546461073558) (lf 1008916274136809496) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762974726246480931749908) (lf 7822320309438543102010) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958515) (lf 7231817306008113594376) (lf 958515) (lf 958515))) (node (node (lf 1302559) (lf 1026920779659116598) (lf 1044942877098541098) (lf 1302559)) (node (lf 106115624206496) (lf 1053944574500093992) (lf 106115624206496) (lf 106115624206496)) (node (lf 1008927827197329612) (lf 8855392024062220468288) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3260681) (lf 8191020978444014092300) (lf 3260681) (lf 3260681))) (node (node (lf 1400875) (lf 1035937874518523976) (lf 1400875) (lf 1400875)) (node (lf 1477220814650114056) (lf 8043618180232095678508) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1892455) (lf 1117012568046501978) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 7231871355800711905300) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 7453376399873705295892) (lf 1204359)) (node (lf 33538124898341) (lf 136353133158520) (lf 33538124898341) (lf 33538124898341)) (node (lf 58829979639883) (lf 8265042159511796252716) (lf 58829979639883) (lf 58829979639883)) (node (lf 1071984270166999206) (lf 8486511196778003169364) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 9887652990688889487364) (lf 3539313) (lf 828753601236353050) (lf 9887652990688889487364)) (node (lf 1080969475564880044) (lf 131948911853592) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62128917192777) (lf 9150485880549023481910) (lf 62128917192777) (lf 62128917192777)) (node (lf 61030076833839) (lf 101166210834470) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7748434236364146507923) (lf 13691314216) (lf 15570763812) (lf 7748434236364146507923)) (node (lf 104466155454618) (lf 1053965465221333016) (lf 104466155454618) (lf 104466155454618)) (node (lf 14966907031) (lf 8634031091878768312378) (lf 14966907031) (lf 14966907031)) (node (lf 8121147447) (lf 7231871349203642138632) (lf 8121147447) (lf 8121147447))) (node (node (lf 123156108132496) (lf 1008908580441292858) (lf 936856486981271620) (lf 123156108132496)) (node (lf 1613893) (lf 116561923440680) (lf 1613893) (lf 1613893)) (node (lf 193520556818524) (lf 9150639008433912496192) (lf 193520556818524) (lf 193520556818524)) (node (lf 3326231) (lf 882793497290637324) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3342675) (lf 855771900197453846) (lf 4630618117)) (node (lf 129753983303820) (lf 1053962168901124186) (lf 129753983303820) (lf 129753983303820)) (node (lf 8634058123378647646346) (lf 8634031084182186917932) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080992019110461640) (lf 9150593986731289870426) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1187979) (lf 3375485) (lf 882796797167697958) (lf 1187979)) (node (lf 12282388627) (lf 1008906378532012056) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 8412697182392592056374) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040911023) (lf 6493884492663606050824) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282224791) (lf 864785690750451723) (lf 7674638259462424887334) (lf 12282224791)) (node (lf 96111964126363120197550110) (lf 954857684640038952) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 104576584825608357357961290) (lf 9150611983537613340730) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 892989) (lf 7231979435594699227144) (lf 892989) (lf 892989))) (node (node (lf 55528088969251) (lf 1008911878707740736) (lf 8781541999571487998020) (lf 55528088969251)) (node (lf 117111747289221) (lf 1117012562409111592) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181475939) (lf 9150539933640156676168) (lf 7181475939) (lf 7181475939)) (node (lf 3162407) (lf 7305793435686459179020) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3408225) (lf 828759098526138390) (lf 1122439)) (node (lf 16040468655) (lf 1053967666459263076) (lf 16040468655) (lf 16040468655)) (node (lf 130305886822541) (lf 8855491092258906521644) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407546245291) (lf 9150639026026098540640) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1140957193) (lf 9060024344) (lf 130854233047150) (lf 1140957193)) (node (lf 101717107957927) (lf 900825483422728216) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698586323) (lf 9150666024534118629430) (lf 14698586323) (lf 14698586323)) (node (lf 132507057856721) (lf 8191020976244990836744) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 981871590588432522) (lf 1116987274916986924) (lf 8191246172719034187814) (lf 981871590588432522)) (node (lf 1581121) (lf 1035927976698888232) (lf 1581121) (lf 1581121)) (node (lf 6510321755) (lf 954875284074168384) (lf 6510321755) (lf 6510321755)) (node (lf 3260675) (lf 5682263784414951669772) (lf 3260675) (lf 3260675))) (node (node (lf 819750800901554310) (lf 112163608395787) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893181639) (lf 7822239236948668891180) (lf 13893181639) (lf 13893181639)) (node (lf 59930162520133) (lf 8634112164368642523208) (lf 59930162520133) (lf 59930162520133)) (node (lf 3522861) (lf 855771900063236116) (lf 3522861) (lf 3522861)))) (node (node (node (lf 900799099506311300) (lf 3359083) (lf 792721505682587674) (lf 900799099506311300)) (node (lf 62126769446957) (lf 1117021358502264843) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731143) (lf 7822284278442500816950) (lf 7449731143) (lf 7449731143)) (node (lf 7315693613) (lf 101165137092630) (lf 7315693613) (lf 7315693613))) (node (node (lf 7674638256168252833928) (lf 119856096296984) (lf 891803990382395428) (lf 7674638256168252833928)) (node (lf 16711688377) (lf 1080973869248479256) (lf 16711688377) (lf 16711688377)) (node (lf 14295916693) (lf 8486403096093294919738) (lf 14295916693) (lf 14295916693)) (node (lf 974899) (lf 765699906710355976) (lf 974899) (lf 974899))) (node (node (lf 4228112407) (lf 1053942375476805643) (lf 882806693846089776) (lf 4228112407)) (node (lf 5033730115) (lf 112163071459368) (lf 5033730115) (lf 5033730115)) (node (lf 12913153249393756454942) (lf 8486484164185122619456) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195149) (lf 675616912335618060) (lf 3195149) (lf 3195149))) (node (node (lf 90068884478223274941366282) (lf 1080973870792310856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147973) (lf 8633913990591875072044) (lf 128106595147973) (lf 128106595147973)) (node (lf 65427854647335) (lf 1117015866581385312) (lf 65427854647335) (lf 65427854647335)) (node (lf 3277119) (lf 6494019607249497178132) (lf 3277119) (lf 3277119)))))))
set_option maxRecDepth 524288 in
private def p39471 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1840c38140a64b1a4c11d47d383fe1f4c45e87e305120d7c0ce52a1a5421f4a991c69308c14c8602380eb242d1eb604587aca63f1b6498ec5b7099d4c6e2d98746a4ff062c2d6819e8f5b055c3d68200900313942ad47fd8d0e08f23eac6ab0ea11eb63ea87ac8f872164400434384a605ec183927f06861f0c45587fca63305fc9444835900620d298bc09303224c4a8fac09523e91e363178080817b1e3405e531581fa121406d531381fa4c4624380daa52f4a5c04f530f8d8e12a2986c08d25394c2e40e8770a613015c047876525d94c1e3d4881ea5cf0e0c973529ba53602f2982c24d24fd4c0e40f882f917a20ba980c09504b2036a21ec09708791e1e02b80bd0f0e22ec3b8807700064a0a97fc29901b54bf607c819e8883025c22052fb80c6096c06d52f987ea129a97ac17b01164bd297bc2d325114bd608392f385a64a72978c0c705494bbe019809ea5db11bc02b838307e60f5a3c5c78b01794bae41b84a88f171e2c3ba80768f231e4405e52e98a1214ca973c65108510c1618291f6a5cb1dd441d52e3876617ca964c78701794a0e94181d69147230c451870c8f8f4b243e352e18dca0a9296fc05703d600dc03952a38eea1f92944c057254621643e381d5001a000c94452a380ae1de43ce92a2a5374a6c0ed47ff911a1ffa96ec21705394a4600980bd25221d623ebc8590fad205e4558816a5b71b6c90552d9821e4afa413c803104d4b5e1b586db05494a5e94b80bc8f131e2405e52d584be1b9a969d2c706d14b46077829ca59f1dd43c041fd860e07f2966c08d03f94b2e196827706d11fce46187f28fab22343ea52c990b21e0a963c8b110111d863b0883ca58b096c0ef47278e4e213e3a188af118623023e6c89b0f9901f606180cf00f91ca638b84d50ac21ca23b5c76b10912016461884e8fe31fc44668804916322cc458478f8f1e02f291ac1210591210e46188428fa31f4491a82888edf0d843b787f0a5870de494ac0ed25294b0624480da8f7f03ac3df52798186032493c52bf80c2064c1728140a57b22ec3e852bb91561f0a3bac8ab0ee94ad602d81ed25694a7602c80bd253a04ea95cc8cd0fe14ade07d85b703494ad601a80728eff22f43bf52b3a4f60a2a8fbc70d0e8647dc45052a7811a016c0d892a703fe1f04958c8bd0fa54a6e94d87c2a55f016c95352978f0e22ec3be47bf8122011c0534765904e1d8605e87650f211d5e3df87c70eae1d843b88825252d4ab63c580bca52f4a5c03b52ab817a0f5c3c5882191562082954c7c710b22092953c1b103ad4a961c183dca54701cc0008136a54322f43f1407d809201f294fc0970906036a94cd29901791e664558798a53b1e6494dc8ab0f154a663c6922f026d1f9e3b087e6a52f00141eb5295812249e23cac8bb0f294a1e94387bea52722ec3df47a9917a1ea240ec8bb10391d7605e878b0eba20841ea5291917a1e220b0c09302c14a3e061829ca51b02f43c5875d0f3204e2945c10f02811e6e3cd888d0f894a2609b80730f2a4a1e45d87708f2722f43c95281812a4a02912c09724494a163b087c69103230c44052838f8e02f43b0878ea503098c108527f8362075293ec28924f702f43f088bb0f0d49e602680a68107017c04148998d9a1da63b4889882cb024c0b247ef8d5a1d323b6c76d0fdd49de0da81b70e291ca627a88490e521dae3b588b6a4eb159c2cf4805900a0d8a939c39f08d549c638e8724a4df05440b75259a4b21fc23b3c8b10ece20241b0526d85660b22935c8630ed620341b1476f8ede2012934c8050fd323343f452678c721b9a932c8431186217a931c56f0e8d49860e782d6914b2294386525f89821baa92ec7b5108b22cc42247a58ed61e9292dc85310ca1fe2426c8cd1099496646688aca4af03e414e52558a82494e386885111662292928c31f06420b04107524fa4921c52926c29b0526036a925c6d50e8d4926015802d0bb5491e0dd8265041d4916131820ca48715d434783bd08c1136626a84d90752004c40988bb0ea94906342856f086a1182268c8b111662182263c4c7018e134291fc019005a0f1a91ec34b063d48ee2b981a1033e06241b952078726481a91cc09709160e4c22052378f7e48d645d87e0a467031c06b819e80ff017c079807ea463208c917c88d0f3548b61f5860b0e2948ae15a82c6a45303340698030a44f1d0c43688b3118948962468440a4471cb429952218d161a4c62a521f892a036a90ec57308cd486e0798187033d4866079921780be01f290ac0f32427017c208807e834f15cc23541a1834e030c0d052118d261d1a907c5af241b121c267441380be104c040520b81f20dc41525209894e207445d8836a40f025c2458438a40b16d43a352038b521d1a8ffc097071a47fa900c48500ca0fec1c583eaa3ff110c2418438a3fb1c4c16351fb8e860d8446088c3100d47e629f8743109a47de46688bea3eb099410851f3836608328f8c7170e4e178c8f7c8af10d7230c43551ed8d2647ae2b98746a3d3157c2a051e7823a057a8f2c70f0c42187413481de8e571c5c39551e38e2e1c7c39451e1865e0cac67851df865e0cc460a44e389c2138c0184bd18cf22f428eec67d04fe1b4a8edc73505560cd4193830aa3b306cc13081e6a3af09fc33e822aa3ab073c0f847258e2e1c928e9c49f1bfd) (ReplayFast.packedGroup 6 0x296c3988719114e0ca419689a7138e24b615a834b0e9e1d3418e8265092a1b02117c673011e02240468741142e1a4c342868f12a629a452d85bf0cb222243ef822f038224b29f0c72527bf22c444153dd811602249edc32f02e14f663fa88b10e494f5e24384c501b54f562df8658a7a7123c36053d189aa15129e7c05b104a208494292ad0012075a9e6c08f08f621929e5c09101da036a9e4c56f0ab120fe301887b107d4f1e02780a8a6cf03ec9b353c58efe207a9e1c3d7261601da988c18b01f64c42918c059116648c409d53c18f2a1df29dfc5d10cd14ef602380a8a777045c99345918b2213942a953b9831a045c0ae53b78a9e479a9dac11b056a0572209c04b08254ece0c68140a76305fc1698136a75f13942b585850aa54eb6088818502b94eae071803f013d4d36341934ca75305740b0811d0aa54e9e15080d909954cbe28b874ea39b176499751c7a38e11cc23e91c4a38f473423891c6a74b185438a53a386e203e494a804d046e02a49b09356a743105c0424395872e0e5438a5379a52a013411b9378a73f209c1ea539d8ae611829cdc38f078d4e6624283eaa72f222c428853ea72b1acc3a55393a57607529c8c2b3058d4e3e2038080a71b03d49c5c41901094b8607e92e0a7130ffc1f5538780c2064c06d53858b161d3a9c1c6850cdd4e069348360a6ff1ae43a5537d81ea48b29bdc6c30d414de69a28746a6ef005c90b53758b9617b29b9c68126e31aac336536f84be1b6c150536d860e0d029b5c0d503391b8e3718746a6d3094495653678b5e068a9b2c25f0e994d8e0ca835ca6c315d43a3535f8d161d1a9aec34901b54d6e38882c8a6b309740ca9312a43f065490f5357825e044c163535586fa0f529a9c687047d4d461c783caa69f0bac38a521f84d6487a9a6c5cb0cdd4b9697284a688231044041534b82721d7e917875e919b4d1c4665349890a1322466c0ed11994d1e36f8746a68b03c49a1c45901514d0695c88a8a67f00bc1e4533d90ca1e443b8882700ee00141ea52eb90ca4baa386c7fb0e194cee15a83228f071f5c3c188a4a6730c0c1ae5337817a215c2c047d381ca0914046821d0fa54be697c8140a66b0d74135874aa54b0b94952532d86fa0f5a994c19325154c5625c86eea6131a143a352f982320b2297ac59b0a654bbe181835f06b91f460468219035a1f42973c0fb033d4b263a1880f06c50e462b981a2871f0e441c78714a54f1cb418052a5a57e0464191929b86ba09ac94bc58b0e954a0e079922d8092485a8f4c0fb09911f163e2922f0275475e3968642919b133c99684ca9197013499447d1848a1f42464c089252d231e02d928289b3016c94d44d789ae1362462c0652459230e23b93088eaf01743ab434380b60d0a0fec08d03f922fe07392f8917b023c97348bb84a64bd2459c47925491e3602f878c9157019498a48a581124bba44dc24d254d01de02b807680e7015c039407980ae01e203ac05700e901ee02b807a8cb71cc432d46578e62195a32cc7310cb1195639886548ca71cc432945438e66150a29fc7330a7d179638c85e483ab016c0ea409f8112027a0ffc08d03fd055e045815687b301741ec43d780ba0f5a212c08f08490f5602e83d487bb01741ee43db80ba0f6a0ecc05b03b1077602d81dc83af016c0eb41db80b6076a09dc059027504e602c8138826f016409b4423811e108a213c08f084d13e638d84f889ef1c6c27b44f58e3613d2100c08d040110a6047842886171cd418545458e6615122a0c7330a81224639991e886271cd418943118e6a0c42187c735061d0c3639a830c89e71c6c279488f865a475a2f3c7190bcd178638c85e08bc71c642f1488b9166229243cc8b310f120ae459882a8fdb22cc3f647a391661e8a436c8b310d9221646188be8fb7230c3ed47b391861eca3adc8ab0eb51ef645587bc90cb22ec964475591761d52408c8bb1115203e408880e8ff720443fd47df90221f7a3e7c8110f9d1ee640887b88f4f20443d3486390ca218a429c86510a5212643288488f6f21943db487f9136221243dc89b10f520b644d882c90df226c4374763919a1d8a43ac8cd10fd200e466887489b7200c26d488d9006224242dc80310b520f6401883c9037200c40d485990b2223a42bc88d10ad1d6645e8758902b22f440a47bb917a1eea3a1c8cb0e8523064648742917f23043a148a9917e1d0a453c8c70e85228646287428e1b22a4386483f914e1c323b1c8a10e19136e41f84da80271d8c009475f8ebe004a3adc75b00251d663ac80128eab1d54009433f860e05ec127833ea667098c355834b04294c1602d9304a58b018c9625247812a491a922c095248948863479220a41f03ec9074439812e10e2057c091015d02ae04880aa83bf018c0ef443b812e10ea21fc097087d079e03181e683c7018c0f141e180c607820f2c06303c9085604a8214841b0254106420f812a083a108c095042147ce04a91f28427025410943eb80ca0faa0a0c0610281021602f80848153024405440a78122029a056c0910159020602f8080a3cf024c8f3415f8126057a0aec09302b9058e0498162a42b012c90a51d980c647623e8c7d103fd4cc60c3928b80c24a2a997c5d700611f7644d87dca56b039495a532d88b64812995c68f0e8d4ca607680910152029c8f6819ea64f)) (q (ReplayFast.packedGroup 6 0x3b940a894a3148d424e0128017025d423e26a84f49f17024404a80931f16424410e9092a0ff137c2ac4ee59dca423c065802703be24e405f8091002e0254049921729c63e2c84b9091043a0dac1b6907ea9c7025c04a80930382299c9a68a8103f23bd40f5909a9dcb423c4c780cb017e025c00b8095004e024c0ef893920660704533934d242e2a0477294e183f2426a847c95f29c65382819d08f05a640caa71c95f131e032c05f8091002e0254013809304720dc490b81df127241ec772c2d31dca07ac81954dda9ba0b4c81854e181220254049823906d60dc484154df8c121c52a6ec09320f5536e24c9341914e1da43654e838e6a025404983111d064d02a6cc6870e8d535e346823ca9ab19e40fc83110caa534e43f87f69133226445354d1914e21bc2f054cf839e428283ec095012641f2a66c87f0ca95076315941ca997170c33c81f914d329a432a54c98e6a0ca4a4546cf914e1da436754c7943253169a68a14a987054451f54c1812e024ca47494f812e252c9d7894ea6e3025c04a9370a97f19bca5ec711059552eea5d8a790cfa255aa5dc6750cf2256aa5cc5bf0bc552de39a948aa96b0d84a59c809296322c439554af8122024c7cecf9d21053f7e199874e85b31c7c16c4f9d9fbe059c7ce54ad8fe61faaa55c09321010b6616c872529531db445c54a782a24d0418654a1812e025433c867f29422602a52c4cf08cd528e04b809309ca1562a50d34d12f1527e3b584f4a93b00940648140a937032c05f82a0a9331da445353e7a7ce2282a4bd40b09e5525635586eaa9271c5c39288af292321ac44287010bc5523e27285930ab5523613081b303c1522e33c81f911524ae418541b9837206ec38a54898e2a06ec1915487811a09143c7442988ee0e0c1ee930308514e261c59388a90b03e41b8829ca90711ec1c185fd07b952062fe83daa8ff10ec220947d8ade5082a3dc25303064ab2a3cc1eb03560712a3bc18f06320572a3ac0f928e7062406d54718ae611343a3546f81f251b60c580daa8d71b9424284caa8d30dc41b69186a8cf19eca1454658b7e47c2a31c5e728c347bc392545fa886036c0498322942727741d28a12a8ab5154180484f8e2e478c196884ea8bb0cb413f91faa7bf4f7c32a545b8d9a51663b488b4a8af19c43428438a8ab062429581a4a8a7124c3a5545181f603b47ba43978a2a0e5c3a5861507d5513e1b682cf056a513a30dc61b03cd513e0c4835d253603140d2544d84ba0d72a25c25d0539512643188c0a88f039c237928ca88b19443515443812a098c06d544184ce077aa1fc59302c950f64038362a51b0164946543b843a06c496654398ba61c52a1bc2950d26028c11e52a1848a0a2495092cca86b09140d6821903fd50ce363828ca827122ca095431831e0c64131835ca85f0c6492242a78a4614a41e3429f854e031414f542d868a0aec18e542b865e3392a14c5bd0bc5509e4018868a84b15c43a354238c661cbaa10c4e50aa9507e088815ca83b0edc2f6541b8f66217aa0cc2fb05e1505e17f8378a82b1a043a3541387260faaa08c86d11050f3e34486ee878b0f1400e83cea81f229c3b486d2942f18cc50b540d8e2217caa05c849118150262af859ea7c719dc9f15407908621ac2f0870709e5501626f850ca8070ad41655401877a143232cc8a710fe19629ffc3bd0be54ff642287f4a7f7172c33453f98ade10d42a953f78f6e23029fac85f0b394fce2688724a7e3173c01853e9909222dc39253e7908a13d29eec8af0e494f4642f886110864bfe45884f50dfa1c92854c5cf0b9a00c2537c56727b929a643a88a894b7137c2a94a3d8ae64c22516c29125fd271e2b093d0934f1ad406d4953a58e0d8a444c26b0d81221e34187468f631b0437bc26b0e9d195e3398746845f08bc39e86570ff21cfc04487b7011605c232bc22f0e7a195c4e393dd0f6e20343d8884d0e7e1bdc42ac33306c51bde9f8822f0e7a022c047874f0af24f9a32bd3f1045e1cf439f808b011e254c3a785790cae4fa43d846f5852e0dda32bc73d0e7e022c04481708a8f4ae43d84313841619aa117c22f0626150e2ae8746862708bc3a386f50116023c04685471112221c3fd885314de28f42a185450af21c2c3a783330625151e37a86f714d2022c047808d0cae196434b85bb0e121d2c3a685790666151c51e854310aa1fec189c313134e0d2c19789c68a8f022c047808d0a8e152c2a4871521520cac18a89a68deb1bdc5348731011e02349f88a5b0dea1d0c45487b910ea195c34b874d12a64f744e346f58116023c046871b0de61bd451686590ada221c51e88530a894fc61178746a7cb1d0c37c8724942f172c2f746f7845e1bdc3a3495381160234199830f0696269a37bc6f7138e022c047832f27ba1ec43dc884d14de28f439985450dea1d0a37bc6f7134e0d2c3a7857912a64f94045808f0e66150c42988c10e36285c2ba8a2c92a70cc44a993ef84164fb615a831c8def0cac37b53eb852e1baa37bc7350116023c0468a5b061e0c4419986f70e9e22a42bc93e9909a4f9e2a193e5947a29be2b78a1694b7022c04787f90ff6214c3a1871b0dea28b42a2856d147908be1178a6f0d16285a117c673045e285c342868f14d2296c9f1c08f011a4f52117c6c3045e21fc50b86730d261a14347895314d2) (q (ReplayFast.packedGroup 6 0x19bc2dd94c7141647dc26a8a0c949715743a282ab0e3e0ca438b8735012e02545138a110ade28e426a81511f6a29449a6866f149616ec33f91f69f6b0aac194867920f93e9e42484f294c71a243a34a5f915e478a493c5670c960ca438b873511ca249c7d3871f0e4a22bc44286730cfa19e433f8a6326e2297a7d3c5670e2e528478dc885115e1caa4bcc5d10d6e19c2493c097012a4d342b383290e2e1cd40488093124e25e478d91e3115e221433986790e8e3e9c85282251f253c6e04b8095269a26040fc917292f3025c04a934d06521c5c39a897929422604454888503f221d445787250df61bfc32a94c91dcb1a5c51dc3330e9925e6065802703be025c04a934d06521c5c39a809323c622bc44286730cf252ec313874714d63e9c0e7909e924f159c19487170e6a249c44288af23c62452493c097012a4d3433c89308c97239449d89270c9525260a8830c8c9725242b4832b05561c7c39a864a92af0cac51d464b8e2e025c04a8725115e2214339894712f2228c2dd866f12ae192c326916c92f3025c04984d309aa4f244a5492791ca41fc4a581510a46032405f8093033e4202472d49d05fe3b944938f1b12f224ec472832b0e3e1cd432b8fb5129241fc4a5856329cd3ed61958f9b8ad228ee38f873529cd253e3458a3a896f11a423384b70795239638f88e5129215d44a348e58aba4fa447280970126049427a84d309aa252c4a7855b0af23e569e8859e9f23048497f4979812202547ca826f06d63e6c7c88fb50e6a25e433d832b213615a42b1896d20fe25c284dc717110a425e44a86cd21271a5c3a64f919f2a032c01381df06e20dac38f87350e2e40cc339869306563e44849907f0e4e42462b18a0ca067024404a823e9f7b024404a8fb58d2208fa7cdc091012a3ed411f4f919f3652bc1838f909f6b3e343498a1c9f2b024404a82389f1b024404a829729ad3c6e493893d0122025411f86931329249e17f8ee5124e258c7c589170e3e1c5c04b809506623c6c4cf856723c622bc442873113564d344d281c129253e2e04b80950cf219fc4d5934d13493c6e38f8f1b13363df62b58fd89e373c6c3a3857313293c6e2b18733066219cca734eff88f63bd63528a1590b21e3a493d49d142a3df477f89271f36424c2ba8920924f005c1b8836d24323bd40a88f8b124d3bfe77f80cb004e077c10b8017012a43e478d8f8d22093c6e0659485215d3bfe065802703be085c04a8f951dfe3c6c0f79135290a42e277fc0cb012a07ac88794851dfd3e5605f93769f1b07b47879219215d3e2e06480bf0ada15ac849819f1f353df650a8745293a032c01381df042e02fc04b8091012a07e47c5836b290a3ed49a6866d26de3df41838fbd0442448a7bec0270196077c04880931efa24544bc81c121313df67be82212066425a7becf7d1f1a0b4c7ca4fb593023e9c7c890930aea28627c8c09329ba52ba7c5ca151f163e441bb81f90e8a025c04a80931f4e19b433787490e1e156ca758575212652fa7d3d4c30ade28627c8c09106da3e9c7c54a15a93a005c50a837106da48647c88f8b1deb032c01381df012a024c81a909b2146429c77a82d321213e4600b921906da0dc4065802703be02547c88fb5220e4f648878f1b03de44d29ecc09702a24ebc493510f83d607a479351078196009c0ef809521f244148838f0f212307b448a4fb586da0dc40488fa7860e3e9c11082191f693e4606480bf033d2856a4e82ff1dca28547c8909106521cd410b910f27b252ec7cd8151212641fc51c89710ace53a29eccf9121221d1c344868b27b242bc0e08920a7b3032c01381df12f24f647cd510f842e032c05f910ea123085c06580bf2122443ea0a82a1221d42460fc9090a21f443c98494eb82a22832887c097012a024c2ac85570e1e19c43a48376a123025c04994c30ab241fc389909305953e4684881f9221e3e2e7c88f8aa21f085c06580bf05421d1c345868114314246065802703be085c05f8091012a024c7c790352136424411490a306d60a843a390a70d160b4c4b44f918122024c11082191f213e9e7d3821d221d41f60fc8e829477025c04884bd08cd285617f8ee506521cd43a38673147641f47cd856303f228544c094e98e3e539e38b8726942b054410b80cb017e025c04a934d0d021a141508f8b1242070450a507d85fe3b943a38a3b20fa3f6451fca3f03f23e6a83ec7470d0a28347ecc097012616242ab4f9b812a41f47cd81671fb13e6e04880951f3542be04a90ae9477424c83f80bf245a009c06581df147625a448a80cb004e077c10b80bf0d1e1a1434589790542539a51dd09320fe02fc91682ab14764f64a748921141a05440e08f8aa9d3085c05f80cb06d60a8436b874ca98b0544a6753d9842e02fc916909320fe0aac51d80cb27b20a843448a14a7b30aac51d8097012a0ddc19994c527b207e450c53d985561c7c19493d9061528ee10b8717019602fc34786850d160a841bb833329d6539c51d94e914bd53ae38b8927126253a62b194c8a9cf02540e08f8b298607e48828f0f03da43e297fc56525fd52fe04b8095297d4bfe38b88c11142212497f54c7812e025433c867f298d441e883904b05a643e283fc097012615b483f54e58dfa13d2a71c33327093b96a4e89b51dca054452394e30ade2882a71c9b5293a) (ReplayFast.packedGroup 6 0x158c39982ab02a24952523c6ad0e95290e26e8714946b01240414a25874a28662df85e0941b0d343a749b189ca154c4d4d4130a4126960c49442933719ec2b28999874a501a4b8c43508d125a62e48a1892c70ae409582ca92bf1a642e18652927b0ebc1dd80309273013c057493582420b32111c0871f7a088c0438f8d11ca235a48bc63f0e5d23fe78e914707e24522474c8730f9e07c246bc9710e5d088e0438f8d04463ef431e47ada26e452c32891528447032c01381df010e3e344728223131224d43c18a708447021c7c688e5012202541119353125e033406589310d821a648da4223810e3e3447280cd0196025c04a822322e646b43d686c114d619448da42238196021c7c688e5019a088c3d686c08447032c01381df0f06088c8da47ad812202549a9478d90da225a111c097012a1a5c34c822313011e0e0e7915084471a1c336409d8f064b3204dc6310e5d021e04d809d136a021c47289630e3e527446b83330e4a1e3438f8717127a3e2c04a8093115e22b43f48223110a1ccc38287311d4639fc74282d7049a06c40bc81070f59088e4d8893d019602fc0488095122e0a8413d8fb30446459a46bc09b010e26c44728963127a527406580bf004e235c48b478d8ac615a43c648d784f6077c150905f22720b4c8be408791ca026c04e89b50e2e258c49e8f8b010e23a44cf91e311ae22bc47f8885012202548b982231f7523fe398909b135523a604d894f1329235e2b2855f0f1b266483f899a8b4315e42d047278e2e159c393408791ca026c49e8963293a032c05f8091002e009c0ef891711d207340e789a90f1a189c4d281c11e263e9406f904f0126425404b911d13521b0c46b808702f21ab477f912091d324f40488095226e3eac11090fc813b026c49e896311ca25a4295872f013a26a4474809d135224f406680cb017e025c04a89b1122e0a8447f827b039e44f49a6913513561b04328914291ff26944d8893d019602fc48b82a104f607040e790fa91d318cc4d289170382073c87e409d933e24f406680cb017e18c43168629122e264c4d882a1099e269413d81c1093e445204dc8e90a5623a404e809b144215cc47f8fd9148d23fe4af894f150a19f419482ab02a2158c51e907d150123a604d88ff013a0aac4748a2114b215d449c9309150124e683f8a470abe257c33c81f920fe291c19481511d0523a604d88ff12be0ca452c809d05561cd44728a350e3615945128a4b11d22a1433e88a710fe24e454081f929920ccc5088a750e9a1a5c32a85bb0b7e299c3478a8514b2033405f8a0d283a133a50cc62b0bd9283604b8091012a119450683b7093e281a508c7210b8647da49cc097012a1a1433785bb0ba247dc3908a7491d3026c47f8a35144a29642b2895f013a239404b80910d1623a4233856f148e05447da8a4291d31a2c51a8a4b0aca257c04b8095097223a449c934d1502284427984f5073e04849ad85ec942307e419482ab108e210443f92b9143228ec18549399272281c51a895f0052005c53383cb074a284250cc69703f219e450c86549497025c04984d309aa4f2452348e992be032c04b8095004e1b643368a8103f2077c04a893911d2189c53a81cf226d23a649c8a07146a257c0148017012a299c1e588e89487426c5404a3f8bde28be38882c6944b026c47f8a209433170c3568a749423070488c4a0d83f245ba4a5c12109e923fe29388e5019a032405f8025002e5304296819f025e52ac0a88a391296289447f89e92136049452184cf093e3f92493c56f124d25d609782cc9297032405f8025002e252c293819f025e28fa4b8c52d0c7d25b636c84ce92d3032c49dc02703bd249e04b8091124e10542078462924f033405f8097012200a400b89270796118c23486df099d249e06680bf012e024434786332949192e1508378813b026c4c7809d0c9653044b848e9874a070488448d3a892167a325c0c9017e009400b809302a2149c4b688e9033e04bc112c1251fa10276472809d044a15cc4b4422582a2283449d409b91ca52743258927044a25d4508809b013b3df44b8409b92da15a4a5083290e2e1cd40a884d51152213443a89c70a8225a423c815112da15a4a5088d30652024404380950126253c2b98989096e26040fc84211f1e40d4741809b013a060438482b1055e19543ac869b0f11253e2b9894e942341fc2b8897102a2283604a8093214a07e44c0930912d10896a4e88e50c96249c506907f14220894a128a38844b1c5c0658091012a009c049856302a20aac1948735214a3e4c81b82250e861fec18682d303be427a508c64b11ca0aac1948091012619cc508856302a23a0c7c98221212928464938a0d20fe148c51c4a0d8c96249c5258a0d1422289c5178563143128be0fc867905560ca48578e8294230ca433c8f9a941b249c5258a0d14a24c245084a0d9496283451784b7141542be0a88a199fb22892506c64b14960ca439a8569141a286438f8717129e52ec3934a0d8c96292c2b4871f06521c5c39a84b7141a19cc3934a0d812e0254049866f0e1e156450644b7812e02549a680910052005c34284b6a14f1a5c3a8509b8d024dc2525c64b124e292c2b5857321360aac0fc86790aba0ca4a758e82a137192c4938a4b0ae615ac2ae8745141b0aac194873514321c7c38b8097012a)))) (q (q (ReplayFast.packedGroup 6 0x42ba8d6c28506d144fe032806300be3c8487f81ef22754406031805f1e4644040f7913ea33325cc52681cf1251443646f910d11cd460e2ba9308a2e701848b7805f1e0545be7ee814320791f163e281dca2cf034c06084c92246498a89ec683087544d62838746a247034c06084cf0d161322890c0c101a6133c26486e524764d1a88ec1e91e69443e02f8f0ca1c70b4c8714a6780ca018c35686229223299c396852d05fe2442886c1cf120d246622987469223244406780c1034a034c02f90f5099e443448c89b721f223ca886d10d1201246687a85a310ce203c48c510d80be27ac87cc0711e192466031805f1e1a430c87c81ed06ce1b7451d4911819e03040d289290b46219c40790f51232033c06081a501a6133c264868b05f62444197836326c2237c0318061003e0054491812f024a3f5c1698fc6a1f3018c02f8ea39d463c3285cc06300c20d4c855c2bb05ed299e296852714cd41a603290d69fa307b40f5910c94cf1cbc06980d1019e0304011801f002a42bc533862d0c660f2c7e884c912da1b9436f874d21f242e27e8c06500c6017c8d2914d1e76467c1f8891b12ce073c4fb4a6781a60304031806100be133c8d79069229a3cec8878a6723320b4c473891100e2259a533c05f1e76018c8a68065234a018483480cf003e1d248d982550bfa11fc53390ab011605e486c836f230603940f68fd1118e446600883dca21f033c06081a521b144260f688dea20f1a44882d40d058d25d600f801512e943e63a3923b06f142e61ae82b5025e0b22857c06300c20acc17950958d2217d283ec06500c6417e2e48620a09f019402f8f3903da460281bc99b27e925b606980c112d940d60318061069a0bd27ecc77710460fcc1ea800500e93f4612393ce9f77091c4634fb58eae075a7d9d26906c53e960d5828184aa075a023c0470501104602584109f3711bc21183a91f27205c4184f8fa4520faa7c5c49307d53bfe2e886709d4743440f690c29d0b035c06381a49d07113c1c6843894e316b40d14a6d84960384956454f8a9e0592533c34b287d290693b81de943b109435088591065285629d815693a305e4083813a931301640c0878e92b70db418e489b89ce0e6c38a4853849a07723ecc17f027516462b7842d0b210a06075808084f301742fe808f0ca206c413c88c703ae226c3e48281111a1a8213cc27903fe1f64958888d0f120a1c350427984f609e450a86a08cb7254c39542258e3e1bf49c2858b0666089432d852312b633c469091e115b615a4429495b8e3e4e14112858b0cb60d4c645832f0e3e4e14112858b0cb6148c1a98cbb19160ccc37e8569158a214e09283630ff313d442288088cb728341a58c76844b0cac9c2929704d61c744c48a710e3e089477f835b14da39b435c80db0cb6392c4e883330b161bfc37e86f90e2e054418687f90ff6214c3a185450ce6107450e895b1c11287638e85731c1126269c2871f0e3a4a5c1128eff06b6196c4e883330dfe1bf437c87170d7a1adc7278151061a1fe43fd88530e8615144c485731c19262620e8673270a4a5c1358a7714f2036c2c58e0d12b712fc2dc93cb2439089632d8303270a4a5c13583330b161c7438f86ff044a335c4c4898519861af4656895b06a2322c0a887f10619256e2b9835d01b61fde0cd84bf0b7108964e882250ae215cc5204225a70a0d6c1a692970b1608940638489033a16e2112d3850dfe1c5c37c833313a2522c112895b24222872112d3850b164a5c135865b0c8e0d6c36087f70a460d3437f87170df20ccc4e8948b044a29066f78b07270a0ccc38f86ff0dfa049452084f527fa299a520d43d0dfa210c4e7c12509e9089618189cf097e036c00a801f146229040b285b7025e242c0a88224939f1bf437c85b9139e487423186730d260e7c4608fa71881273e076819c8fef110491c85d309ce4d3c290465b93a20c0c9c2929704d61a5c199858b0e3e1bfc37e86f90df61c5c2b594a328424ebc291814b031e1074247830d0fea1fdc3fd87f3108a21fc3a188070ce63a14a45865b03ee3a8c1a68e8306c6273c6bb8c151ad2036c27980a324e53a8e1ae898517d632b4a1b80da9d0b162c94b871d0e3e3a147518a0d1dff335c35b8cda9d47366435b8d9c9d0b21549c249d1a70a0ccc2c5871d0e3e1bfc37d873d0aba148c542942102960c343fb87f310fe201c1b189d09d073f64272858b28424a5c9d7848f0a524e140c7826b1d0614844d8806507261adc06d84bf08753a0e94b848f270a09ac1759387097e1c5473fc48f0cc20e6c21d4a858ac615a470c4a758dfe1bec2aa85530296107418694d30ca529ae453887f0ca5299e9c2858b0666299c5358a0d0696330c63b856b2842052c1864a6ba70a0ccc2c58d83191615aca10835302960c346784a67a70a0ccc5338c8b06a625246784a67a70a0ccc2c58a0d0696252463b49d1a70a4a5c2c58a6b14ce4e1494b826b0d2e273c6cc89d119161af435b835b06a6036c6ce8cf10ca6195420e81f91ad230542b984bf01461a4c2334a6ba52e1a5c9c28a75069a36646c186b7275e29ac6ce4a75a52e1a5c66b8cc30d6e4ebc66d8a6b883a194a533c26b0d2e28341a8834b19ae26244c28c770d7a1adc06d815119b6535432a8beb03ee50dc6564a5980c6078401380da94a322bc43585e09497) (q (ReplayFast.packedGroup 6 0x141c7a583ef29f50e1e79f838705a2141c7668fd30eca3b4c507935f00ca017c7a98fe787da1912769c06500be0fb47a98ed3141e3b7e34785fe9da7141c5314ecd9fee0b4216ac3ed25d10b4616a82d100ca017c76c83879fa639d216ac2d100ca162c81142d187da034c06082d107e60fc416a902d203640bc2d5900085ab0b441f88fd307da0b5450e83869cef07b4494438787e60e1a73ac90100e224a21c3cff300c63fec0f5892885ab0b441f982d5205616dc7f342d58b5616b47f242d185a214ac3b242d19fa6017c76f805f07da143c16885230b4e16ac93942d180be39dc0318ecf00c23b2473a8ed307da015446e8a57201e3b74a508471070e4b5c1688ee305aa17dca7f8ed100be018c767892903d23b32a7fc6db0c850b5646e82d514994b5e06780c100be03a47658ed11dab0dc40d2438780c2017c76480cf018205fc76a94811d950b5602f8ed3070a39dc0318ecf00c23b2473a805505a20b5477182a929bd0e1602f80631d9e0344060825504a6091c7718ed525ae3b4216ad2ad10420f740078387070a4a7416a94fc85a317f412a92ad10420f740078387070a4a7416a82d129fb1c94a7cc763115949ce76e9377294249cc3a3500f87da034c060900e9fa7166c7e954f787da034c060805f29ee0fb43b2805f29f214cc28394fb9eb2448c3a354f98eca017c2998507268e3c5aa7bc4cf1e2d53d642c86a4a9e316fc33b85e29fa73f4c24d87650b46218445887a30292459e395890ca23b17242f7500ba23a3c92801c5f90e8d17fe32286430b9217ca2fcc0d101821b8432286910541042612380550f121e3c7dd8759250a17fc2fc8109021607543b19371115a1c944864fd389360fb48058fd32006459c1f887650a66141c97494f1268e53be06780c129dd53c606980cf0182133ca77c19f21d1459e06980cf018201948b384cf033e43ba8b3c7650a66141c032916721de3f243a3836d0daa1d328b3c765203b14cc2839346a02f16f42f050039fa6126c80183ed00ca47248918765226a14ca801c49b07da1d9406980c107e2400c8e1900f8992448c806d3610a65400e7e98ff787da1d949744fd389360fb406980c11fa63fdc1f8902d20364006264912312313fde7e9806520493f4e24d83ed0eca034c06080651fa64084267806300ca3fe481086e5200a07b449b872b116e218c2ce855d268d3f4e24d83ed07e228747f980631ff607ac3b294ef126d3f2606780c10349247e0f5891e943b034c06084c9099e1b944b6806329e63fdc80e900301ca07b450e900d202d28760318ff70bfa095423f80611f92034c06084cf0d8603440678055003e00840478383143a191c3289001041e085c959916702f2057c7e9500d888a4d1a805c49b07da034c060806529e2403c80684cf09920fc4805901129e7114c9a354f1893653c41f6876500ca14cc28494eb224253b2a78c3ed0eca41a41f885330a124352a77c72b116e218c2b3859ca9db46841f891a8a9d74694a57c3f1233d413e03280632292413c37291a8a83b50743a354ab88be1d1a843d08702ce3e8224dd4ab07ea126c1f6876500ca52bca6e92e921c9537606780c1033d286e3a3868f0d12286aa57d4af2956126c06780c1033e530aa6ac5eb0e8d530e03280612086050c7f154bf8e8e0f24a0ec6730d1650745418a610b7e294439554bb91a22192a00c4dd0aea5002a57c76524962432a55c0650936017c06780c1033e3c1aa1fc5f70c85126e24f849b287d52061b681a4a87f1d94541924b8e5622dc86dc86324e93cfe1f687650a65126e1f68765093614cc02f83f307de3d2c28283ed1def1d1c2acc023002a1a2c34483c889370fbc1f9849b0942127c3b280cf00be007c86d8f49287e156479f815f1ded3cfe02f80611dd6018c78f8055011605e445d8f3f0e923d3412a85fd1de9156602f8f4909be15b492585590e8e244606980231221492e29a805f00c63c7c2a88f450706108c41888212906492c7a6543f87da14ca8d9c3830845436e1f6876521b614ca87bc56d0e8d436e1f690db22193bce7658eb902ce3bca86dc023002a1a2c2f583c892eb033c06081a522e52446345868108751d96488897521ee436c3b2510d8a0a1d1a86dc72d00be033c06081a520d20fcc78148d9a6b63ce23b2c765235e25d487b88f50e5a034406080630c7218c447988df12160a94886828522711d968d7852d019e25d406081a521ee1cb4488806500c6018402f805511b2259c86b90bd1e0640f486d847105a6039c09a90d30e92437c12a8765290143de4ba8911019e030403091b3034a14b4293943f13d6278ca45856510be210ca5590f70b26279c8478143209152ae06780c1034a443aa1fc0cf01820694a1f910ea947007c00a812ea943017c770548b8aca167a9e1c01100064f0aa42c06100be3bc2a1fc065287b0fcc878541d8d161a1453b51b3922250744ba80cf018206948d98a6700c646bc88690c2a83b14b447a5407852e0de29fac3f520dd4fa68d993d98d1623e29bbc06526ee0fcc1fa9014a6ef019402f8ed907de3b5a4bac52712e94dc609a813325214d6e1f983f5233925d690c872d12e94bfe3b8881d07a949ce01180150bd60f2a92ac67b11a548e617e872ea4330bfc39751b58d221d1a8d9c901093e242a0e9d2df0ee2074c43251af85f6) (ReplayFast.packedGroup 6 0x44d4a514e758fa628741fa81c91ce939f600f80150a0e04ba73ac06521de1d1c2d994dc8fa728741fa81c907da019473a8ecd0fa606ac7678e7d22513b3e032912a9d9b019481090251cfb1cb47644e75943a0fd40e4806b07da0194a75891121ad1f4e50e83f503920fb403287d32392244487847d3943a0fd40e482d10af20fb4069806500c2008c39685f91d9241cc8c68e7d030203940f687d31cea234432285f71f761a3c34184790876471a764c0d301821b7c7664e7d8e8a15e403280610b7213fa73dc229013d24462db91228fa7034406780c100ca005401086df0d021a2c34686d512221f4a73ac0d301a2033c060806500460054010863b0d1e1a0c34884cb08761b043e9c20f015647148e591790fa63f0a50ec1c900d60b441f6806500c2467480a906f030228748dd80e708e646f43968e7521ca16cc3a38ec900ca018c8ab85f9231207b41238e7d1cf650fc0eb4ec980ca018c8ab81ab224939f6032806322ae091c02a92bb250a4ab4a43808922ea3efc11a92949cf70194031915701a2033c060801500421b84340868b0d1a1b544889189041e02ac8df91b922ea3efc0d887d38ca21f4a73ac06529ba3f4a50ec06500d607248ce901507da287453691bc943b01ac0e480650b6e4392251c8b50e550726035806507e20fcc50e81c9094653aa0e4ca1d07e60fc40358e7b143a07242b9874707e201ac50e85b721da1cb40e484bd07da39d250ec3f307e201ac1f68e7d143a53bc53694dd21d929b606980c114da133a73ec3ed00ca53aca76912121a939ee807901894db1cb480e4a1da032287480d4a1b8afe216c3cf476189a61c52251c5b721a907260e483f307e201ac1f684a3203228742db8fe089470b442bc81c907e60fc403583ed00ca0184251919f0e5a403c27fc53309fe1482251c0d30182132426583858b624d1a0e4c3f307e201ac1f680d30182470c26485b721d901ae1f680d30182008c00a81c900d60f1c284838509460fcc81682a70991128e02f83ed004600541e385091dc10e161f68015004601ac0e8c3c90bd644341e3406b9dbe0fb41c281d10ae601ac939902c80d70e140e8805f00d63b742db8eca80d7470439682d103920e140e884a3030215cc23e83ed00c6400c3b08a1b08ae113c7fd8e7d1cf6401c814808f070601aa50dcf750b6e3d823b0c3ed0ae6128c0c0872d20061d842db80df006602240c0847d00c601547ed8a1b00e23f5c1e98fd49437018c02a80011fd607bc46f47619436401a251c57307da01849398fcc83a30e1416881c923820fb41cf806109461d8450e8fcd030229b47ba810988ba52aa035c24703da039402a8001255a01ac410810907ba00340e8929c94db0fb41cf8a1d0e5a286c80385f90e8e14149114a1b81be00cc0318ffb00aa07b41e98ff28ec34abc81644a380be11f40308edd1d923fc4221845703023b6c75b8ee101a60304267805f00c63b3c02a896d0dca3b8c7689483104229b21c2c2d1039211f48e083ed00be0fcc7708ef7077a0e142cd9222870b017c7f8838500c23b240c08055094612ac0718eb708ba286a255c7610955128e2518fca9fe302240478eb7089e3b6a7e5c05f070a0184764818100aa4cda77bc1c907e6470402f8ee10e5a0fb4011801507963f2c7f885051dee148c5294fcb804600541f683cb0a0a47040e4805f07e63b84396839f093e50720e4d1c107da0e7c1688065004600548008edf2042409439681c90b36127c9118505143652fa0e4c06500be3b6481290050e5a01847e5818108e6039c0318ff907da015480994a1255a1e443de883d039212ac7f8c6c30c8907262ee8ff1006e07ac0d581c8a02714d4032805f1db2409480280611f96060423980e700aa404c80fc79110b615fa809c0c100ca0054044808f1ee2407c22780a8a00b018c0328ff9048e094c12a90052026409c1b586db0ef9528606980650112023c7b88e83203d1dae3b5872aa5af0194030870f0a4140061f690010b6249ca800c3ed01a6030480052af88a649ce81787468b03216c2c051c185a215e40328061058e43fe3898520800303940f6824710ca4a343b8800100e543a60d888c6a11f0934957502f81a6030422a855909953eb681580e500ca018c87f8fad006e08a445292cf00e540ae13781ed227d408e2b983c68fc71eec3f143d3848e06ac11488c9013e0f4c3c08f4da576075a7a2c1e91f751df606880c1054909e6238805f00aa408c794808d049a21943be902b0c8a1b5448886e11e9a3d1413c8f2ea057030402f80150d1e1a440558f151d82088404f502381a20084811820f0d021a0c32250238d221a343224a138d1e408a504ca131411408e345864485ab158484742d185a20b54807c52329453fde011801507961a3c1e34fd3a1ca0fcc8744f3fa38216dc8754edf8a12528a766c4cb1ceb1a3c32243878a1204ba16acfd31cea3f4c3b28a5705aa293438e8725116e1e940a4890085ab1d9416883ed25d23f4c168838705aa39d43b283ed0a66141c7668f3f141e3b7c3224f3f80be189c52489291e2a07044a68ed38d1a1d1a766c76507da0b440328fd3070e0b5473a8a5701a60304031805f07de3b342678a531e461cac45a87691fce172449486250d2e53dc0f486d09d9b0fb4299850726be283a16ace750eca0fb402f82d50a66))) (q (ReplayFast.packedGroup 6 0x50c2471c06300be287478f42a381a6030415145f98b62133a151c72d0dca17e415148d5908613ca466c1eb22291ef613781ed2201126e431880c889753541e44391926a00fa17ac1c90e8d0b46011801508ba3b5a151ced1099d071e2258746826f040c09c409d830204e2037c03f07da034c060806500c60184168809d00de45248338143026e4d6ca7691a50b6e1324267896d0d86413c37291ab2302092c07292b50ef21f9c146835f07224d1a09bc06500de46a401f806100ca01bc83382d10286018c8a4809d006a0fb409b91a501ce071c3b8849a838f01bc168803f00c20194833814302060fb401a809d026e469407381c70b5a469c0c0847305ea16cc3de918106de0a8c3a347bd80ca018c8a4805503da091ca5d41c780de0b4401f806100ca419c0a18103038e469c0c0813905a201bc03283ed007e00d404e806120ce050c09b91a501ce018c8a4922f0eee126e96f911a85eb0184032906700c6452402a82f5232e094c16988d52531071e037806507da0b4401f8035013a01848338143026e469403191490af21d9424d8a57038e1ef419982d305ea25ca3dec0652302465c1b789bf29660d9a0e3c2d1007e0184032806f20ce050c1f68035013a04dc8d285790936018c73b9148826f0184032906701a6033c06080550b6e04dc26484cf12da3ee422186c3209e1b948d5808901be468c0399181049611ec3b8877910ca1f9c0c0828d234e0d7c9b3413781a6030400a9343119901be471803f05a202740e3806500c2247c09b814300de41cc830905111f241b43de8e8f1f091ef6030806500c6050c82b803501820154044822924fe51e483a87bd08e651ea747c0cf018200540cf80a90b6652aa47cc0cf01820db40ce413785a200fc04e81c700ca238c76680350242018474780e700e61dc43ca88f92212418408193b128d2461c7e48edd0b5a0b3c8c78181026d23e603281c7006a0484031806120ae44ec081806100ca018c82b80e7119e015476680730ee21e5476f9155049205fc432846f11f23eb4227915a9dbf0184032806320ae0db476e8fc9059e16b409b818122bd3b7606880cf1db30db4a01835c9d1f0b4404e8065123e071c031915d22124632471c09d05a20194471891f0f75238e04e80cf0182067c04e85b30e8e0274471890586da4e12471c09d05a200fc48f872d1d1e050c48688f311c6148c47d48e3a7b2242c39588af117221ac407890511c6242613f832d06d1241633986910d0e241451289089d1f019403093f520e5247e06780c1122316dc0cf41c7838e0dc41f680d100ca3b8c48882a30f7746f41fa91c8854703440608023002a156415186930d220f220e3c371038d0e4606780c10721071e98d8fc8813b0b4401f806500c6435c86081c7219e02743dd891f21691eee747823700ca1d1c22c845d0f753a3e0608015014d1eee87283f521dd02760328fa101be0184821806321820484a619087013a43840bf825325ee07ac85a409d803e033c0ae830301a20304032836b28ee431c96e806300ca43040d8824d01be02720e3c03f00ca0184821810300c6430409082d12986033c00f92b5048e1dc495e8795276243840e38fa1210e51dc0ae90c7060650ea0e3c03f05a20194030904302060484a61806321824ad43b8879527621de43f387730f76091c0f680e5006a030400a80a70152085c349828b05120cbc1b1880f00c601948608e8f1d2242d410b81ab038e19ec2a187429daf14141e34ecda056019489f81eb22250b46032805f007e3ce41688f0694db02340d8875885a3019402f80611dda040c031806500be3c840308eed019e030400f927f033a067c7a8837106da16dc0c08f311e823d3c12380e905a611cc45d929d1df22354855815c8393008c00a8571204501ae45a8724807f01ac0e4803f05a247041f68a6d2246017c7668ee094db034c06084c90e5a29b4767c5331cfb15d427fc4dd0a190b460e4806b00ca017c1688f391e6e0fbc79d42d180d607247618e7d007e0b442bc83ed00ca018439684fe9d8b019402f8f051e120fbc7834ec380ca017c7a98ec19e960fbc7ac4a1d87de3c8a465cec507de3b0213ccf2f07de3cca01fc1c900d60b4406880cf00ca018402f80550042166c50e8edd1d9e09e47a18f071dda3b642db874703023d3c46584731d863d4c044803f01c63b8c7988247095623243638217043a3d54795865f041d09e676783ed019e018402f8edf1dae3bac78281810b6e1d1c7a388cb0a563d2c76080e304f200f478a4edf80be3b7c2db8f0d0e5a3b3c1f68e758e8e15e473a4edf87de11f4767859b01a2033c02f80551cfa3b247848f5903021d1c4658ec51dc63ccc2c0c5811dbd3b8e370920a9dbf022412380e10f213b760e4806b00ca017c79c8f371e060fbc2db8f3a9db7019403186209d9f007c00a85b10ae204bc73e4ec980c2017c77583ef1ddd28261f68a089cfb017c9bb8edc9ceb1d1476485b88fa70fb4030805f1dd60fbc77787d31de128760e4806b07da0194031805f1e423c7478f83ef1e463c943e9c5b10e5a39d20e4c3ed00ca018c0e48a1d07ea1f4c8a48ff922ba45843968e7d1ceb3b243a347d38fa639d47678ed18b621d1a767ce7503920fb40328ecf1da253748784ed180ca53745368fe29d9f072403583ed00ca53b489090d69d9b) (q (ReplayFast.packedGroup 6 0x16fc32c4a619ce619ec7344a5d94ba19d433b8a6094bb297433d8a769e2b039c7ec4927a0fe249a785c37f1f353c2607494329dab060491848c381ce230a73dc0f91da91eee24c87ba8b030cac2c042818d0e0a0201ec03d1cf529b602d8a6c942b05f450a4a258cee28924b8c56f12e13c1e07e946a9df30974a3a4ef78d164c520fec24f03f922f623b88bc916701744594e75836a39d24b6c19112d93bc612f92da896f15cc25b495f8cea257a30dc2690c353bbe08b93b2942f1a2450b48a581be2292776c68327f5153e0c8854e84f3183413c4eeb83224eda773c04d26893b8e33192469dbf09848f94edd8bfa232a766c49504ca036a764c26f06ed3b1631485150c393b0e1a6874c9d8322543664e8f838219fca144e7784b6079273ac2df03c5284e33d85e09413172c34185ee928b515c335491f8da6516439548e381ca232a46fc36d28a9235615a831e919b03c405648cba7863ed2429c1b110a523262c99420905b0caca1547d38fa620b433d8e02905b38343e9c6750cee38123e3cc3f0cfa38d23ddc3f30f751ef607a82a48f270e945c7478d8f1a1b322a7c11d0a9d03ae07593bc8c77137c2aa45eb8322507a2d1c0e308ea23222c0c56324dd15662ea803089a3183c7c5444d81e64e2a1c8c117257d0bd634285d7086619a2151c0f903390a06105823a84f31c3c93b81d184b607820e3c04f014d02ae38e85bd14a21c92037c5fd050100fe030805f015601bc06780c1007e071c0cf8ee6838f01841f680d30182008c00a83f304f213240e381d120ed09e61f883f30546033c060806104f2018448f845320810a8e1f6806101a6030415184cf123e4d1c82442a387e6018406780c104f3067c822403f815601bc1f6803f04f20fc42d885b700c21d1c817904084f300fc055839100de3b441f6902f0fa500fe055839100de0fb40e3803f290a1cb4226806f01560bd40e341c985660b2a01fc3ed00de02ac0e38061072200fc01a83f320ee1cb4030806320b20724011801520a607ac0d5900320c6039412387470ab217ac1e4863b08be17dc7c381d70f8e39ea0e3c0611d920fc41f99070815701bc03281c701560fc41f9827909a23f4c2d68f3f03020a8a268c39100de02ac1f883f3038e09e48e1872d007e050c2684279923e00fc055806f07e2071c1c8812107da034c0608279099239f4299872d21d915fe2ba850c84f300fc0558143119e01bc1f881c707220fb42d582788547166c01f80ab028601bc1f8810308fa0274291879f0a5623ec42d890d0afe2354395427980c6015487590bf21da060423e82a300024332055c1c7007e0e4403783ed00be1e4c3de80ab093216dc2d585b10b4502ae02f806f038e00fc1c887bd1d8a16b40558f4907de3d5a055c03f00de0e440e3882d0f7a3b142d9874700de11f40c0803f038e3b144718ec307221ef4291859b0f26034402f80551dc609e40558581119502ae76183ed0182017c00a80ab0d2208d43468a090c763d1c7948f150bee03a404682d0905b1ef476285b31d861e4c1f68a130e8d168e7858e750b451ef609083ed01a6033c06087930a6613742868575033e1324762479380be1cb476084990b45112e34791ea825304e43cb87930251071e1c8844b0e5a071c1cf803f07da01940318023002a39dc3de8945121a23341e585c90c4e189446f890b0e561a5c45a882d0ed20fe436881ed03de42b2466c523007e0e440e3844b0f7a251439684d08f7b39dc1c8844b0e5a071c1f6803f123e3b340a187bd0a46134674784d122cd1ef60688023002a0f2c31388df24161ef446691009d9b0e44225891f1cee1cb40e3839f01a20194031805f07f23c8c78b882d116a53742d692d70c4a4b6c3958f3303d224da73bc39108961cb41f68e770a6614143a385590bd618ea73bc52307da39da75cc56109aa13ca747c9010ace16924a2c72d07da034c060805f02863c248178ed10a66133c28293468897071c01f844b0286168e02f8f59123e3c32225c44b0a4e112c0e3839f00ca018447d852b12021d942b285790a42134c279884309fb217c2d2444b87da0e7c0118015121a13f41e5853311f625140e4844a89fb071c032806109fa148c4809167116e218c2d185790a412356457856109aa23524a2c71d20fa241a225c725115e210c03280610b1641f429089b109a623f42b084f285a306ac7a241c780de0fcc1f6805f038e112ca6e8eb905a252ac06080150151112e0e3806f07e60fb41c8805f0392112c4a28e8f1d8d25163968747089b15642f5864488970fb40e483f300460054887844b00be0fcc75c845f05eb0fb417a43d38f82075a0e3c06f007e0e4401d81c7089a148c28283ed128a3f241b887470ab24fa476683d31daf1cb432243d381c60fcc031805f00aa0f4a766c0e307e6018c02f80550bd60f4e7928f3507a63c624a2c50507e60fb40118015221e1cb476683c90bd62512766c09909320fb492184670ab20fcc7f3910e889b0fb4226806f072244340e3494587da026402f910f20063bec1208f0104522512226c0d300460054226913d07910f4e0d5824703d239ec1e98781026a4e4a0e3c3ed07e63fdc01180991d9a00540e383c69d9b0fb47fb8023002a0f1c24c80cf01824874299819f0e5a443a73bcff705e92876a2485a492db15440af48f9859e) (ReplayFast.packedGroup 6 0x14841f18532a9df20d421254ed8e2a15662e98558a34f469c01854eb8e3e5352a6ec3b10a1953562df86772241534625185e2a8cb19dca3254898c5e5222a66c4e728711d863b084f4a9871ab452386e926b21b9a251c86f0945125e35e8496a97f527c39554bb8b2e1d2a10fc301058d086e33f8719043622144549013112a21d4366821928f1086e10d889510d62204a5c821f28f147be8f7872aa9671a5c32a54ab89861bb2a52c67f0cee30fa8f7d1ef29714fa642193e8a9430c049155497874a36ba8eac8730f9e4752a44c3e30c451e3633b82850f1a52e2a42c87310d6203c44a83611dca1b32a3dc86d28cd3fc613b8bac9e533fc4a3c4c5585f641ca113c2850d99086e2df86cd0436089c794947898a7314c33a86790cee3152a3cc5bf0ca951d6a44918ea8d71cc49138a18a8d31f7c43954618aca157c6d95459865a09fc8ee9457a8220d82a2ac27f212f51744428333212d40de24f90369f0f266c7c354498a361892a23c8a70b7e5332a1fc5c30e421a64a1dc1cf0c0550ce3a68fad892a1d3a216c595085a155a25dc48f1f5912b625684baa8570d543a6826527d9415e287874a9c07415c701541d8e32404aa0dc2691481446e398867922353c6e38b8f1aa8231da4405540b81ae1322762c5c91d894fee34b9318923f0a1448f4851a9622142367c27f065a1b3c77291faa7eb201c96553f38e5a48aa9f8d3e505a94faea2c86d2a7d313d49f2c12105951b3e13f832d0d9d430619690c10e854f8613d86cca7bf139c38a53d9856a0bfc16353d584fe22629dec2fb24d9456642685409e4b45642088f24913b218c44e53b78af23f7a9d9c57926ce194a9d8c27f0d994e4e1cf90aa9127200c449537784fe09ec5c251c78696471a9b5c48d08754cde2e49336a6cf1a5c3a553478c3a4d1613481de8eab1d5440983aaa68717242f8533787c6187298dc5790e9d409e3449026a63315e43a553158d1217d297bc579148d4b7e2bc8fb4a5b7135444852d5803600bc1e352d38b921c5295ad3df0e491f1e3e386750cf23102957d4f924e132de38f871d196d4a6613d822aa4e709dc1b0526f8122025c05f80cd294923d601f88f4a4cf159427c525385820c72928c25305a6050c0729318a21b123488652478b861a6432a43218126025419042c185820b0c0185243811e511a8e3c321012a471a918c0d9018e0a82911c34b06e9401e45c93e488d3401c23451f388d203c426751cb84b2083a8e3c34b24a20c848e2c2650e99470618e8ee30e2946fe1c6843a986730cc33c8675186946f68de8e4f0cf231228dec6750cfa311a62fcc5f0cf219d463151bb9c1e19e461b4f8f8b9e17247c74c4f8cea19e462749698d1e25a28dcc2bb06a60c7a891c2bb06a60c72733c73322453836442880706d1317e739867d18c130ce706867d1865314e62f867d0cf6314a62fce670cfe317a8d5c56702dd3c5e2b38f16a35318b4358862304b61ba28d3c5d50e29468e07780a6a33f159c2b18e3ea33b22c4938519780e205228c7c323063e098c107518d8d164d828c4c5671b1d461e34485c90c4e17b28bcca471b9d443e33b910e9bff159c6ff4df98ace37e28bac5671ac5459e13b91faa2c3387461d8e8f1759419e3449066a2bf1a349f5515d8ac6159c70947678ece1c928adc26f0dd5455e33b94611431455633f88849f4f0e947d38a18a27b0e945128fa79f4e21c289dc15f064544d63909252a257173c2f95129874a13ca892c86d1011448e26a90aaa24307048f8511b865a230288ac0ed014d443e33c8c0ea21b123c3a5502ba05621c2884c2fd05dd440640188aca1df16f438e91f0a1d71c843b150e5915e49c2870c5f50bde0f049f850cda5aa1bba860c80f259542fe07c936b053942ae38d9496a0eb02640ba50738c5a1cba838c84b0f4e0522837c4b90c5e1b9a836c4b924cd05c60b8821d06c9419e31986e6a0c7052c2aa50578cee415a830c26f09321bba82cc48f01b5380e701867f1865415e33c8c2ea0a715a42b38deaa0a309bc11d504f83d20d82822c7b9101e0cbc191831d02960ccc0b88365013209bc11e50438cee381a817c0f1015140ae42484f8a0530ccc3a850278b92189c2f7502389da056c2aa50218132090280ec3530e9d406ea0584f8a0330e4c245843aa02b00fc4f550138e6216fc33b900fa44e178a535c7310b7e19dc53550078882120c2355005a7e6167a801c3351e71281601f8a04936f00fc4db49f9807e27e2800c2590429126e24d83689ff719ec78d44bb8976036a7fcc4e700613fde96987249fe719dc9ea4ff190ea224a7f5c39b08813f9e51686ea9fb31cc42e1871d29f93f4e2e486249f9b21244384fcb837617ba7e1c84d02a2271a4afc71d27c2257a4b4c3b712d13efe0c6811702bd3ee607d84ce9f6b0d2c3a74fad913611027d0c5bd0cf653427cdc49f14393e1e44a86ca9f0b1cb47814f5781fa0a927aac03105863d4627487149e9f13a409e85209e9303a4975485d909a21727a3c1250e513d1669b94671a653d0e01080d104293d06431880f0b4a1b241b44f3992a6478a799c3c10be53cc625c8635076e106a797c18501b53cae3f991da9e5350442f14f238cea39aa790c2650dd9278e01f89e28cb31c6432c4f1f84ca1ba278bc5a5283605ba53bc1b304c2085232cc7310cee))))) (q (q (q (ReplayFast.packedGroup 6 0x2374526871d0e4a22e440788b510f626fc055806300c2294c34b86ab149e170c30191992172267419382b310aa0bda529c0ab0d1a2374526871d0e461c9445c880f137e018c374826f123e0c04a8c491fa1721d344ce83332b25240634682970dd12376055803f13d618bc533428780ca018c03086210e220bda055d13f123e019403180ab14ae1d942bc92d70c4102ae8ca8973007e27ac89f8a53202a292433d80ab0d2e019402f871f0e4a22d43b486cd0d96126420d839f1202518c14388dca32b294c80a8a4901561a5c0318061235e0acc52b919505e544fe80a8a49123e02ac34b8a53007e27ac3188a57227e561c4b9519585f255f44df513f94a6247c01f89eb0c62295c80a8a490cf602ac34b871f0e4a22bc45a886b0ed21b344808287232a237613781e9227d0a1e52980ab0d2e19ec38f8725116a1da436586cd050e00fc48f85f711ba11c4952837d24120f5a952c275050e1c7c39288ad0fd222bc435867b28c617840df81c303d21c242e092a505b54656a7886b7149d405648f91950c5640528cad07d123f247c8a1ca57007e14b44f5491f94a6293405580d301a21b0434b871d007e1c944f588b50ed2247c4df82850d9a19cc33d8a0f14920edc51bc5cb0be5247e05580d301a21b04526871d0e4a22d443d8697115e40d48cc86030b7a292434188ad0fd225cc38482d70b8a1c1c3038805007e191c19987470aba1d3c2bc8593146e14fc23b83d5103e20bc21240aba28602ac48f8a4d0e3a1c9445687e91d8625cc8cc8a3b05ae0aac4ce834b0e993f262a4874686271a1c189491f94a600fc4f5806300ca188c3158a490cf602ac02f86251d8616ec38889730e9a1c7c199834b0e4a47c44ce88ad05561fa416382d706da0dac0f481eb1e0102ae031806501563f4c524862314a600fc4f5863114ae565cac489728157294c4df80c101a20a9452680ab123e295c38e8725116a22e43b4880f1f9102ae055914394ae247e98c87648157293452980c101a20a9403189bf050a450c34c8a4f14a626fc526803f13d6030406882a5050a247c0558a490b961a0c20785f29f930a1403291951f92433a8cac5fd0d9a1cfc1b4491f80ca018c8ca91910bfa4502055c72300ca017c2ee867b015618f448f9599873e126420d55978182034415282cf0e46018c02f959586023c4aac4c06500c60184ac486250e220bdc199872b117242e4761880f133a26fc1429593864e0d82ac4c6972b0f55f44df903585f240d2abec67b0e560a14a2d555d865e46aa78ac4711e293c261258f08aab71a04aad550f8cee543a216c56f085951e633b9478a2bb15a48ae53ff8d263cca50cc6771431038634793fe807b038401e49718d0a25c2783c4031e0d52462b5955ca6e31a44ab341d380b6074a952c05926e128463988a10a4ab1c6492a446583264a92231c4650e8a118a954c5fd29064aa40ed523f87ea00e403a51558e324552655c71929212b0e14a828f01b525f62c585b8895f2b0c257858b12f926062b5957c92fb561c2dc46f780a248fc09744bf8dee1d2a257ccab097a12fc2578573093226044be93852afe14ac6448cdd0e5622d43b49588ab230124040558f8d7e1d329f5d3eb0e49563614291faab17291c35687ef0c4e4d6437454c3a9861fbaac4ccdb23ba48445f443c780a20f1aac3c5731955330607d92c0958733042d6874f15860ccc6449585865e196a561c5ad15861d3a660c52b19b932e6196827f06c9269e35989a695870d2c63a897d1302066cabf858d158606643a5848f0b664ea42ab8cc124ba148c65c525d8ac6135409284f524ba1602ac1c3732b03097ca37557f86a20d3c06d557d8b1216e2abdce0f0cea3842abcc241047e0a3c10a55778096020aabac66b2ae73b7c3125571827a0bcaab7c33506c155b62e683b50bd9399e2b08e66aad7368c2b28da6aad3120c26455678b9e17ba7e5cfcb042955960c28164aac7139c1ce5561847e09041488214a8730acca1c555f83f208aaaaec585284145be8b78f0289c30ed4270850caab71aa43355559832a0c7aaabc5650b49555605f80cb0539554e12c8210aaa3139438a554d81b25532aa7c2590419502e061940aa51f0354947554d818e0a72aa5c2b5059155265d681cf1c3d551e14b8240aa8b098c10a55438ca207faaa0c399087154fe38785f2aa7b0cb4939553b84ce0782a9cc2b30e2954de9cc8f8b0dd954d637795350dd10af615e8714a5a354cc38a50cd8dde4334968551f806a01d27e8c38b2a653c4ea8f8f131fa243f2a99c2b7057200c215ec2bd2a65549e28987149fb31c5c7ec551faa4e547aa9ac489099154ce15f8030aa63121c264552f807e246aa96c26903c1000602d8000aa570b3416582b3060154a64b182cb056e00c2a93c1ef03d23c72a92c335064e3ce2a91cf3d230a07b48a855218e260bbaa8fd1391fa23cb2a8ec13f0a41546e08981150e29546649489730f062932755ceab281d545e12f82a4a6bb0d1c9ae5515888e1d1aa89c4d50ac24562a88c03f1281543e2df8652aa1b0d2c18e5507aa0e1b32a85cee506c1542638c8ffaaa0f1a5c94b488f8382223aa82c58b148d52e6a4294b8aa070d2c9c2478d83821e328acd1591151540617f8374a9ff0e946d854fd86aa53ee35a874ca38b0d548e2831ca9f312fc25780daa9ef) (q (ReplayFast.packedGroup 6 0x52e40358b1f0d6e4efc2e8866b223a2c74af8871907a62b943a587470e9a15241a58b1315a6297c809c7332a310f4e38f81f70e4a22bc3f991db24562b4a035d22b00d605ce9c88abe80d7404c5558ad32c02447458e85bf0e62191c2348b21297257c438c85f700d621bc50c85e3008a0b1c16682b702420f4c57287472af2157404c804d0e864d5c3dc817302a215b458943d385561c7c19a8725115e22b445c87f311461fa440791db2b6a0e04527956f048a06c4086828507a501ae38f806aac0348ac1958ad2abef0d2c1b950138662447458e87192c0257dc80956018aba52e43a345eba79217ac2a954b9a9722c0c3498aab0d0a2c7c2348b212be2447458e890301562a5c0e0827b29e221cc3ef955f15a650acb008331290a2b92b00d22306963ed4919946f06e5557e194955eabff06e410754b996061a4c5558685163e11a459095f1223a2c74aff8b2305fe2a5c572937703820cb4a5c55ffa23a2c745818685163e16fc3498aab2be257dca6855958e2a189493bd2772b2957f639a95fb8656539aafac6b70c394cfe00d933eab2b099c17481dea32b01340574469920602acaca95f5073e46542e885d50ba61c3c523911d163a240c055862f15ee0e945818b0b0d1615d42bf859308d201340958030abeb46542e88b1f223a2c7450c886f116a57d43958b22abf3099c1718a40abeb02ac48195f4abef070454b5195920602ac8ca8b232beb18b4acad595298546568ca95958d162c0a8cad11d163a1ab4aca8aab152e578c58f8ef7148e4654ad895f38a2a18928cac7ef1dee098caca86ad148e0d4caba91950419578e0e084a329e1565658180ab12061a34a618a970c5a18bc3f78a47032a1ab4af18b1f0e6257cc51686eb0982036c042957f04ce0d64aca55f38d1a1fbc19986ad148e57c488e8b1d0e32121c2ca86eb22be2c4c1378ae5065e158c8fd55e38d1a578aaf8d11d163a240c05586730cfe19dc33d8aab16062c7c59085d12bc71adcaea8ef7148e1fbc2178195288628b492f511d9606578c347911cabdf4b14af6c2b7058d57ae14f95e98d224472af3c6910bdd5796079819e9d8b3b143a555e38c5218acaf1900d160555be15982b5157e2b4c193956eabc71a3c581558b8d5a189c344958b0dcd57861a68a0d1d860dd41b99581892a5602aefc6b70e9557762cc874eaab3125424693bea2070644aac50478d6e187a805c4e52a8127ae0e789ea8fc71f8c8058f188fc71f8c0f681eb222d1f8e88181ef22810a260bc817d208d07160728245035a00dc10c81ef05121f8c0e255db8e5a103c97455bbab7607bc95155d98e964d643a64f9386fe10947c983aaaab71744aad55d78d1e17d29cec4bd2739575635493be9dbb11fc76e55d381be01da7d6cfad0d8157461328214ab9f1c840e78a4e8edf476c19a876eab9b55fc3a755cb8e3615a44424f9fa10a059c7cf55c9803a0202ae3c167211957160a89512ab8719444fd493b9276036a7d7c1ed1f5d56ee01b95ba827349dc0f04107820e04e2ae0c1b9041956fe0c783192751409681683f3204956f60dc9244a5474a8c14455bb83de01caadcc03300e956de33e867b184146fe24191be879300641e455b585560c3293dc19102b93c26125927b1e114a860d6821925410f2601683c8a4fb0234122821924f9484e0259212a74303dc9d055b38b9218a42f755b1836609840ef55af81e60692ad6c01901014dae0058011118d475e20791d69f0f0e349b54a6d8d063e1a16dc05900b60b6a1e9ca6d07a5566e346823a8ebf0b6cacd80590ebd56ae2b585890aa956a613481e4ab4f15b446455a58ace234aad1c5692b43049427c559f8a22106aaceceef0a41566e16b82db02fe04e2830c84b1086203c42f836920c21692838d07109f1565e3a585932b27123421c55898ba2187aac3c2f924d954662b1949f8656221292dc2f92721295e43f8a568a83496c2a05463910a234c40385791fbf3f7c1b154478e32511a952c73506562872471c24711c548268f5819ea38703a49875199904e004a8cac51b03711e2e02b878aa287498c21d513fa4ee078a487c095012208e448751218c264e22334c09504c2036a108c47707060f520ddc211041a06ec334496d822e25b280ac18102753e1e2e5866a9e631aac3744ef78d5619aa31dc56d0c75294e24f867b1f0d2936072807694930db43a74a0f8ba20c4a085c10b020613d24f5c2ab05ad26fe1f891c2933b1594802497380ca01844a6c4e50b261482494c1431e19247e2b494e6815724a4055914291bb527c39240ab91ba293438e87230156294c77b89bf0e4a22b43f4894d04de1b6c48f89732332293ca50899c923f1c7439288b9101e247a4a6c0ab129a292434686eb007e27ac50780aa949f0aac19a82d6949300fc4f580ab14a618d4524894d11ba293438e8725115e1a5c3468f310d56293a77bc0ab14a63bdc34b894d052e1a3446e8a4d007e27ac31a8a490e3a1aac52793dd1e63220452bca5728f13bde4a680ab007e27ac8af8a0f8972283a52bc1f70475253646e8a4d007e27ac0558a530c6a29242de871d129a19fc8904a5391ba293438e93dd007e27ac0558a531dee0a5c52b4ef7815621ac01f89eb11ba2934032805f129a3a3c5248f31141d294e055803f13d603440608a53053a295e77b8a0e94a7) (ReplayFast.packedGroup 6 0x3d8ab2cc0e904aa07b4b2bc3f31db946fe22191bea85f110c7b746a1848e016c463878f256606a40d88859042e3d9c350942f248a191c18a918e902311c4b2b8811106e470ab2bc24b0d8e11c4352565583de3d8ab29cf61264e045c7af817d2ca3145c7bb564f8bfa0df423f83dcac9b16b429045ff8c561a442ff43ff87fe1342b25c0db134e4e5424386eaac8f1cc4b234df3960a37cc6f6925d1a1959260fc94468c0b49c48808604a09b144438a46058b7a18127c1c24925d53dfe7bf822104323e0a7bfcf7f043a4132b23c7330e6a34aab22c6250c81590e00e83eaac8316349ca563fa91a08faa22c25128894c1e1979306ab131aa4ac4511fa23e45440f58f3cac7b39dcad8955aac770c8c0c7831c8b6b16d48f44faf9f6e3ebc76356398322152c0b05637a7421f8ab1ac0f108b254c2871d04921c6430ab19c711058a0adc15c839d00a600c2b18c3f121d93b868048ee103da3ff2b17c11b02b958b607b9590ac5719fc8fd562985fe353224dc49b0b3d589e1f983ef1e9502060258080ac4b03d404251ef8d02426c35591ef0e961b9c2bc85ab0ec952de19382ab066a52dab11c7350e6226aa92cc8c10f6e05ba848c4d5139d28e68f1925923b5282e3449424929f28e483f85690ace282c4a78a269473159c2b19091129e28e2b10c22529cd587e2bc8a0cac3b024404a87fca0df1a2c83754d7819603241ae87ee9fdf088410e8fee94d71c64535516b83f21a648b54eff812e025477f545d8e22187299dc67d28b941e695c91da9fab024404a94d69f2f3e5c83c81671fa9421e76886ee9f33159c19587351c19053e0a6814f25213c460b38f989d7f3c9c1114ebda10e3f8a75dcebd1e223aec10c8ebe9e2308741108f10a60f159c50e48b38a120f2a211c38308ee14ec459881f105e108a793c09501264cea787c8b3260e285275ecebd1e1e08a479355f58ba257d2870c68f21c117b634785ecac37159c2b48d18a79300b427593c924f6154ab0cc5671add345e2b185691a2d585e2b185671a4935ee2b385631af5585604a80972699584e10582812c2308fcb07c0ef01515836398867529cd582e2c9874aac131c5c44c56078662159c44256058cf61b32b01cf8d010d5806081809cabe306ac0f581d8ab8b1db443e5583a6160842abed2c724e1136e26d8012aaeb0654a214813903a204a22bc457278d52e60bf8136a47f039c91f546b8cee51aaa59c5972729527e2e3875ea8d31fa4454543b89861bba784c0e91e1150ce30f862507c6191295ac6870ba219aa939c721287547be34086ab23de1b9a833c6330d12419c8f7d5d90dd1466ead48e770dd1450e17d9422a0d7454483582d3233544762e186992569414617f8b1c9f87062c7da4b1d869650cc3a78b1d0e990c6e18d8eeb23812c76ac1922295571744234c6b70cd50ba6193833523b60d840fb905083eb0cd4481406ba23a2c7417486b7163e1cc434b81f508d22c8454b806b297257c438c87470aba0bfc57282850d9a2254197888485d311a4590911d163a2a5ca5c95f10e9a1d2c19982e91556070413d8fc306962b941969273100e1d1c2ae8caa9f872a5c55581c115a63f0c58f955f28d253c27e1c5d12aea19ac7d3c51b2b790ba63a6833308d22c8488e8b1d152e52e4af8871905d22b9414287470aba240c5698a0f163e1cc4591c32f23f5240e39a84a3864e47ea174c4a303eb0ba455f84691642447458e8a9700d652e4af887190bee2c8c180871f23c607d43a388af116a2aac2ae89030e9a0d2c5698b138e6a527a481c76908d22c84a5c95f1223a2c7434b86b70d9a2c7c3e6c26f14ad12ee2dd94b283eb09ec0e091e329aa22bc43581f489470bfc03542e9952e11a4590806b223a2c7417c8ae505f62c8ca9589030156128c58582e90d2e55f2251c2b31486258c096855885d3128c035911d163a2a5c17482f915ca070455594b92be21c6425d8b1f144a2bdc58183e30f9a13942c9856f11921d4c1c885208f9b11a4590911d163a1c64af894b9152e0ba40e08aab00d60bec17c8ae509762c7c3988b2316261584280c32f1ff512ee15985d10cd6082c9df955115a610745898735064e15847e188a8894701ac17d84a316450ba688e8b1d152e01acaf882fb05f22c8c57291ef08d22c84142911d163a57c42fb84a303eb179c2f186fb0e4a22d43e6876903ea07c436686d301ce48fc12a84750ee2204435341738c4a143c7e482e90e2901aea5c874700d615d4581406ba23a2c74af8806b16461cbc3188af70976182435b8b1f29721d1c28082b50e261574307817316163e9c26a8b130b2628be2ad93b90a4114062ae87150592134c2808fa7161512ee517874b2be61d343a583d30566143c38a43d384ce077c0da82c682e752e420e83d309761d2c28a81730ba219acad8862482e7107425d874b0a2a1d341e9910d297205cc7e486250ba6450c7f5556f838253c27e4c267148112ee0358b230e5e18c457b94b9223a2c7434b86b7163e543c441886d144a2c2c9b08b0287a701ac591872f05660f4c35b86092aa212ea1e9c0ab12065784572910d29721d343a5835315a60c9c1e9817328723f24220417387321534220406b80d605ca2a4d51b00610f4e39a85d105661c54a5c86b7277e57c488e8b1d0e321d2c2bc854d1626290cae28b0a80d7))) (q (ReplayFast.packedGroup 6 0x3adcb5b82cf036a3dac30a8f6906d60d7416088ab1eea3b5c8748f67286213a408f461582323d74b578f6b05a63db430a86a186da3d8230ac1e70d42185405a96b50bee102475b81191eba5abc1698f6d2d6e0b3c0168019003e009401581b52d651a8605a96a72d6a079c2fb84091d6e07b48748f6702323d74b5782d31eda5adc1678f7b1ef23d3435087e501160d7cb2e4f4d83ce182c7bd802d0032007c012802b0d861b1c7ba840309d23d54ade8215252e1a1c3a384c7088a4efa3f2d6a70d420a340048f4d0fc95ade12e82631ed23d9cb5381ed21d15a26b4481e68813102400c8082ad6b079cb5782cf02323d740168019003e009401581b52d2a3dac7b08f7b0c3618547b282d31eda09ac1b696b39eaa0d72b55cf6d28863d9a46fc1191eba007c01281b526b203f47b692fb05a63d920f3c02d03ce5aac1f541e7ad5e0b3c08c8f5d0056036406381e71eca0b4c7b68f6b11be3d82b57c1191eba02d408096af08da124424584851eee3dcc7ba8181011e3b5c94e56afad5e24467ba81b51ec2514448856afad263b5c01696ab07d617dc27481191eba02d4080818108e64a7404587c51ebe3d9408d8a14a24344847bc400383da293400181d4a23359fc06d47af84b600acb4547aba53a0cfe16781e283fb1ebc3e187d70f564aec0d882d303fa075413b833e85a35a9c2fe82d080df4464037568387da5a0ab52d2151dba3ada08cc11905951556220843b0ade1552b51c6610e295a6600f8025036a037476b80db09123dd2b3ec31f0429285630c87148c2f18347bc40b5816a090c01581df016a185c7bd82572d31012e1f9804b1d6d185e05a8243005659f205bc6170e2902d600f80251eca094c1238f6d1ed202d477c8f60816b3d9412a8f7b091e3dcc2498f71070612547bb824d1ece094c7b680b7016a090c080802b0d72085418183191ec63d7c0d58a150f561d6c01b96a4ad3f198c38a569b891e1984a3f42e58306594c1728f6cad2311d423f847b1eea3dc47b9809711550b8623a82572559045e7b681831eee3d8407c8f6d02fe3d740bd8f5f022e3d840da965306e20b840d2831d0b0a0592526c1ed1499482e9058f60a583097c96055c98ca21a9aaa1c2512a854c7e2fb931f1eca096c73b82a5054258fc348863d05fa3daa98fc5fd1de33dec7b58ef11ec1205e3a48f6c864b4a1442941b5ad4606d498f8f752d3e3dc406b83f51ede3de49c4860f064906d698f8f75036a11cc7bb969f0f0f14547b841b59ec24c7c7ba8ed7102e06d47b28177089a06140c48eb71ebe3db404582530f0e07b47b596911ed23de47788f7a9daf039cb5248178bee5a7c7b888171d6e1024b4f8f7101ae030cae483ea902f17dcb4f8f71263e3dd40da8f6500b605dc06b969b2d5e0faca09837b07163dcc7b7808f00724ab497588170d860eac7b58f790bba3b5ab4dc1b51eca094cb4d56b1a7123de2b57d69f1ee25aae2028f78ad3f5aacb4f56ad87de4d52b55d6ab1ec15a8eb518eb6ad574c7c7ba8471036a3d94226818503123adc7af8f6d01ce22eab4dd69b1ed94c7e7bc80d701865a447bd8415263e3d823b7c3270edd5aa60dc8214ad4f0394b52cf61089a3adab4dc1891ec15a66b2f8f6ca6a7184c0f041b5836a0c96b488f7a836b5a6c0d98f67036a5a647b0818503123d7c1928f6d060e4d4c7b38f631ed208e410c8b36ad335a8c75b96912d323deab51c0c327163de2b50c4191ef15a7e7ae81871ec15a761b88f60ad370354b3ed67d03c14d4e9a98f78ad333d8c0f78f7926a63da2b4bc5191ee15a5623f84811ee25a4e28a8f76ad233d840c4818b214d5a3e20a931ca6a7035c06180d50db618449b786c1291a4d4a005c00b1ece0f742fb948cad1b56c40468f66ad170b3c0ef56898c263de2b43d67f1ed111be237837f084959961ca83ea9deb17dc77a8f7504c23d9c12d8f6904d23dec02c824301b20314a43967710b2208435286a70d8619447bc8f730c263dc41ed83dd07da0df4a1784ca9deb09847b3808d04b63da41348f7b00b2090c07484750d8e3bd2a7acf7b0d8e11d407485f7048614647ae805902fe07747b282611ece53d4a4341dd82fe016416987c5255a4a7495d800d03b91f1600380090f8948de36380e90486099c1318f651ece596c7b1908f246e59924e8c08d05a30b447b1479b8486096c12e8f651eda06c416981dd0f362742b42c6c71e915a0e4628f7885db3d741768f6cad031d247bb5287a50e01dab3fc0f91ec156ee0da81b720994bbe0a08f5ca59b091410c95bb25de4b329ddc18102fa3d747af93bb1ec14766b2f91d92cfb18447bc567b8a3e3dda204c4091ef159e602f80f501b516ae1f985ab1ee959de046824f255959d62018f7880970fbc7b7804b07da020ab39c44d1ec159c690a8f6901d207bc01b80770ee22074b388f652cb259cab38d2151ed203a40f7803700ee1de43f38771103a59c42fb828b2ce73dec24782111ee50a2e7b481ef01d2092c363948d051608647b35671a5da3dcc24788111ef559be07994511d6e48540f780372ccd59b61b58f6aa417482c7b5566b83120a8ab34c3711ed5599e0738076889b11347bc521587e60fbc75b92151edd599610c81e90515598e1738f6a90230fcc40856618e260b2ab2fc2e31ed543a604690e8acbb50c47af565b83d2) (q (ReplayFast.packedGroup 6 0x74607d86d909125a3a0b2c38b07fd056e07e87470d260a8209dd6691ec1046e3098119ab760782080c687048102d60b28f5e80f703f4960406f85be3daa005c02d00f63dc40378f5f02360474005846d08fe11f423b8f7b1eee3dcc2a896a30881002e00f8025036a002c7bb810102763dec24a80db03fa3d8403d8f71242a04ec7bd800b1eee09842268eb702323d7405a8059020207440ad82d12679098609d8f7b04c23d940058f77003e00947b0844d2b023adc0f68f6882773d8409d82611eca113415ec7e51d6d04ee080800b1eee007c0378f5f02763da498b8f7500f63dc41308f6503a202d47b0844d2d4904ee03d8f7104c23d940058f770202007c0128f61089a4c4475b96591ee904061308f6500f63dc408c8f5d016a0af4080833f1ef617f40ee8f6d04ba098c7b48f672cb648dc8478f750f92209ca41964f1ee647fc7b7410181b209847b2800b1eee01ec7b881191eba04040588ed72d4e3dd47b488df04be096409d8f7b1ece1e742fe8324867f09847b281191eba02d4080826b04ca3db47b3817f05a64c3215ec2611eca002c7bb806f1ebe04647ae80b5020215447b9808f057a0cfc7bd826b1eda05fc979433f857a01bc7af800b1eee15447b9853504c23d9403d8f7102323d7405a85fd03ba10a47b6865104c63d9a15ec0d900163ddc08c8f5d020202c476b96a71eea3da446f825f04b204ec7bd8f670f2e20bc19f4261857a098412d8f692d4e04647ae82671eda05fc77a433f80de3d7c03d8f710a6a154445e8f7284c30af412d8f692d4e04647ae82671eda05fc1308f67011a02d4080802b0f550b460bf8816857b01bc7af811d005a006400f80250056077c0f086170579079e2cd84a683a3007c01281b501ba3b5c06d84871ee9002e01581d11eca002c133968b03a23d94005826702323d740c0806f1ebe047408d80b50202079c94e808d011e3d9c7b9831914ee199c38a41e78056079c2fb81e080173db403d8f71020204647ae82d1202a1e7c413879903a23d940c08059016a0cfc94e967700150cfe0378f5f023a5a9c7b4825b027217dc0f342d183a23d943d78f692d4e0b3c08c8f5d030200ac0f18ef503bd074698c81d11ed204647ae8181016a04040da825f2d32056c94e82d31ec23db41b782a282b701bc7af802d005602340478f6702b63dca0e8c01903a23adcb50808282af17f4b2d815683a35a9c08c8f5d030201ec7b8806f1ebe02d4016802b03da055c2fe8f7b1ef20744046808f1ece3dcc132815b891e199410a815b0881074608c8f5d016a06047b58101253a0b3c1698f611eda0db49534157a79e4dac1ee406f82ae01bc7bd801f004a06d412f9699223201bc7bd81191eba05e4045807b1ee2016405a846d091e12243c88f731eea209c0e8415780de3dec08c8f5d02f2022c03d8f7100b202d47b496a7067e1e444138157091e12247b98f7503a30e0c02583d482af3da4b5381191eba05e405a808b00b20cfc3c8885b0f124ac40e88f6505a23dac1698f6d059e055c0378f7b0e923ddc2048f6703a23d940d881191eba05e405a802d036a160c29a853b1ee61104323820106061a841ae440982323d740378f7b1ed20b440e88f6505a63db43a48f772d4e05e405a808b00b20cfc3c8885b005a160c29a853b1ee61994220433f82323d740e88f6505a20b4c7b6806f1ef601ec7b8847d2d010b467b4815700f63dc400f8025036a0b447b496a708110b46236847101b607f6a288f6082af5a9c0378f7b03a23d9408c8f5d02f201ec7b880b5020200b406c826b04ca3db47b382d3060e07f4204815708ee14d47b986bb088101be0e88f6502323d740bc808b00f63dc423f806f05a23da2037c06f00f63dc40e88f650bfa04647ae82590f363d9a037c07b1ee207447b285fd02323d74080801f004a06d419f806f01ba3b5cb5381e701b63dd47b482d3090e120c7b68f6b1eee3dcc1b593391e1d01be03d8f7108fe07447b285fd02323d740bc808b00b202d43c78791250a209c3068f692cb601ba306c1191eba07447b2860d1ed60b4c7b6807b1ee211fc0bc80b5011601643c888270f1e21643c487a9067e17f4080802d036a0dac1ae83030d4a1a9c0ab86c30c8e14d43de8eb7054a3d5c0638f7508824bb47b9460d80f618547b8433f80f63dc423f81d11eca17f408c8f5d02f2022c05a8101059e4a740f3c07b1ee204647ae8101003e00940da80dd1dae036c7ba848709063ddc76a8f7283a300ac0f3833f2d4e07447b4433f83ce1834015833f0811183603d8f71003e00940da847f08e23dec7ba826919823d820f3c02b03ce099cb2f81de83cf04640158f7903ce3b5cb538f751ed24b1412d92e1057e5a7417841e78bee3db47bc860d0c22079c03d8f711ef6185623f840982323d740458179020202d494e41e780f63dc47bd847f02323d740bc808b00b202d4080802d00560b3c3d78f692d4e077cad887890f1e03647b387a910b20c1c0ab8535128a1104ae48f7280f7102475b81e70bee5abc16781191eba02d4016801f004a5a247b282d31eda3dac30a80b1030205e409a8f771ec23d7c248836d02360474a188ef91ece3da40d881ed03ae4a4c3b8968300f51856b448f6508123adc30a87e583d63d8a30ac02d004a007c00c81191eba5abc1698f6d016a079c2fb96b50812) (ReplayFast.packedGroup 6 0x56c3c888351ef64f343f081571ee212140f68117036a17dc1f5837b023504660ad806f00963d9412396731d6e07b4b53800b036a1364167811883bb3db40bf81832cf63d7208bc157022d076e0ab8f7103b617dc02581571ee201bc1458f6d02b63d9412396a703ba3d7428f87528517055c7b8848502b60194037804b1eca5a9c0da94431ece3de420194130bee274412dc51903c314547ae81811eed076eb3a941282b711b40ab8f7100ca06d4b4a8f7b02b63ddc23984791eea3dcc200929f28261ac498e8f6082b71e1c0abc25b001606d40ed82cf25de055c0ed815b1eda59cc75b806f00963d940f6824703c23dd412896a7119606d40c08f771ec23dac2d5948084c30b3c00581b5026a4bba0edc1e11eea59cc75b806f2d4e012c7b2824703da09441688f7b11960fc47b78f7903b61f2444692a91ee6120c8df82610c8e4dea128c5fd04a1096e23b847d1ee63ddc0f08f75090e59cc75b825b07da0fc42d5942f0991096e0f08f7500de012c7b282472ce63adc0f696a71dba09461688f7a82af01bc0258f65048e5a9c1288f7b08fe055a128c1e105a23dd20f0c3d100de012c7b282472ce63adc0f696a7036a596419f83f308e23dec0f08f67012a099406d80611eba0944468824c84a305fc12d8f6c83c3012c7b296731d6e01bcb2c8f7b07a20cfc0f08f6d04d6094412d8f5d270e024c7af817d2d01096e0c0968084ab152c0af425180963d9404684712ce63adc1f9806f048e07b4b53824d80ae4cf20f0c04b1eca06c404684712ce63adc1f9806f048e07b4b538057267a11c4b398eb707e601bc0258f65048e07b40ad81d50f924a4c3b88a4d000a4e7a0adc17f0cc9012e025826904ce1d3208bd6751ee1012e031806f2ce63adc0da804b1eea4a7c7b9815b1ee2595408b415b80963dd403181b5090a036c0148f790c26100c9cc411780963dd4031806f2ce63adc0da841d022e3ddc243866901b63d9c1688f7b0ca2056c0f083ed05be3d8a0f0c4872ce63adc26785ab1239056e1688f790dbe19b4498411780963dd4037800b036a0b447bd811704960e0c23b808f2d4e59cc75b8057255a20841ee824b2d4e023cb398eb700ae1e4441a93cd0fc206d408dcf6104964adc1af828d0d32109208bc2ed03024bba025cf7900de046c7b8804b0bee18447bd967310223ada025c11b1ee201bc13796731d6e06d47b1803703de18343bc87e7051607840258a5880df3da47bc806f022e3d9412d811a82773db408cc2d325dd045eb398eb70fca04ec7ba8ed71ed201bc0328119036a3dac08b930108da124424584931ec63ddc7b98f7b0356023c7d28255250a094446341179ed604ec7ba8ed71ed201bc03281191ef259cc75b8057036a3d9c046824d211e4aec942811702b6036c23684910f1e3ddc128c2e513123d720adcf67012e24bc0ad8f72822f3d9c0468ed72ce63adc02b825f04ba3dec7b6811705c1056e305860f0ce23dec328893082773da47bc86e500de121420182d11ef606d403293011ece09442fc8f0702321d1c22384551ee63dbc23d865106fe109441988590d4d01be08c8f791ee201bc09d82d10dca3dec20a84cb0bf210340ad847f2ce63adc12c8f670e8e111c22a8f731ede19441f8842526060f5a206c38306fa3dcc7b78261881a094e22184ca827701bc7b881192ce63adc0da8f751dae0fcc23886151ee64bb4410883b02763d9c04a930125f63d9412986170d8612a2129c0611eba59cc75b82611186094c2a8426182fe154209dcf71023259cc75b8f750c2a3dcc9768825250a11341308f65049a214c09d88c30ccb0b3cb298f5c84c311340fb8f71023259cc75b8f750c2a3dcc976881f105e01bc7bc81b500c609e412d893b04c24bec338942d1ef6024c1288651117a3d7c4618153135511360fb86151ee63dc4b398eb71eea0fcc0378f79036a11347b2827904b6296413092fb0ce20a9431795c31ef511360fb81192ce63adc976881f25623de40d8824d118611347b58f7b022e550c12e92dc8c2b18547ba4617836a1df4980461580de06d404b92fb1eca3dc47bc86a51de104ee23896731d6e3b5c02b81f71ed60dac7b6811705a659dc95d885280df3dc47bc80d90c2a1d1430b813b089a4b847bd8f750d4a3d9413c86652cc201bc38a46a5ace63adc12a87e52ce63adc76b96568ccb56c411f46178276553230ac0d91ef21d1c370920a8c1b0fccb334551acda3db208cc119036a0a8c7b0444d8db6545a08cc1191eca17dc7bc85510d861b6c3728293052e3dec7ba82550bfa3dc42028ed7036a5a441af96731d6e015c226941309223dcc7bb808f2cda3db40c180bd0f221ffc44683410d46511418186472aa63d9a2a8cf790aa24dbc150825d0e9915467bc85510c1a10147b8460da63e3de22a8c28f1ef2154498f8f708aa317dc0da844d09224d9c2498f7a889b019406d802907d504662fb8f79036a096c52c81191ee24c7c370844d2c7e5532226d25b1ced046612d8118885357c401b9286881314543a543ff88e20fbc996433f9ee23d8c13796731d6e59c47b0404b9ef6123c7b984951eee012c1c1808f00ba3b5c23681b31ece09143ae93bb05db06040c182ec85bf00dc12596a71dba01dc7b2877100c64af40da824b286a3b747b386691ec90b467bc81d11ec10986134861114b1)))) (q (q (ReplayFast.packedGroup 6 0x3f42351c71b20351a860ae81630322154a2fcc5f9174519a604c8f7f209608a482e4665803600ac097461784ce4d8a30ac02b005e4b5487083ca8bfb01449a845f98f262e7a2d5c0ed01591546235856f0882118a2a7c6ab1d85147e99a874e89b34b64265d5dd0281100e20193488927183423892fe834706240d180c506b9124605f80c90345121e0fc811a822b04547fc445593d65714939444d8caa534c1854427856650e48d3440d8d1a43da1fed0a902310f6e088815e87b3013481743d7822206140af43bf81da0dfe02680a882771d1409d837ba81a0b2a19fc66f047e123c74142ed886a4dca172c62d29850b7e16f82e51e0207ac85d42e583de07a477e42dfa1623bec0f690ac85a30c642a742bda15217c2146c687041608fa145c68b23d509e633b944684d3459489981eb1eb5099685b8f0d03d6430a130c6ab0e99096e34682970ddd0946a9982ca843b52f42f84201877e15fa0fec6fd0df215a49f341458e5605143d288b683c30f8c82f41dd80e23cf20edd4570d9907562b481d483af09fc65c94110d99075609293e683a71664a8e41b5812e018c13490588367025c246946c800f001c7db8fa904323ec20d8c1852bc906ae14b837282b748e488482f106e609e4a934157830a067a09dc3b50786142ca94411b8cea491a08cc6910be5045e1969154816704b4a014077886a4e0a039c12d059501be2b485671c49012e38d9512802311cc0c18864801b09aca39400980924e3a003c00722d2088488b40078452087488540039ec2000c02580f91ed209247b682451ece092c7bd824723b23d92001c04b0006001c7b88f6100125142005c40509a100262399692800f012c23881fc8007000c7b28007009603140da8f6b1ec20b8c76c4003800e3dac35096731d6e06d47b181ab009603740628007001601bc3b8929303aa0b3c00492bd00223da49668f6703ae000c7ae800d2862074c0bc8f5e80133d8c0d5800b00de1dc494981d51ed6001c02580dd2ce63adc02b82611ec221941b6800880df3d8c0d596731d6e00dc005800700063d7402580dd018e01dc1f68f6b1ec2514407c80b50c1a3da47b78f711ef2096c1c593890a2217dc4628fbb289e1f12004c08d011600247b38f5f11f20752006c0031eba012c06e96731d6e023404580b31ece3d7c47c9288801759cc15e400780965a1cb398eb72caa012c06e96731d6e015c0018f5d1eda05fc00392ad25761e640058f6505a601cc00687d88017000c7ae8f6d02fe59cc75b80570096037400388650ee2002c7b78f6100de3d8a003c0071ec501ce16981d48017012cb398eb7016a07f2003c00700063d747b696731d6e07bc0058f6505a6244a005d68d000f3db4025800b1eca01cc08b8f6f03fa012c7b18007059e000c7ae9673093200447b480ff00de1dc43ca87d880df012c063806e822f012cb438073011a3d9c02581fd023220747bc81b300960314a469353022d0466b398eb707ea20dc7bc948d0c22470c7bd407380063d740bf804b01ba59cc75b805710ca1dc4488801100e63da47b796550169045e7b885f707fd01ce0018f5d02fe59cc75b8057009603744328771018e12640088f6901fe3d8c037d66f22423dc2008d67f0095002e00181cb000b0acc17b4003809659fcb4b8f6900e63d9412396731d6e07b40018771103a4a4c002800b04a2075c00883d88017000c3b8881d000a3da40398f65048e59cc75b804b03da4a4c0058f7501fe11c41ea801103aa0b3c993400580061dc40398f652ce63adc1f98f7504a2145c0378f768007002c0da81411ed201cc7b282cf2ca2091cb398eb703da012c23e8f6128a248543068003000a4e7c3e44073801606d4b31814080df11f440e804b2ce63adc1ed83f303f9012e02581571ee207840ab9696809701cc7ba815b02ae3dc4032806f00963d9412396731d6e07b4b53800b036a04647b381171ede00e41fa80b50f161dc4047800925263dcc0ea848b059e510c09d411782323d9c04a80731eea056c0ab8f7100ca01bc0258f65048e59cc75b96a700ae06d41c58117255a023c7b9848b2886036c7b6826529ea055c7b8808f1ee6122cb58411782323d9c04a80731eea055c7b8806500de06d408b811b07d6510c06d8f6d04ca53d208dc06f00963d9412396a72ce63adc02b815b02ae3dc42458f73011e1e4444681ed00e63dd42498f7b0d8e4acc10b80d902323d9c35186470a2257fa08cc0731eea056c0ab8f7100de012c7b282472ce63adc0f696a700ae02348749487255a17dc42c8775016a3dbc1c5811728263e2c7b98f7b0ca21b1c3514117ace63adc037804b1eca07b40398f750eea02d47b7815707fa3dc205ac03907ea599a039c2d102ae3dc424280652ce63adc037804b1eca07b4b5381b502320774a218f67016a17dc9008f6f0072045c4188775257601cc1309304822f045c0ab8f71090a02d42fb83eb06f6076c7b98f7b036a019408c81dd28863d9c328815b084902d60ed8f731ef6055c7b88485036a019408c81dd28863d9c328804b1eca06c40ad806f048e59cc75b81ed0016423c3e092b1105e080418184270a6a054c05a411983b63dcc04781571ee212140ad806500de012c7b282472ce63adc0f696a7036a046c87481192d55046e037804b1eca091cb5381db1ee6023cb398eb700ae) (q (ReplayFast.packedGroup 6 0x352a1ccc39928710a267c4903902ce3f3a098c13105120604845528597aa2d3413f8b8ca4d33d5c06c91fea24318dc89052598e4a22bc4408a4d0432195288ec45d278d420e38e911ca07f131437542098d0e1764104866aa06340c40bc817f210540c6818817b207d1ff610587fc9e9b3d342dc4dfd8ace37f2927cf75278a4eaa766c0951d990c5e0c783172c5d416e06180d7099d016e31c91ee80b3016402d905a8a93017c0248548a48f17e48d052378ad237c20b4c1692b95489e1988bf4a43b11d4b424fef9fde000a90ac56b0b0e155a905c193030e0dd4947520983260502901c74d2b021d3a8ffc0fd099d1d767bb93030421119e506834d05f21d720e3c573097a1bbc23380ef038d4766aae856727ed470e1979258838f119c0e38460a37f16243a751b386664b228d4ca09076e190a3f3c7e706c51d7e2e385c50ebd469e0a887f0a34b1c6433d8b12a2fb0cd49c095cea2d30cd47d9cfb32b9d459682494ad2b9d04760b181611f7e047401680d707d614828afc71928d544ee0c88160a267135439a93e68fe30cd43f89048a2531c64836512587163ea41f55121876e3d7a88cc5792495445e431910b8af249d23f2c7e50e9d1ed62c094b10f69442635b93be90bb4b6c42e9274a1d30624aee50df8ed63e0285dc0991ef142c6199865aa15b170c9394f5b9eb60902848c1890a3d047e388870f027a047a847c67b1a1915062b4815109aa1504ada501f811614ec23c901ea0db159c96446058e3a181282ec5671625416639a8f1aa0a3159c69c504b854a08e2824c3352b6924a67f489292091411eb17924f02b940de2b4961897472e8c33d8ba6a05f387433b8e20a00f2c3433b8b109ff3401c7fc501b99a619dc66d5015a02a2ca433b8b2ea02b19ec33a8b26960b2c1433d8b06a0170f2428650079cfe154a7fcc4e50b2623243a78715031e58ba7e8c9b11f77145c9dc94209f6f1aacb054fb18e265aa27d4c59728a53e9633e93b09227174448944d98ac24242087c10f09b13e3e1cd969a9f031594894443188624f227bfc6792abd3dee79390509ef3159c9ed4f7788ee46ca7bac4712d593dce34992628b5316a4b1a4f718c5a56227b7c57529b93db6345939c9ed717448234f6981be56e27b3c2972b353d9601995d29def1a0477b4f638d1a551a7b0c68b20d91fde2b987f694b715b452d4417882e58b27afc68326e93d7634095d49eb703c422b4171866205c27aac68d2ac1086e398821a9e2f1c5c8034465865e3c5a1c8c39108c93d362b5913a9e1f17347c74a1b943604da783c0ed278d0fee1fd9348820f05e408342538906094a12ac1910222095246cc8d923493bf613381e49df7291c30b87ee8e171c2c1864ef98aea484277ac59311921d3c1c889b09de31c641428e0c9dbf16f42e387549dbb1c844f54ed985361a2431a943a9daf19fc9138e8e9dab1c7433f94e69d6f16549ca4e838d8e437a6f7d0f50e5a4362660ce8f224a4b2a488c91122bd32e62b29036963b1c6c9f34a778ac605448ac4a4da8b61c92070c5c901c1075638d81d4946f049446e4a158b7a49ca4e8c3310cfa22824d5c2ab294d2626197958c92e30c9ca7349438b121d2a49dc629247124c633e9298925f0f141e5804f24390bbe1778140923b19dc33f8c1292271adc9df86710d0e3b7a488d2030e8e58d412048f98e321c6c6db48dfa0161c52468c5d10baa08522f5c4350bd613b40978051009a25c2463c5b723d122ce02888b28cd319a47bf8f80906b03e40d247f98c661fe2370c88d0dc10bce17882f3102f099c09c47f98d1217ba370c7f9102e1b8417f8bdb167628d441a87e3251e231c61181cf21863064345878e918f291c356885b8a2a188a41ac8170a4e1fe437082ff180a0b144638835142a290442d91a8918f306c09084d318324d7c345828b0aba307c197906109e920d642d919a902f1cb4370c2c717b6149c3fc8b3b146a1cbc3198c21183614ac60f85650c5a48ac5f888350e261c4415b913f1e2609bc370954f0db61d1c3358817184a301433b81f4918715749af47f98ff2301417f925b058e1c4c15b8b3b146a231c96288c3217a232e85981eb1e05230e3fc8c0505fe496c1638713167628d4463852b1185231e1b98fc91e25230e07c88bd85421ffe06a819e8ff322342938c1b184e048459d8a3506be0a7c3ff8285117a2fc43968b3b0a561f8c60f95b10aca4fb419995f906ce134c3fc48bd850a2f6c0908327066a0d84403880910861fb4396852b0fc6307c0e5856529ca293a3ffc28517b620d4915852b17e2307c19a856522fa1ffc481488d85f64e4242dc68b1831151e0a8832b066a16042a395b490b30a148c24853834245ba41ac71918421c6c60d8c1910671a3c9b0481785fe149c5548817183a15bc60c48179836250c4a0925d163a2fc2408c75d0e9d1ffe199873f0ce619d4adb8c251832172c3e08b3b183a0a141b28807108628dc070839f1d72306a251c5650e361cd425193b711a51f9e93482d68fcb0cccada47e18d0628da3e4c7350556228a3e2c28516751f062c984e527f11ebe58988768f574b2c5b947a9a92e37ba3cdc415098d1e4e36b87468f1f03e4904478baafe57744d346118c2256a23c4c58d0f0f1af43a54779876e575a3aec37506e656043a646a786620cac60146a580ca) (ReplayFast.packedGroup 6 0x1540108005066617dc18082cf0ed60344060806500c603a4502840f0c5618bc53282a515060a14143895d2a7a51640e088072222444c87d87db07fe223c1928824850f1dac02a81a500021cb40748021140a18bc54182850c56299433d80d101820a94180806500c60a1c40587690d9a1a5c31290b911a24c9450f42878ed601540d280010e5a03a40108a050c5e2a0c142800503b30ccc1b340e980020694396800506660c0401f876b0e5622e4407865b06ce0c9c07490b9132103a63b58055050a00040d2872d00420c0431790b9135d00860d280010e5a03a41438a650e320764010830105661dac031806121720bdc4d98ed306661cd4193855d06c64b24406867710c629f450f86ab0ae61d2c88580aa850f069439588b9101e00843b5828704de1b6c51d8366850f015406780c100c6017c0ce82de849b15b4a0241d980aa0694000872d01d2190406880cf0182018c02f829d25820b7a074c021034a000439686350d1254ac3a3850705b9008600081a50e5a0c0406880c1054a475c31e802101d209344a840e9834a1dac01080010e5a29cc39588b9101e015418082b300c60184074402181a2030415281a50002475c396863d03b20a1c18082b301a6018c03087e10d821b2c0688021041e1dac02a828500020694396830121720a8c4ae8a7d22d626ca151c76b00aa0a14395897511722554407953c850f00040d2872d0602093634887e10499076606880c1054a00040d2872d06021f840ec8691049b08ec85c8f4283b306943b580010e5a2a0c39588b9101e015418082b300c601840748958834b017c06080d100aa069414e80630fc506960d28055019e0a8c031805f04c906960ec868d00aa018c02f81a50dde481475141d980aa0344060806300be0a943f141a580aa033c060806300be069475140e98d9654f202ad52f007e033c060806500be007c00a819d0a5a14940978055121a28cc0928ecb1fc63fa429b8415081e29947f28fe107460e9c2494055aa5e14a405585670ed60cbc29280cf01820674143803f00aa07643ab871d1fee1c9445788b711721ecc431880f14de49d42d2836308e603a41248183049a539c36492ea8eaf241c0928a2a83b354bc29480ab0ace1dac197801f002a149409780cf0182067401f806500c6018402f8fc71d963f5c7f1877d27a249d42d2847d01ce22ec471875727863fdc38f81d891770cbc38e87250cb622bc45d87b32ab91df6a97852512451b2e19982f6849b019402f8e91049a39e216ec03f235e14ca143c03f12360a1c2968936850f17dc000803f0ed61c8c1438f950efa24ac499872b115e22d43b492b112e61b2c34b8fa512ee14942948301000a249449180ab05ba159426a93e892ef00fc4fc89f1128227743498a568d9700fc4b9872b116e218c03280630c4a4a5c96b80ab0af21b2ca0489e68d970194031862525ae15e494b80ab0e5622dc43185252916248a143ca6700c60194311803f0c4216ec83e86cb13e2149429492d7145202ac3a48579050e267438f89768d973b6c2ee806300ca188c34b92b114ba188436585250a524b5c51880ab0e9215e4143899d0e3e2612365c72b115e22d443587690d953b6e01f8edb12e64b5c39589e70af2162c45b80ab10c65022365c06500be1784acc86ca925724ac315891a9f2b18bca9745378c6e24da26dc53709b53e0e31e87e292eb1c7433a86991499254e058807483db3fdc2d2836301d21b247c1400183da000495988fa919f0c9c824400183da25d44868001257602aa000d0af0b361dac0f680cf01820194031806100be233c0d288e7207a435c85e8f030e3e478c169899d117211f40c0880f00020d9a46dc33312a507b691a876b25664af496e8f9503da42bc4b541ed91b6018402f906900c642f41f691e3116e22e4431880f22e611f429489730156288c2af857d207a3c0c2d282d301ce07b41b35173a3c622dc431852912e602aca048a229f2b4b7495e9173024248d49768529015615947ca52ed8af24b7495e91730242018491a80650a5202ac2b2852109a652fa970c2d321a507b612381ed04994b7695e89750ed603440679391245626341ae89b3259b0cd486952c18a52069295ec0cf0182069495dc52924694ace292923592ea1dac0318061007e281491a832f217a40f4857896705a63ce291ac0cf018206728d7c28b13b925d68d7923511ea4acc4ba852729454ace91a88f5019e030429794a3033a45ca91ac0cf256615e4915851e93ab0b4c81e49bd89324faa4ddc71f149926de91a82d491e718e4397476b936e14b429289d511e626ec3b5897309b226f2959c5310ec94ac603280630ba21adc31252ad8b8a3b7a002c06300c2001418051c98e323e824dfd57f10211eee3dd8f59137e4722955c7110e261884a0d945c9ea7098c7d847bb8f76589c7a952a999ea127c68952a786622f5a94fc6b71d89224e44986cc935305044d4529d86b6577294cd4fd0e9a1b9c374874b06ae4c4a3c5c78b2afe1d32949c33513d652a49385289832a1d2a7d1cfa302ce3f92797c0931e5d3c2623a8f089eff1f7c7bf481386fa0ffc40983aa8a9b1534246954088df1944237528784ee0a1463151338e321c6c716447f86fa017423f92aaa1971114a8a508b865644ca275c4ed09d600c2741ce83219540e666f8da1066a))) (q (ReplayFast.packedGroup 6 0x323c89a853e8fb74f549fd80208fab1c5435b862524ee1d323b3c32929b23062382c1a729cd0c4e47c831312f253646d28cf51b5e368c60c8da91b5619f42b083290e0a36a433e88f9034e229c4378e8f0bf11c160d38eb9108e2114437901719fe308c19488a08cbf0ca41938c048b4319ec4b8454b8e3a25c2189c3130e9a197c3a3433d8d6e1d32189c2630e8e1a1cae041db809a500a0d3c1a70626076c19e874d0e9e4fb446a854b1da60c6a19ec73b0e620cf43b38d59066616846e88363101a218c382910b0e951c160d387310ece0d4c64d833303b60cf46ac87050df21cec3568ddf0fce073c5cc45a18a5616820edc31303b61df62c9874e8e73577c31f45578ade10d403b95bf0aad168639887670b4236ec3988de7034e1ce4030812128051dae6df94ff1bb91d9e189859306263edc0ed874e8ecb15ac2c4870f0aa619844a145a18b42500c0d347578e6e1c0452892708d971c54364c0012399168618981a70166056600095a702b215b42c9902314b641fc26f82b529da226c4d88031251606e489141db834e0d4c18982b503b613942d0960b1dde5a7c19145a189ca164cb0585210e2a1ae41cb44938d6e283a0edc3132c161cc46f2833d1ab20ccc34b87310e6e1cec5cc828503b50c76932927486271ccc3988dc706263724340831d0926370439c86cb10122184364826f0dd612643ab83330b421f523abc6cb10121ccc19e8d510e760d8a365c0010e661cc46e383131b921a0418e89e9034e1c1437c88b10fda1c946e5874d05ca0ccc1a98b931b8a498464946c98e661cc46e383131b920cf46a8873b0ce30d84326c33304c10c4e399833d1aa20c743a5864d0e661cc46e381a704de09fc60e868704160c4c3a387fd0cda175c22895928c9b1ccc18e874d06661d2c2bc84931b820cf46a8873b06c2163686d880c863b1ccc19e8d510e62371c0d386970d6e1aac6e28dc9063a0d4c326431d863a1ccc3988dc7034e198c9f6431d8e9e1ccc3988dc70d56372435b8dc50d2e0cf46a881a70df21c0418e820b183a3e9444b88790c06072c2c687150a3a0bdc326458d8e6616340d3431d8e661cc46e386ab1b921adc6e28697067a35440d3831d0b1b0aec32644938e661cc46e381a70ce2124c2c6937e8ce30d5435d874c89271ccc249852b1b9519366498b930a6f1cdc3808285112649ca249c0010e660cf46a887311b8e27a40d386f90e76124c6e486ab0d020984199835701b640fc137876689270004399833d1aa21cc46e389e9034e1be439d87251172203c24986970e961d340ca833301b60d84137827f183a1a1c10587fd062619b4051852f8bae564a249c6f90e660cf46a88737149a0a145c9433d8002069c39886f90e6e1ccc1a58321067a124c2c4858f0b1a371c2978dcb0e9a098434b86bb1b92036c526819b1d91124e39984930a5e372c6e0833d0af21ce437c90048a5f00047bd81a68927164c19e43a98d023cc219ecfb5034d0c96a108eef13610b665238cfe834f1cd43988d010e6633e43e0873519e9060e4078f1681d349ac2d240d38e9e1d2c199869706161c2432a40d1865e158c8ac40c18d16069a055c56b0ade369a010c73323f1007e1b7966a802b174434395730ce1000600a8001003e008417f82cd0a5e4d5a010c01f00020bfc16380210ec9019639a85bd0e2e49c4a7388af10d61f24278901680c70df41d440618df21c0c46e405f8d2228fa010c57901a5007e00f8020807f067c1bc40238e3e3d1a010d52f003e281400f8061007e00844b3871f00be278c8f188af1162210c03180ab00ca27fc38b812509b215a446e89e70e064ebc2b589d10e8e008c4a04065807e46ba031c01f25ea017e01f801f00c6017c0324063803e00fc0318065a6c22772031c03f003e1a4c4ee405f8ce600fc00f802112ce1c7c03280632a2203a44ff91e304f622d4526887b0d2e017c34189f9287e3f4c4fb405f81a20304150801f00c6017c32287e281d300fc344868113e253ac4fc406191ea007e00f890d0a4a25cc5198a4501d249744d9401f8042007c294806111ce478c457852511f625cc47e80ab10860b541f68eb9008620143f984d511ce1c7c38b855d01d223b4155832b2bfa05443e485df25b60c444e3857b0c9a3e4a030c52512e614a4055802101d20b648f188b710c622bc3f9806500c249d42bc85210e9e0ccc0c18125132e288c155832b1291007e292801e819f10548a8401f803e0054067812f01a60b2a0c1c4e50ace134c39588af116e210c43184f514461ed40c1899681a7019403090fe819f000400f8015064a033a011c0d300461a1c349843a819f15e429480e9019d0b5e1958a76819f25cc05580cf0182067c16b8333067a23ec47688e7092623f219ec7470ce60b6419e8a3313662914249c32b0a810cf62b3871f133a124a16cc96112d626344b781250f690b5e4b9800101a203043a686970e8e0ddc339826f0f260a848da82d72496159c51989b3148a44cc092908a85af243447389bb121503a6067801f12e6057c0748000830700041a582d6826b04d40c182d885af25cc3a78a230af250220e6c2ab039a0cf416b4493abfa265a192c12f2b0d0b7638e8f46854713540ea4287825e0b2a0d2c32b2b9503a61a588d480ab3f345094021a06a0002002c2b52a19000600081a50e5a) (q (ReplayFast.packedGroup 6 0x23043b4884903fe376438286fb0e3e325c5068ec30b1615e434b8dcd009600849a086cd14d20b542528421083e09140fd8e670086054a0ffc1a729d2325c76186b70e0a1c746eb415593ea069c19e94e9192d04160828db31b7a353c2b18db711f2055467b41c983822e420aacdbf064e0df2082c01511f204140aa81c91b8637246e58d511b8e15a433d81ff19260c9c0d388a728d61f743b4839f096e307413f81f923ba08b432c84990a9f026420e8462896f0acc0d3869323d60b2c7c88dc0839323e408281550a9e12dc6f4867b0ac20cac6ae81a70e861fec2d081c9193d16860a89048896f055419588f9020a153c2d084b68b8b1da433d87cd0d99168608281550a9e15840d383270b42379433b8f1a8b43055447c81050a9e0c9c17a454f8ac2376c6aa8dd90a970c9c0d386751e3637720f6c6cd050a2e5a0aac8f902aa33f2082c01511f204140aa81ed1b92372c6a883270a9637141be86b70aca4a5c6e0454b834e15a438e85a083ff0c9c0d3856929d107b647c8015020a05540ff867b1ab619ec6f4867f184e1cfc26a86850a9632740f68de10d6e17446f482b30e2a1914afa865b0a3640a20f6c67b13fa280439f85610e3a49c445b88b910c6203c8f58dd30cb6522c19c857b03d9152e0d3888f0e3e378439286b7256a22bc0fb8f2a83ff23e400a81ff020912de17a8d5a8757069c78d437d834e3fea17ac1a70ac23fea158c00105ea1a142b984b70e9a1d2c1ac835b0af253e4010841d125e11820ffc1a70ac205540ff832b0393230442482d502420722157c285173907fe2b084d50d0a069c0ff832b110a1d0c45787fb055e0ac48f18d5c8563069c8ed81f729d22aac6f142af834e1d0c3fd8c99193e174488486b70cd610740fb80210af21d4c19994e70dfe0c2a0ffc56109aa069c2de81ff05561c8445191f7115e0c9c3928d5c83ff069c63d854b193d05560d38cf91a0634142b08ffb065e3382082cdc31bba35540828dd70d0a442420e856109aa577c2bc88510a7d04166e18cfd064e376c6ee856109aa27cc4f78647034e1c740aa88dd0e4a539c457867d108620140828eb90d3a010c7c993190a7d05566ee871d19fa0c9c6e1856113e627bc32381a70d2e1c1433e81058e3a0c9c2b084d511ba1c9445788b50fe6210c43d8eb90086055438485c70b8a0eac76f8819020a1f5c1868311066e07fa0aac8a30c020ac4157837d0ea9005600088f9002a055442d865d1b5a36944f08cf51b4636a42a788ed191d153e2b084d50a9e239c6d5454f917619dc2df81a711061c8444d86970e9a1d2c199854e91db0bf4af048e78c5a4862441c5c3110519763558681213609843a58351069e14bc32e94d911da15da42dc155002a23e46d28cf51b4636a46a684d50ac223d46d6867711ce223442d48fd9d1e070413b88fb9efe21ca42dcd4d19ea323c47d8dab0d5a18b477d885a91cf000433b85bf064e158426a89e1034e1d2c3a78a47272a1a5c6d588fb191e0d6c53481f703f2239c60c48fb864e0aac50848f5800233d46a683271b4a15844f086ab0d0209843a58333032a14bc131865d11da369ca598a2d0dd6126407448ed800259049eb8fe68cbb098c0dd865d2b79239e3468a2d0475220e155872111164e5c44193b291c707045c94893824249b2297d3730a5e3bda0aac01511f2069c6d28db119ea368c6d4856109aa224c6a688bb02aa1ab452387ef0faa3b0c2bc83331b5a323c2df871f272e153e2df81a711161fd444d865106160ca460c868d052e24420aac8bb09aa36a46d88dab0b7a1c742a78dad11361a5c7618155191d22ee4f082ab067a323a44dc1a71116220ca3c81f703f23d9c60c454f9b6236ac38e8da90b7a13542a78c8f0f924392449cda509aa36a467a81a7064e224c52385790faa36b433b8a768fab1fbc35685d10faa3d72449cdb1064e15846d48dab0e3a224c6d686770e09224e4f086ab0d0219041d4839b0dcd223e38e85bd05564aba412c2ab0e3e222a3fec72111151f9e32083a88fb7069c193919d11411f56903865d2b291d9e00086810d561b9c1d4909b0e964d64130439b8002576200ac8f9002a1f4c1cd8da519ea368c2b084d50ece35343ea81a705fe0b3409093e68fab0cac67a476791f2368c19381a709aa15849f3812515e1119e23386cc873700543e988f91b4a36c467a8dad1b460e6c6d44467850a2e3a1cdc1a70ac2135478d85bf13c20c9c6a6833d191e1c7c3e493dc867b0004233415585563f620a9c15302aa4a42189d1e3192d0056189865d0736577c35b9109067a25e400a86871f4d0e6e1cd88f91b4a33d46d78da31b5215843ed439b87361914afa8f6b240e244a1cdc31309a623e40d38da51b6233d46d78da31b5236ac38e85610cf616f41cd81a70ece539a32ed5410a9a4dfa189c3130e8a1f5432e83130aba23e467a8daf1b521f6e5c7863f0e5e58a43ed867b034e0a148fd833505f6323a3edc3272c51197618987450cba1f562e886b722121d3490395948cbb0c4c2ae88f9034e36946d88cf51b5e368c6d48dab09aa1c7433d85bd0737539c38e855d064e353493888dd115e04843e49587191d0c4e47c81a706261074903910d08720e6c38a82a90faa369467a8daf1b4636a46d584d50ac219ec2de94d918320ca43ed8d4d0e8e19743a58ec30af2) (ReplayFast.packedGroup 6 0x158433f8331067a53a463342d7a4ba2c02110c1a70442587c16b4221834e228416b88b10af249c45238c991bbe16fc4124105802a008402580011f1a52cc3c580a31ec5034635686408097008447c81a7009636cc67b8db71b7e353c1958105183619fc2b180d10fb636e2068c56311524ae40a88a470fde15e4199870b01a104160258cf7002a00846d985631b7e0cac6db88f9020a36d4110867708d236ea110c1a71142234c458857924e2291c6dc404b804200541108399091a457432f88f9034e012c6e18dcb183a370433f9607115e1514469404b91f2012c2c04497915e15e424b404b809619fc1588c1f0d56054498c885c8b43069c523874b1846377c34b96488b03197c0d38c211b9a054442e8579148e375c3a586970d56532c6ec448d87320884010848d0029107e4578843083e228a2a7c2152ba2098c3a6448d8a8223e40d38ed306561574234848d1b9637046e386771142234c45885458af249c45238dc4891b23e4195804b0cee37446f38d5902a221742bc8a471bbe49c446d874e8097135419581a7009635746ea8151260e399c454874309320e7c42687b90a8a153c7bc404b8656069c2468151009622842bc88b1092f291c9388d56891b13540d38e6711420e7c4589271091a126453b93070af245e2246c1a70e861ee4454884d02a229dc2a28579083a291c23190bb1b9d11a6769868b0d561d9c23486eb088a3d74320446980020a643208a470fde3d74aad848d2ae90e66010828b00290c3600e9224856319fc33b8c248443005401088f919fa33e46828ce10ac208845f8832d0cfe0ac416c8cfa856333f400a802104422fc467c856109aa12f42b982b119f215840d3832d22aa22bc33f84d50d16213c855927118ce0e7c67f8461148e0e6491242b199fa19fc1968cf90042005447c81a70d560ac44278c66844333e40828cfb04422b2a16cc1a711425694458857924e20b62110c5611e8e049438e93d119fe4bdca4541058ae63b4a010c8f9004204141108cf71b7a36dc000867b065627946d981a705fe0cf44088c91066614ac6da9461135508861108d030dfe3722178c68508d1088647c80150042041417884972b6e496c043830d00020bfc92d808710220ccc0d385810b4230746498af505561b846e393090aba049445388a911822c7443792b90f6e1c1c2f1830b044205d2370c1f906161fd443688e329e1197644587f52b69171e0a884d927fa56d22d0c58105fe069c2b084d5126a2c722c0c2ff06521b84166430d80020bfc408833324b6370c1958c970556054418692b91082136457c4497ab6e33e45f88331159613540d381d485eb0aa416342f1800223e400a8021020a0bd434987470aba47ac0d382ff0e5e150433d82f113d20cf4408832b19260ccc45482ab25720c2c0fb94372afe443400089e910220ccc195833d19260aac47c81a711524ae418581f7286e55fc6e092a50b2e3ea431f8499092d0bc633d86930e8e157447c82ff0b020d3450682b30a2e0bc22c0c32b09aa069c0ea85c7157115062ef8dc285eb2b2c17f872f0d2647ac67d8cfd19f21d1c2ae84d9108e210c42f859f0af21d2c34b85c50e723402082c021020a36f46a78db70cf6005467b832b1b6623e40ff8c1b05ea157c2958db485eb0bd46a741ff8656069c34987470aba22a4460815125721edc2c0904902424ef464841058042005447c810503fd0bd60d39454820b069c2d081051b92354460e888d19260cd42b4933a843323eca7841058656069c26a85610cba04146ad8c270cfe086464e82ab066a52dc6f281510a8241242bc87f52bbe37842de87fc84330bec2b084d5034e224c58e4105820a19ec17a41058cf6158426a832b034e229c45488c110de1da495c884902a229dc2bc874b0e9e1a5c19986cd061a0c3c38485e3043204145ed465d8ac20cac0d38ddb1aaa3084adb94548b430cac34991eb0b42370c6e48d511b8219ec32e8b928b43177c2d086ffa4ba2bfa2d0c4d50d261d1c2ae832b034e19ec45486ff2572168237fc4d50d261d1c2ae91eb0656069c4608849020a31ec64a8b530cbb0a1425145dfa4ba2be20ffccfd19f2340c670867b0ac2069c1978885100e0cbc8d68b68820b252c9de4021802a041401081ff1b65091643687070bc507fe67b832b1b7a36fc6db867b13ca23e419e8c9103fe306c12283330bbe157c9c28db48bbf36fc4f2833d1922108638f8704848b279419e8c910656069c1228dbb0d0a1d1c2ae89aa848b0aac2df81f9299211342af8697252e36d20ffc71f06561082010c105004207fc1228dcb065637a433d856109aa281c47c81a7067a327c2e3c7430ff616860a88a77276e56d217ac32b0ac2069c0a8804b0e8615e43fd87e4848b23e400a8105004209140ff82f51b92280c19e8c9d0e3e158426a81a729ce1c944578843096f1f2420fc5df1d710bd633d82f513d20cf4649871f0842307420f86851b8e53ac5c9441f93d20cf4649871f034e107a210c1a70d26107e3a3855d29cd0916082832b03ff341467c856109aa07fa116d4eb16d107fe4c9833d18ce1c7c46e812515950086082801511f2370c67e8ddd1bb6008433986750ac213544fa833d23d6325c6e6871f02a223743928127115e210c4028eb925b6271c0a9c57b1f250086195856109aa27cc4f781a7114e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x69c19581ed0ad2055450089fd1bb6356c6e98f73184e19fcb0388a90e86201c95c87b9143a128c469827d04e215e4239874f25d60ccc0be8171061d05562b480ab020a0cac00a88f9034e05546aa867b0e86229c3ef886f1ee630145be867b038224c4a0e85e303ee35642dd807682ab15a4082832b002a23e40d381552b6e08b447c8015020a0cac0f681552b6e086c3e284a2843715a40d3822d183d055600a8f73015502f60fc844c8157368c00a859303da55ac0aa835f020a005429a88f9034e1d2c3a78697066636a4272821b0156276c4ef8daf15e222ec19581250cf6495446088a1110a22a49f392a508e61edc436889525721c1c252816f0616052c0a6855b0b06107442b86cd0bc629ac05e82750fa1086e2728ff90e9507b6295806482ab36bc03281550a5655aa0aacda3020a36a400a81550b1215e447c81a70cf60d34442885f2916369a0aacd4d020a36a43a5869711f20d340d3867b110a22542334065820a005447c81ed02aa01941cc85931b7e086c6ea8565065615bc90885451851086e503821a873337a46ae83990b2619ec2a08dd48a8b15bc27287c10aa6379c20e81f90cb115066df8565064e069c45488750ade13943e085531bce10742df86530d2e1d4c234c1a7066641b220fc14b11910e666df85690b123574193867b034e22144038fde80cb00542c9839900ca36f40aa8105002a069c5068c9d0e3e107c6e985650656539c2b78656883f280c10dc56f04350e6600a859300ca04146ad832708d101960aa81ed020a005447c841f0732164c506867b06560194648871f0e4a22bc3f988811ee61f0460d8dbb03f2034a032c67b0a02159464a871f00ca1c946e788af2bbe37442df915709e21f22246c6972a1d0e6600a8593083e00540aa810503da0e6424684691a9d12361cc867b0ade123438e874b0e9e1a5c19985010aca373caef84e514ea3742280c67b0755123633d81a729ce1c942b288b51aa61da43a586972c0a0a145ca441f802a05542b785891efa086c00a8155020a0e6420f8d4f0b1211a6858874e88cb0cd41b1441f802a04140aa839903da069c2b49508864b15bc19243999ee6197a0aacda31b62107c1cc81ed020a00546d7956b0cf60cac0aa8464883f36bc00a83990b1228340f6841f1b6219ec2b48465834e539c38f8c8e883f0cac08243999b4636bc0f6810511f20d346d8856906f90d361938d4c83db041400a88f91b6e36a42b781ed069a37342b286571bba069c19588a111620c4e4fa833d06250d362b789f50b12086e50687f7064a07fe00087892b9907b66aa80151b5236dc08281ed1b9a376c2b2854b0f8237620f6c0151b5236dc08288f90ad2376c7b995b71aaa0c9c0d388a70ed2250c34b81ec820b00540ff8cfd002a340c082899319ee33d416b8cfb0aca498c7b9868517e23404110821a85af00042b785890e9e1fdc1a895cd221a4ea490a410599fa340c082801511f2338467a852b065e19ec0d38cf719f615947b98bf1045b4f54110c6972c15041600a810503ff33d40a9c68b24c504166828cfd002a041467a815318ce05562c98a0c82a73dcc3e08bf1045a3402082cce119fa340c33d8d0519ee005447c81a719ea041467d85650a0104162c489430e9e3dcc34b833303ae2fc2025c32f29cd008619795ca802b000447c81a7002a0084345804b020a07fcb0182e502a605546d98db7172232446dc8151039e0884269913f29661e2c061816105fe427a0aac153002a0084025810511f205520a9c15319ed07fe91c82fd069a3b0c36d837282ab150492d800105fe1cbc316868b04462044199835102aa324c5c98dc50e4216f4a59878b249a1304375869708a9055617f872f0c5a0b5c26a81a70b7a0cac0a8815505561c8432e41538042012c082801511f233f467c80010d16264c1728cff0b7a13545b481a705fe0cf44088c6707a61c840a98bf11d1e21a4438876310920aa44db41538002264c408834f06a21a2c14b94072c9603cc78941058096005401088f9020a36cc67b8db71a9e00042b1868b13ca0b946dc832b034e2e440a98ed71835054e000832b02a21a2c4f282e51b722e448b28c9102a636d40ff93bd0cee04846dd84650d56098424c86eb06b652cc516415380022e4434589e505ca36e419585731da6306c13b8e8f11fa21cc6dd880f0ce104161cc915d00960054010868b11f20414195888d02a50b5e92e8afa82a70b5c0a98d511b8a2e4c8b48c9282a7069c26a85df02a6355c63d8b7d044316f41558721039e292c9fd883e82a7054c11042d78002535c1724221a34e32620a9c4d5034e16f40a8815302ab497455c415385561c843869048820b33f467c8ce1065e2b2c26a81a7024a13649f3884b0cee203c680864d06c5012e000801500421a2c0d3804b020a054c67b89e51b6e306c195828b1b6a5184a59878b09820a6c37586970d5636ec0fc827882a70414025802111f2069c234832b073245740a98dc31b96307433f88a1116249c46e286ad1d86478c64941538732457447c80210096041423482d724b60cac0a984d502aa0aac38f84d5034e1c1420f872482ab069c5ed867f044229dc355931882a7135419589f51842373419e8151192e1c7c0aa86790e4a22bc421880505aa3ae444889c7024e054a234c1a7132633f467c8d0517e2) (ReplayFast.packedGroup 6 0x1adc3a947f5818e035c0ce47e584fa36a23eec59701b5111e2c48981088e296a3edc58f0e9d1e1e2cb87868faf0d64ac747cd8a4e00523e2d1f525021d4a1ccc0ef0549012e2918015802a012c9ec83988eab1994165446987b6500a233d4b30ea90e661cc853285873bac0af82c323810e6600a9503009505562c48fb4809705546a783991b6a119c6db89e50096005447c81a71722368c34582e51b720cbc6608c1b0f9a36ec33b95a5276e41b2056c0ef0159119e2998399809605541458da282ab0e640aa84671aa615944dc8d550096005447c81a7056a2df4234868b26be0b942b78d571aa213543e287d71ab21f3476b8c048faf19dc9f293e68f9b10d415a94fd04c252cc3eb854a8f8b119c234804b002a10d4a7e89b904e252cc3eb80da88d33534233c015009653f40aa8f27086a1f14a5980db0fae09c400a843526be15bc79394fd01b61f5c2608569056a23e40d387db08ce0ac44508885108a217c3e692750af211a43a744678d161aac13086eb066609bc23381a72c56307a3edc015086a3c9ca7e80db0fae15a415a88f9034e37345cb8c2104ee119c6ec86791c19119e35584670e96445c40647d78d163c9c2a287d1814609023e6d3f11b811f160aa804b002a23e46d487c502fa09c4ab581a728c6369a3e2d4b3086a3c9c15a868d1da615142bb859309ca582c3a787151cfe200418c823a8003000476647b780023cba3d4c001137d13ae00084ea8f1b000494c478b8002480a3c4c00110210af600082bc84a3000412843fd80020ff20d9c001036518560008614822b000408a4559800215623b5c00129d904ee000813a8ecf000496842e580020b92213c001084d1d56000878a80f7000403d400d8002003239cc00121511c3600096328e170004ae647098002562a382c00120cd1bfe00092528dfb000456146e1800255fa367c001134d19c600095808cbf00049ae465d800254ca32cc00129f1195e0009528895b000425642c180020b02326c00121c1177e000893c8b0700044d24581800251ba2a9c0012885152e000945e8a8b0004516454180024f2a27bc001243d13b6000924c81b7000406d4031800200c2271c00109c5128e00091e482e31aac105817088cf000434594fd0d560984199835728be0d94260915a889b291c80e8c98873314cc0aac52b009605541458d4c82e314bc3a5415580960a2c578815500960cbc0b880ab0d564a5a0b8c56911f2069c46087b7109205c43b5812509ee05bc26984d5029656ac6e541718ad2069ca7386fd03a9055600a8ddd065e162c9c2901d066605c2025c8f9009636f46db81551b6a159c33d83991a9d05560258db71a9e23e46de867b073215742b187471b66368c3428943242236ec34b815518350e6619781a7110a201c1be8b9083df0ad41a994188097005447c83991aaa356c0258d5315be04942b2867b034e35340f7827103aa230492a84d309aa1edc2bc8d5102de15bc83141ef95be3534092867b0d263dcc5be8d5105aa211c425884310de1da43d3885f24ea15e43a586970d9a17140a48d5903de124ca338d568733012c2b4801511f20e646ed8dd315fe0cbc15a8125089a119c339822d04ea3dcc1058dc9208a212c26c4467824a0cbc15a81a723b256940ea814b0af2134c26a83230e961c546e48f731dc511360d3827d0f521a8a1ccc3990cf615a400a88f9034e0cbc4428807089a46b4547444d865e069c09291c3029646cc46a4435856a10b61ab91030e9d0e662b480151b522be415a8399024a19ccadb86751ee637646e1820b05aa41144254399865e069cae58807172e0df6142834d865e0da2187c5d727bd012e295804a85db15bc46442eb865e19ec0d382b5121230a43499045041607dca238de685af069c38f8f3929ce0ccc11693ef04e9012e2998015034e162c80e804b0ae60b5c6aa8d5b1aba31ec33d85690e3e0baca7342d7809615cc9c283330b164a5c47c81a705d60b5c6f48ddd0cf615a496442d78d2e005480e88f905ae0bb479c8c9c85db15cc2b4867b034e4f54a74921117b50bae908827085af325c1978f38809735346d8856911f2069c6d4827d05ae089402542d78ad20cbc1be427d8cf636ba13ac6770cf63792138c32f06623012116c67f0cf6309a10dc58927f1041680c843b00cb14840168140802b019400a8eb7020a15bc27285931f6e582c3a78a470436156c7c790190876237c290802d05d64822082c065020a005210dc18f02ba13b482341058b2604120ddc68b0d5610d417681bb03af098c13041c9a032156a0bec67f183105c679c8c96820b291c7e840ab8cee36b2032c105002a02ac2b780651b6e0cac0be921102e2306c6da81d70ace36ec0e4941c82fb01946de8db70cf602ac082832b002a14d447c81a71a9e05f46da8567114221b40eb8dbb14325074022821b1ee6306a10dc67b0d9e07e4785865883af36d42b38dbd0ade069c21a8685221236e48e4839f248208b482d8595275210b20bec0651b7a353c6db867b015600542c489430e9e1a5c1998f7303ae306a0aac78d1721019600a8065015605540b8821b0f820004397892724b620441a7817c845b1a1421a856f23e6490210dc06505fe05520bec56f02f907b60e0893082fb13942c985912c162324360860f2b3905c67be82d682ab02ac082801511f2)) (q (ReplayFast.packedGroup 6 0xf6c805417d8696163c7e187510f260dda055c16b023e012c00a868d284a0d2c37a8ed30fde463491986410b6a096a025c16b002a072c025867f015607b40be82b1037630720f6c40d231a3692055c1cb0096005433980ab26c205f2055c53502d6047c0e5804b002a0a5c8c682030155012e08f925b0396012c0f6820702d600548c688250436255c195918d104a069c64a8c9317b615b48aa941510be22bc93a927103e1086e38b8cfb17e20cc416c420782d61c5c00a840d1da633e4649855d1626297a0f6c11f24b605ac0f6804b0656081c2b18420840f1c5c0d38c952a325694457857924e2291c64c41ed823e264c19e8c67009633ec2af871f023e05ac0d391e329ce22dc198886317e249d42d2868d052e15e424c86ef148e19020e5c1ed0395080e3ea87e6839733f408f81cb0e3e080c6e685672bf9080e0b5828b1b5105c6339816b002a4d8487b81ed02fa05c405541ed802a19cc119411f82d60054025811f1bba35746ea85670e32069c1168278823f012c0b5811f0aba4d7c412411f823e012c0b580150406354c10d81ed040d086e33993611a99081e38b81a72b4a539c2bc871d0e3e11320f6c1ed04e1080e08f804b02d6005419782030436081c346867721ee4d840b88dac84070cbc38b804b02d6069c6e682d71842080c6ec867928c50b5e0b580150d1a08ce9b08da8823f012c08f8dd50ace35746ee8719034e08cc13ccc290cfe43045ce4233823e05ac00a822d9da615d46d8411f809605ac00a811f231a2092101d0b104c1047e38b8811009605ac00a81a7023e080c10d8c051aa619fc8aa849711a5086e10382b102fa15d4a0a42078e2e069c103420382d6005476985751a9a00540b58ed30aea15b408f87171022012c0d382030156081e46088852592218c457833324e21fbc3a7910b1b9d080ea5986ab213609843ea874b032a15143f3411f9022012c0d08d551b9a080c64b811f1842081c13b8b96840f05ac7fb849b0e3a15e45238dd6823f0acc67e89f502d6005476980730ada370c3da81510242137494e953902c2047c21386412119080e6aa8ddd200633f20f8c5790b4107b67698507280505ae00a852702d5072e4fa833d192d05ae0b581cb0ace012c6e941cb839605ac2ae821b05ae1d1c025882524221a142b385631baa307c6e88dc10e3e16fc8f8822124b1072e0b5822d002a072c2b3884f13da0cf20e5c5630396283419e858913d1072e2ae8747107e323c0aa84df2b56162452d844728e24eb42bf416b839605ac0f68de8839705ac0e541ed940608b40d3833d05ae53a464e41cb9bd208b400a83310656309c68182330696374c98d924a82d705ac10181ed039634120f6c20305ae086c38c81a702d61d0c3ef822d000a07dc5ce81f103da30a20f8c00503ee0d2c0d3820b1bce424c13c41cb85ae069c10d8719114e21bc3a187cf040e30a43228b9d038209ec747941d03e2378c6f381cb1ed5081e00a82d704361c640d388a9257208b4503833d193e0bac19988a70ed22e741038de30e9e563c3a68697092a1adc3668de704de09e41bb81f70316150411c42ebab6a052c0a895a71b95081e40187e90b7a1c844f58ee524e5080e10d850102d70cac198822d002a0bac6828a0718520d2c15a8005067a08cc46a80730406081c3228b9d2b62327c777808309c612343a7906b21c61c5488192331cf615042ac8faf025605ac77042eb866208b400a82eb06960c8415a88d507561d3c775871500e6258c2ac43ab845a0d2c190833d000a086c16b83ab0e3e1c9445a887b091a2cec61181cf0b7a424c301448d800a0d2c101820b07af3eb43a642338696235400285710e8e0554119837707ae500a1d5c1f719322f6c841820b19350bae1958331045a00545f88993067a319c38f8725116e218c0258cfb0b4a3be4954421b845a00544fa8ddb1bba0bac2b385631b5237346e184df0b12086c52d87f71bb210740ff895f1bad0bae6ee8ddb0e2e27d41168015034e0b5c18988af1162220458989d119fa30841a582b5000a01cc0fb820b040e3764271874d09761c5216bc0150ce64d843f2427d8d6e28ea13ac4dd0ed508b600a827d045a35542938d5b1aba1cac45b8863115e21ac33d87191372069c2918d5309ba159c2d296070932353460285750d260ad403987150b76284c1cf896308c21dac364841d1aae257c6ac422d802a149c197857d04fa005402582eb1bd2374c2b383ab045a09d4105912305ae32721d5cdd30ace37a419783aa85d70cbc17588250ace158c6ea8dc10f82164c52d872b0cb6374420e88af06662204246875285d719ec1978719034e3fec44287431baa201c98383690d8e0bac6d8457d8f9a012c197885084fb0054293827c855f191486e427d809620440d388510e32210413e8d5b1aba354c2b38ffa84fb214438c827d1bd2375433d82af1f3109f600a872b116e22e4431880f0ca61cf413a827d0cf61f0450089fd1ba637242cf865b06d216942be857b066e3d22329c72b115e220438c81a71e36546441285671b821f042c98a5b0cb6374420e83330b7e429c32948418e32069c6818d0510823fea428c1a71bba376c6aa8dcd0e56159c45b88b91e823c6a427c567192921062b38cfa907f158c64948258ace369a40cc5931fa12046197832b19c120363048a428ffb) (q (ReplayFast.packedGroup 6 0x2a639194a0814f1c7c3988723060219dc054898123c6455ca3288af073e2204915827129d2087c4c9899d0d16030425e8f6d083a543c34b86eb251e03bca25878f014e0c343a8499d8fb607040108c2a93275494b0d421f8a461cc433b898101521c8c180871f28ca48ac13894e9129e5494b0b89930862080410f499396d607045f94981815219dc38f87310e460c0439288af10d62204a788a19073e48ac1388991133a269c4c98f6d083a3fccae587c8861b260418649a78e460c04915871f0e4a22bc43594f10e6219dc13889910a46267660681c1170902a639183012a560b1c91582b71eaa01349ab899d015226962ba8ed2933b1a340628299132f3ec411d499396fe070460349918ace3c6a4c6c7e51ee624924c2cbdf05aa2f824bbcc8318fe321c2b2c71d0ac925d60928b2e921b2434a844061824a15a403095ca92e715cc25e93850b1642444be47f59a6a4c6c93a42d985b204ba20fc56f083d1f7633c867518290a9e02882a689134a5c44484890fea25f23e4cce503f2302226dc327065a2fca16dcc070652338a0fdd4031f620b2a086d1e3115a1fa445787f30e3e1c5c15588cf147207ec3e482db021a136a393c72715c91d762cc87dc8c031d7430049718cf2581a0b6c2b50516500c18f816d17b925be4b183fd02321c4403944279f7a1a44ab693710bea0f0c21343979f520e5a100c713040102ae34580aa92d70c9c8b2466b8e3a4a4a30ac0270c29193619f864c83c318ac0f0452f8cf6405a060c4bd018110c62b78430867f173429743158e2e44ca0a7c3151ea5022e045814e85fb0cfc335415b85fa056a22ac72108a91c36389870c92cf159c95245eb8ade17aa0fec6f103f915962b294e68bff461c2ff49618496487230ac01b0c2910a60f5842892bb1a1cb0949599f7a04ea1fecfbd07f91bfe19086fe8b83406c33d867519a10e861d085c10bc1255e028935692ab0cac913495186620cac5ff493d865e24f24a5c331154d25261988bd892830cac632493d86562b2249bc32f0662304a499c32f0656338a498c32f065633ba46fc56f11be14ca235c693014a0144120846b04de26f2495c7111256197248ec713058a2472497c38f079b01441e64891ac8e3c6a3d4c6bd0f51140e38a838f0a060f1a3b1c567112113c638b85bf22ae13c43b1416d845204840a5816c8ab3247c6bb41978ab2065a495c3e70c49249e2b38e20924b15a42b18cb092471c4c48ecf6f0401246e45c880f116a1da42a5c27f2a163e921abc56717c5080615b817d0402197218dd3ed11aa1d3c18d874c86ab0d5c1aa854a91bf0f8c27288de9227572c5ef4911a1221d3a486c7350df21c0c3988d1f146e2b62370c32b06622cda2cbc74d0b2e1b82485c32b06622fea483c32b065e33aa47ec7c9115d23ee1958331180123e62b38d3091eb07849a2933691db158c66148c987c613943c388c90b2615bc290880111cf0504016843a91c72cfc4848b8091bf164cace942091b71c7cb0648c58cea2e9245dc3e32b3a200244dc5690ace388a444d38511124a5a449c3e326e217249a381e09123332c6c684651a6d223e38f871d199d222e91195f71f864bf213cc279065a0c9c5fe48839fae3c4483d457d8e6a1cc45bb42b18afa0ac2439c87329cd21d62b48dec90e71c7c38e8ca88bdb0cbc2f6487186620cac5fe4287805a0074143485d862e063ca0f82c890b7482c1ba81950a41215e2b38ca490a315a46af484f8ad22af2420c56918fd20fe2b38ba0904b20945f2867717d1209633c867f19a1204648e910f1b251fde06a820f0fed1d5615b87548fef0d249f647e7a94a30f433c8e288fcb15a465047db8ad22e7a3eac5670ad238723e7c5690ace2eb232fc65f06ed1f36af480148587064416146f5876a0adc0be422d845a1bba329c563194518666078d9303f233aa2f6c331181d16d62da8327065a30022dacc15065233c22d8c68f24c5168639a87311a8d163e9c2858b0fee1b822bfc57f1bca19e4613457f8cea19f461240d38b12034a2bec327065a2fea206c40d079d15c639a873117fd14be1d985ec8a0308fc11d80ef06fd138ea8d812e89372d9c0a88b82889b1c7424d844c89771cd43988cee896f0d64a7d44b38cfa30c2258c67929cd126e33a867d18b1125e199953c892b1a44120448d97a22d2a226ce6d0cf2316a223c0c501b21332213c17d0cad10860be850c881b3d6c2fa43e1841e096479043ab827a0bda189d5770be90bae26084b101b50b66924951a85af0d6c3ed42b1981e0ca4675427998220ca46764271865e0cac1988bee84671374290419789c61c5209fc13f032d08b6078953484370d6c1ac82078966130c06d4203809a3d520bec12d02f907c63a285b10dcd07be38786190a4107b63a286e883970f8431141bb8222058a0bec12b006105c6088812e82d7135425b41598372084a0aad01d0a2e07ba08fc395118902f68ea8e8e80970cd405e4015802a149c02540b38d5609843a5819506ba098c29740ab8536497a025c04b02d600548c68db0809705540b5811f002a012c055834b0fde05c40be81bb01660564a0141bb9b8a30745c981c121dd05f608f804b0696235429a95dd08d105560b5811f002a012c055815502e21c5c0d38dcd1842581c457831282ab46342b88155282a471c0be91e702be) (ReplayFast.packedGroup 6 0x22bc1978731166a19e403694250041030639588b9101e209408592cb065e1cc478d872b1172203c45787b310d60d5c5f28913069a196c2b185bf29a228641998bdd17c20e7c0b680c109be093493c941f2b55042e39588af065e1cc408540d380c201143988bd9129219e44c88c831e36148c42040b58e5622e440788b50ed22d8c2a58b3480c31c8c18080612a56441c7de81a480c3018439588af008a1cc43918301065e034c2e080b5021a042e0858020821b1cac45c880f069a0a148f68cac82171cc478d89150ac62d545ac922b058e10c410040b58e623c6c39588b9101e1c8c18081a110ae0da434980b481a70114030832f0e5622dc3d288af10861ecc10b873101a6263478d8677196a196c0928145029205d408587d927822292069c68d00c21cac45c880f008a1c8c180942503420cbc1b480b50cee269465340b58e620c2c036402180422d5a053c473061901b64c88b5a80c30114398872306021c5c4b2806119161cac33a88af24560b1c4a08c651e36404c63e8c81086208044204061808a1a3403091eb18f9018602287230602080c64286770e62320c4c8922b12810116398872306021c7c39288b9101e029c0228061045e01b42328675065e26448d68a9708962a42036c71f0e4a22d43b488b10e621c5c5468aed0fba2a9c4a5827b13a21c9c36685630d2e250c5714061808a029c38f8725116a1da4391830108d619d4030822f07fe01b41c080b480db0a7c33a871f0e4a22e440788b50ed221ec398872301a60a14a1f88590d9a043434d806d0c5614ca1ffc52307fd02d638f87251172203c48480b487ff19d438f87251172203c398837d01a71c7c39288b9101e24241ff8b4280c311ac33a80450e3e1c9445788810fe61c8c180822f09e218643a8922b2c1a01842b18ce50f92034c6b646198e3e40dc3a8960c89e3148c38f872511621cc438b878f13a220cc8ba446b88d608bc053871f0e4a22e440787230602549491584f08ab3172452144f189e24b2c600447f94de2952235c0a7045e477c38f87310fba26446c685230ab10bd69d28520845f0114391830105ea1c8c11742f5aa56255c883422f9f7a0776a9591070dea0b1a0d2c2c700a219741da935680db190c11783ed083210142078f2d230245fc036847e821b0cec1b340b588962cf2034c62b112501160538723060201a4022810d0e3e1c9445a8769115e1cc40d280b50cea0e040108bae834b1c7c3988d711b2a15a433a94e72456241a05ac71f0e4a22e44078bcb259607747024045821a1c7c392867700d2029c45c880f0e460c0405a80450c3258348d6855d0e3e1c9445c880f115e1cc43ed846b0042238a022d22b0cee1cc48f094e905ea011205ac10d0e3e1c94457886b29e219dc03487310e460c0405a922b034a070430c960d0aba21442358569181111ae391846b2a551866915872304e224cca95857308d711ac9ab41a596ce06945c040b5821a1c7c39288af10d601a40538d77144a02d2232c71f0e4a22e4407922b065e119456d44f1aa4a2de21c0c2852a0d077691091ea821b148c03440b58a520052022c71f0e4a22bc4358a190e2e1cc42df88a3070253c4022888127c622b4278810d1a4101a6053871f0e621c8c1808069202a02d4915893d29d254942b38ad2816b1cc4393922b127901a63918301014e02d40d081dd0c324374322863d08321054202840f07da17dc781806921b1186639183010e3e1c949158677016a22e4407873106fa1c7c39288b9101e47843b194e883bb1c8c18080a7016a068438f8725116e218c45a887b03ba36546c3943f21ba159c3228419080a103c2d283ed1e0601a686b90d500d2204a0eec72306021c7c39886772456077481b94e704e224cca9587550d264d5c026856b847e400412041dd8e460c0405380b50a4a54ac00a8645146a07721ffc32f132102d60d090dd0c8a18f420c8415081e10142fb8f0321b2435486b80b526160ffa053c56b014e0cbca71865a814f15ac30c8723014e14cc0d0832f0e460c0432d90dd0c4e1374199874f227e145c4ea90bc8ad71c8c18080a704061c7c39888f90ea215ac5538ae10cf2247a2b5c8f9014e1c8c18082030c321c7c39287ab115e210c2258a630ad6357c26c8d6091f31c8c18080a70c32080c50587ab8e4614cc398878f0cf20cc441991751e351e3e4198c068ea348ac1384619814e1c8c18086350d1228fa101cfbd2a56441c91582c70dea080a2f6c3b50cb90c2e859826f03d208ecad890bc814f1c7c3918301014e1c9445788b90fe6203c3a8878f24560c2ca9287ab17f50c2e2f68ceb0c320aac1858311066605448df8d7c8f1f029c3a885ed0e3e1c9445c880f115e1c5c054878f2a4a0da45fd827716e51e3e4088d8720ba33aa3a8c723014e0c043468751284a48ac769856b0ae637ca101d52b0eaa080c9ab4751814e1d4438f87230e4a22e440788b710c61b0c18081a12a4a43749158907134223e45b989a31a620d8c1b4927504e61694199833b050611cc3f792eb07da19023a8c68d0e3e1c94457884315ce1d44a128d7109b235f42b58ed28ea327044e189c515ce2e1c38f87230e4a22dc43187a5115a1fa436183011b0e492c2b385a508e648ac67582ab039a359409a830d0242049416489231ae10c360a4919701ce4baa10fc1cf2179)))) (q (q (ReplayFast.packedGroup 6 0x397c71b81251ce62a04734822f0292019c1d08d49056a3ed41a58005085a48f428785930e9a0c6cad883db29be1bf477043a1966238dc92e8e5111be383a19ec52d15020cf429685290a4a38dc66e83a116622a0444587891a920ccc1a7885d0656171c72885932c164f4c40043a18a4a14a429683a11c6d0ece3aa816e874333745988a8111161e246a4833306a2217419585c711923942117c5670f421e9c8d288671a924b7c93a41478656171a099c7492b2901961d78065045e2f4c17c8e730266148c5988de700e2397c2b3849f0b4a21843d1882b232e0fe4090839f1cfa383a099cb311bce01c466e8a7f14f638dc1d981250ad239a453083a5133213e43d08829108e051c1fb83f910de04cc23883a10bce405c1ee81bf038646621d9c5330896383a117c22f0a460eca117c22f1bce39cc72f849f236211ac86e43b3845e14cc25d83b9076512ee5988e37024a379c73483a520224684257c051116600b409743b99c6e2cc423291fd24564e146a48951066621742e395ab1ca108be11784af0a4631841988c5f1bce39cc72f888b0ace127c6a483b91d16259a257c0c10c8908be299822f0767496c66e422f9c6e2cc42c593851f6a0ccc42e8d4929220cac2e38e5080cb08bc2938a790a562cbc17f83b31c6a222c3c48d4706a2217492e8e4f09ca164cb05855b28fa4064247806528fd11ae9198fb88773127c91983b91f723aca117c527045d0ee69198fb9093e3ac47cd40c1a20e1424060422f8a560bfc12483b3045e2c447108dbb1762127c2d288610f4624d48cb422f8a560bfc39782490e36222c1178c9b034e27ec00a8b991a021e24314846506560ccc6ef857f28d23b72117c52b05fe222c124822f095e12ec1dc846b164e34ec3e9925d1ee6390a25dce55163e2f141d28497824a01c4838446b892e11ac1958d34895f314c4a8849788d6395469a873507fd11ae38d849f0772259c69d422f8a560bfc445871b0e5e09243aa862908ca078c1118789066608bc339867d18662abc5ff926324ba46f2117c951045e332472b8d35178a2c4c3f58edc845f127c4b38a1d16ee35041178c7488cb441c122c9570599075633d871b066207044e8824503a90ffe38d88a710de0e942f0870721550eee24f896687670bfc9c843af9b3e14b42958d591b3a362c24f83af0766364c5c48d8b0ace2bac2d288610f46465c0908125280235d21d9cd591b3a362c24f867b07650ee665c93fb14a50ece38c8d8b0ace35640d085a512ce217c6778999056a35d45758d5900e62e2404180711f0a3c321d7cd9d098e35646c5849f034237ba1c0c95f0d3218021becdf50abe37ea1bdc56318590d5e2b18d60861b158c6b6430b8ad2158c70a42a98ac62eda128c32f128109262b4892682d7210c0b5422f839e3a7a0d2c4d50349080e26a88fc83bb1a4c16581dd0e224b8a0eecfbd0596094438893fe839b0b5475c8121073e0dea0d2c7170e4a22bc2df873111460aa49f4416f8c5623d20b6c335209e293a0a6c151119d051627084ff0786195a09ac49727d904362b18e3a82170314b3e40d39f7a441c16383af07761972060c9591f7a25bc16584e10786197205ac73112e102a61d9865c814f0804164406d8c6a1de2030c3b912dd0086010806116c2322439588b9101e01b49658be880db00840308b6119121cac45c880f116e218c4bd897f0e460c040548c752b0a0d34199824906720a141418cdb095e080c76987ef199206842ae924b21ba1694320847307da4baa030c02100c22bac054952515b1018638f87251172203c0108061014e561419a80a900da4b2c5ff40a78042018449b871f0e4a22dc43187a5115a1fa445788430fe622c45c48c13015212ec67781cd018235d426c8d81014e52440a594e32b69029e0928569139627243d987171b1602d44e8924b2aae053405340c18a46030438f8725115a1fa40108b89015233bc0e682ab0976018460989cb139222dc43187a511621c8c38b8d8b0ace492c4e885a51ace04d4239830d077a14940908ece818302a425d802100c2304c5c489370e3e1c94457884310d6364c40881c11322178c6c587070a4635d42b489ce816b46ac6c540618e3e1c9445c880f00420184054806d016a0304a92828b1a210306010832f0e3e1c9445b88632a4a196c19987f4816b54941be8d4680db54945bb40618e3e1c9445788430f6600843918301015212ec4988cef00c235d42b4812509b213e46c0839f220e364c48683a51b3a359c6ac868d0b2210c425c90750aa101864e6872300c207746c940618e3e1c9445687e91712073415580611b3a19ec4c88d8b23da359a030c71f0e4a272c4e689c9171222dc43187a50d861a34a128d8b0ace492c2d2813508e6359c186812112460b22022cc3f0e52311a010c731008a008455b8a8900c22a8c19686792bc63c6c560884f10662aea030c04500422adc39588b9101e2a24030837d158901860228021156e1c8c180832f00c2080c56040618d1a1cc433b8f1b1322213ca128abe8043011403080d3065e1cac45c880f004202d4965837d17d50086069872b1172203c02280610e460c0406080212596011403080d30e460c04060872b115e210c3d9832f0e622f74036873d10662f7c092816f083e2612036c6890e5622bc78d8913284a0d5a010c6890e56) (q (ReplayFast.packedGroup 6 0x16e20dac02f0a460bfc0298645038a47b451e82f9058a1d4412d85ad0336066499885b7252a118c13687e3112606d40f7904d0c3909b63228015075e09b42a5827507ea449c114918a84eb44bc114919284db3c6479a82291d8d096e162802f0a461d5417f80530c8a07148f691eb147a15cc27f82f906ee1d8c3f18015075e096c109800708b625f212dca3d068e0d2432c8402838b00bc291875505fe014c32282f9120a0f143b187e3037b17e48764053805e0a2c0298755005e13fc17c81bd0596500c38987110572005412d83e10f1e084c0e281990b6e16ac376865f2b521f8c00383ae84b713fc17f82f90c820f2c12d836d0336066499385b32c9a3b4c307861307d209b212dc38505fe190417c83770ec64afc12d87450fba14542dc425b870a1d1c37585a70c1e14820dec053078a1d5401784ff05f20b140de825b002a0f8414381c503320efc2db8274838b1e3c10983c506be1d8c3f181c487c31a04843425b858a13fc12d90870e8a1a0425a87f7231e0f84414811112b616147a643cb8d023b441e544039052463c107858502223d321e5c6810d521baa0e2c5f91e96449c8c581c522ed09d63dd865f2a6d09b610981ed84da036a0dec2ff0c82541401740538a4600be17f8053005e05164198532805f00bc16582ff00a613fc48e853281a31184a0987ba815f00b41e5402f805e0bfc974402f85fe14cc02982ff005e0db48c6846b0c8a238a017c0530aea04b44b184dd058a13fc17f837725b2463432293610ed6484440b8015069600bc0be8431015d00be34292810fc600bc0de80d101e30e5c3dd40d188b64e640038233168644645a640af89ba04b44b182c509fe1dac40b87e30d0a19cc0be886108b60e543dd405389fe0bfc17c80af0596500c389871105720adc299813b002a014c1b685d324664c9c46386af028a034478385051ec61d1c1068f6301e21ac2068c50d0e8a03420a2c6450fc61f147ac91b7232640b483b925122c5034637780d10dd5014e17f80af09fe14cc029813b82760512029c0af05960be415b86af05fe14cc38880530a0a1d1c0f687e30c8219143ee822d8a2a291a0f6c0af05960bfc29980530a0a1d1c3399403002a0ddc15b81ed0c8223d4769941512724914370857d109d07b617f8053002a08b405782ff0a660be416582b70d5e14143a3871101e21ab430f40f18fba1b542044053815e0b2c15c8377257e0be415b86af05fe14cc38887130a1a1d140f687e30c82191426f80f100a507b617f8533015e0b2c389850d0e8a0be4a01801506ee0ae495f82b70d5e1c440f684df00a603c4116c4c70c8a2322078c22d01e21bac307827481e31c9c078840289bf0b2c15c92bf09fe204426f41ed802a19040f688f5898e232687a87c59742127c5d341ed8c821d1437781ed2a6a1d24078824107521f14409481192560f9c13ac749046502be27f82ff058a02bc1b6923323d214cc9748963025a232415e881104ea190a464c9631192238e00a874f11b314543dd48c984ea1902449c1e3036e0f6682685a4815f0b1427f82ff0a664ba426e850712c604b444983d906fe02bc063896f1da61dac32280152cca1eea449c2ff0a6604b44b1850709ba4ba41bb82c509fe1dac2858817057a224c26380150f7622ae1cb904c912714cc26e8377282a3d8c3f18b3d000e4a04a3b947490c30bfc41492452c8e1b84427c007108f2d0c4c88b4c8a17190c3208a630a162042420c485099d1ac63f188128d5f1d8c2e981de8cbf1bb435786b101b6066c07f44b5896a13142db86e30cbd0a4e3a281ed0dce0a4ca0588aa90572544a32890a90530ad48c787f707b5204641488108e4f1b64a0586250e4e1d8a414c6892255204634485f30e22173440841eb9f2e07ac4414813800e2cf215ec21d025a0af2408c17d05951ffe86790b52542431a3d3c7a716051fd6ad8861114d91f7636a96448fb73c4c5c747d9abde3f241b947a18f423c723e4cf27010d1eae0a480148dfb1b7c372940b0dfa0de20a7c37306f20efc0a7823883570a5c3469407035606242e99233033e150407d823d26661baa3d3c49f160d1e961d880148f471894aca92c506e51e868a483f322991e3e7b395d11201096e12d8f631dce3b4a1d7c3af150d1d8e962944106ed1d8602884e28ea30b142fe472980a20f2a1d7cb4516920ebc59f47278dbe1bf690292e6888b1114ab4469b839e36aa34ac9511121195e016801d025d179e08c86910bce1d1a325c05102e1186609082c50ec118064aa88a08bcf55e4027845d223a583c9cd80c5132d178eafe83311549174e06287fe8977131c25d864c8b4b1eec00a457f806a00cc001455180a20b322a5cfc507ea3f0227fc2f91e4e2392278c0fd274d138634a91a308c50ec68d88f3d07ea46820a4c8d9029252bc79d40a78a120ec405344df85f2195ca0188e4897702fc06684ce87f328d416643f781b2031c919864a87730bfca80874f06e603e493f43b38e22174c2ea817d05910ebe2b4812507430e948158a24867b07e4621422fa3fe3ee41bc4149a6b60fbc79b40658b861a6422a4005875e0014032406784be1b02002c52d16620cf40028bd31cde0be466e81cf0a4a38dc4968d4924ba39442728593227e1d3c1b6836b2186106416f40058a5a0cf417c85290a4a0ecc3c38bd31662) (ReplayFast.packedGroup 6 0x441406081bc814f4e1401fc02f2722029c01f802f03fe4d7c2938245058e0ae438990731d7e0a5ca0b8373247603b40c481f113510a5e8398ebf079507fe01780a70a4e091401781ff007e1a3c88241ff805e029c48b80a7005e07fa117cb5916ae2a2492e8b4e83ff1cbc16387130e220ae41dc8351028209b428a81fe84031a1493786c8814f496c05340ed898203b423140879e4e3f5404341f18e9202ac2cb41459056539a053c533007e00bc2ba935f014e07c40a294130aea07c416682c7106604b412d820107ca08bc23084630d261a1427092c2828b0f9c0a241f19e4e07c404341458766080452140a7805e00fc2ba935f028a190c26e802f24560b34163883312c6088c00a812d0e220adc01880a70f760e74215822e828b15d49af814483e31a4c9374145858e20cc32292aa807f496c01f81f1028907fe307874a83e300bc28a872f0a4e0b349ab801d09a21d2a0a2c02f007e149c0a284c70eaa0914357829703e205243ed41f1805e149c122872f0c7e441c1fb82cd26ae1f84163871324561d5410986af002e131c0f8852726ae0074397863f0fc210ec0a48b8f1b5a07fc3d64297858e1c4438985270eaa0b343d18297282e0dcc99882d2852f0b342939357002e0b1c389829703e3097c397923126de07c407c928b2a020b4e3a48520857b0a4c3dd41b58c86131c3e2917b239e06d48e8403f807e14ca14bc2950f5106d63288ba481830b1c88f82b7258900fe01782cd028a0304321803f005e04ac0da805f29360b1c37a82bc836b05140608643005e131c14b82b5056e088c00a817d036a0e2c1d840c1805e0b3401f8145005e57bc16382b701821914099911f124205f2060c2c7025a57bc060949b05a61e2201fc03f0a650b4e32e82b92412204201fc02f007e48cc1bc403f805e00fc166413387ce4aaa01fc02f007e0a5c15b812b028a131c017817d0266190c0da838b057a1e920dac6430256142415e81b482671c4426e83e72556142432295630fc20dcc21e8133062e18ea14bc02f058d00fe05f80c9007d05160179391035600bc166802f028a41cca0b92330e5e18cc37e8527058e1c4414b964309c50a5e01783c50f55051692d814484b7154435241f1a416216c2c08520828b05140d5c29b052e1f242334145a4b600bc1b983d3005e0dcc0a2853306f206242e981f109ba067c05f923323d2150412d8515072e1d2c52387150d560adc7d881ab005e0b3428595231025096e26e85210e921bb437586890fba0ecc32041f1a6624be20a2c02f111504a628a901914b500be0178129028a0dac27f82ff270a4ba4299891d0595051609482ff03e2112c0a241f182520bfc0f891ed0d2640320f8c02f06d60d1c4718129005e0dac17f825b246207c212dc4bd04b507c69c291fe825307c41498129005e0dac27f82ff07090a4e28486f683e30d1c094802f06d613fc17f821d0be2173c2e6817d06d904a601781f1078a148c28283490e8e0be41b88509068e00540948297046e0fa44948eef0a320f82094c1f1078a142400a802f0a4614141a48371068e04a428c829312520fa2149c02f03e20f14284836b02521464a01933f12720be41b887630a0a13741e48347282a4064350892905a607ac1498a88825307c41e28509005e0054291850506920dc41e4834706d604a41f4932f12510fa63d390f4825324e428494030a0a0dac1b882f9282a04a477783e1850e3bca094c4dd09de08cc7c386a1206224a41698ef30afe04a481242d39f9e571c7c4429391060b4c7ce41f1805e0dac1a388e3005e0dac0f88297270a131a0f8c02f01fa0d1c27f82ff09e2233437186dd03e20a4c29984450a0e1c3416543cb8536119a1a4c6e3098d0d1e17f802f06d60d1c1a484ff070b04ec1b641eb83d63bca1a4c02f06d60bfc27f8347058a0d241b6d3850a650d2e42184d8869315642854347805e0dac17f86410fde1912145c60b20990a1ea1e90f484b7463429941ff8d36323a0e2c34b2a8904a60818128836b190426385a480a71744521402f805e014c2258053005e0be40da8a09038a148c1659403043a1d5438885e712722414109852306ee1d8c19983170fc652440f6c00704b5071602981b5005e148c37b85f5268617c43a2870f0b9a24141bb92d9038a14549cc85b8838b162c29041b580a600bc27f82ff05f2148c3aa81b50c8617240e282cb28061c4c15c81ff0bce084c143836d03360664993964d0c1e184c1f481ec850f0714017805305fe06d432182cb0e260ae42e48377257e09b413ac60f252d09b6099852083ff1a0c3a385a72bbd071602982ff005e06d432185c90a461d5427f82f902420b1437b87e10be617fc3a2871509c6413426984e509ce143c026843f105206ec48282130bee148c1af87630b7212640ff80dd038a0b7c5c88a8f16d249745c941c5838a0dec61b872b115e210c27a8985187e255446d8c4084b72a1c5a08b3f166a1b842e38b36838b3aec16f81c507e23cfc8738423210907163ff90c703f22e920dac689036a0b2c389871105720e1453185f30dd6169c2d9816506ee4afc29041b58d12148c37b85f30e1e17341c28a630dd6169c2d984d106ee4b642904053805e0bfc17c80530c8a071451e91eb23da148c3aa81b52806005410989050a4615cc3b187e3075e001c22f845b11b2))) (q (ReplayFast.packedGroup 6 0x36122e3d329265d16d6a09880089c31aac27082608b5b34fc19a8cd48b571ccc39a8ce68b4f0cbc83c88a88b2f0cbc2c787190ab5163e1978e0c8847199421145898e1e4a5c9c2858b0cc60e442908529072d007619492c9003a40e20e4c59309ca147c3a78521031e07222c2c5170a3d16067cf8fe08ae31c6c6f845618b5a24422adc51d1b2d155e7de87388a971cd43988d488a8f47d4940874c8a3b391c69f91a719a9132e95f84ca8a1b0314285c35d07ad10e60fc876e81af22249c2858b01ae4cd2106caef19e6361492e8d78803b1d0c964880f1212300c19a8bec8037007400d86bb0d72083421c866e89ff13a428e92bf0e9d06460b0818f03221d3a1b3c67d1c21020e45c880f115e210c1b3808289eb08c4333846289e32574026828c89d719eca7444e78e7e54246f944e1a6c61d2a26fcfdb1e02050c81d44db90ba156a1dac37b1e3500de01b860c870b0ed40be430b870a290a158cfef1fd90516b23814505620c2a260c80311510ac63929465115e21aca148e490ac238ba13cc279056206d478d427989821bec37c871d04f20932260c725292622bc43585b50562519c13c430d861a1caa25ec5bd0c0512d639a8d12888b1cac38b830d84e21114186846112362a12230c5690ac630e2222c8b111421ccc39a81ab19ce246c5fb4023888a008a08bc6b72bbe185c3a640f784e21184219872529ce22bc21881172a4a03da230c2710e563c6c4578431022e1182235c7330e6a116cabe8d2888c32fec33e8d3c88b71cd439981ab17ee2424673443f8e661cd468443e1a9ce53a438e8c7285b71374162812b025a1b2a151c56d0a4a206207bcbe50cfa334a041cd7f1ae613645744023804603f416d8d0d0e6a21d478d402385b6008421f808315aa31c468d80231a4d020e07b830b0e6a3c6c04183e1044a0a8a1f0c67d07c22f942a38c44888b03f416d844508b61cd4689873519c61be4392873512362fca22fca371599116ea849620888b21443f295250ad2341a21fc5890eca155c3a742db804228f416d4437886210dc33e8d3d2a4a334a21bcbfb2a4a2f9208bc67b022e3004a928bea88671c7438f8ccf0df21c7438f950919ad07f6a7387330e6a1c0c51b8ad081ef03dc6b8812515cd03de2188d711afa2b9c0fe8f468107020c07b4431886219f433f8d948863305433d8c0e8857410c7074423a31e0f6c06a820f2c75102669182e91979100e0a88e4a87ef3644676867b2bf50fa619388850e86201c3fd82e887cb43bc1be43e18cfa0f8461e4131826231721f0c12501050f4e19693d487972c744428ec11c710f2628484ae878719a40a18eba878341343dd43b984fe1dba1d7cd4b19be2ccc71c81471ca50e765958e2d1c8e497469f43799a42049456d4087810e318c33d8c5686530ca41bc438ba592234c6c741e980b207a40de4083810619ec5564385878617b2054c3c1015109d6781827521a90ca6194832d19e50de66018327182d0cf671b833d1a450db6144836d1cd50b6e26d82da86db19ec7084349ac2208ea1a3c5690ac6386a186c56906190be6a638946839314540e442d3a3a636c2151ce451e8e38aa14bc7190e362c32144c67b1c0d09d61f890d6849b1c6480742479dde4ca418f4245a9e2519c737413b8e4a04ec457873b0e661cd46558d2683ff1ae4a5d41f18b26582c2758801086e19843b341ed8e661cd469741e98cfa19ec5568bfb187a4974622405980b2020a0decab11802310492e8c48836b1ccc39a8d2683571ccc39a8d2c833739cca0e8e6a82771c94a7388af10d604ea0a7c433270504ee485946710e104c65968e331c9a0cc415140fd81fa19f433d8c2e81fb381433f8c3481ef020c55840f59c72394c6a5925d1665021e33e867f1cd5020e33e867f1651016633e867f1a7a38ac92e8e44805f00bc043859b008e0fe451a80832aee021417c84ff28060b2c291801b0032007406280c3018e037407980f501ee1c4c388876302824ed41bb80fd2b7a524494b858b0b1e25f429092070e8a0fac307866f0be6005402c800705120ebc09890d1110607a4123912d2132407c89840a7946a0b2a043c02f010e0be417f9577010a28d404180c5018603cc07a80f70596006c00c801d03be05043898711014e0ddc09d86890be504ee063813b0c820fac16986ec82771ab4af98a46814f021c0178a3528060214062804701ea0b2c38980fd09fe0bfc053813b0a6503f611c82410d0e5aa2053c2f905fe00bc51a9403002a191404280c30596011c07a80f3010600649da87110e26050400d80c503be0074063957709fe08340038377014e0fac2998521123a09343a48945088206d4076d0d1218607a485b40a78c8a3dac2b88c53014e434444181e91f2d029e3708846810f0fe4017403f9966331c1d08cc8805f496c01f802f014e03b404383790336119a076c1ab014d030615c8140814f00fc01782cd058e029c8f680c106f20efc1208687029d030601f80a723da00bc295852308ca00bc32283c50182491a053c02f058e0adc3888713059a48ac01f852b0f92029c1b983790fb20ccc42e924526624a54a48964d04b6148c07685f104ea190a076c645223e07b2053c7c9005e0b1c3888713059a00fc91880a704ba0dbc15080c301fa148c94b858b0b1e4a2c4be84e30ec214843a2801d09a2) (q (ReplayFast.packedGroup 6 0x8e00d827100460e2415187c120a60df439a8ce3053e0c0437143898046006c14f827108d60e2478d915d1af6149423083010c8221621c4c02308d609c433e867b07c20e245f38bd90e3a156a1c4c71704e21c7c8f188af115a22e442188050fd2203c8d68bef18163024608893f0556054492e84d505aa073c4e388a3024e048c1c4949e87c3118421b437d89663c6a1abc37d0ca6585c3358356849b539c37d871d111e09340e08be68047006c01183e105461f3c33e881687c30f842b9872687c309c400d80230cfa0f8439a87170b73228445894e924e22d7a2b9c01b0a4a118418081a10c824372230c5cb2c2a0c2c7af85250c850f86b0b8b6f07a71ccc1f0402384e22ce459a9003166d006e0c7801b0cd2148c0c786670e3607b41a3938503220ccc94b95a90d2e0a7c01184610ba6151c13d8e0b07a633cc6468d85039e054484e446183da2d3499d8b8c8047151c1b3401b831e148c138884f0e6a006c011849908c22a14112854701fa539a230c84f0e6a1c5c94b8697031e148c138885108c24d02011c58b1222148c4be85730045006e9c28333003608942dc85470e4a22b445c87e9101e0ddca9e8d688b7308940c7852317662ef47a38a9e8037213c39a8717252e1a5c0c7852304e2214400d84612c12228413d82851162478c5ec401b90a2213c39a87170b16244494b8697031e148c1388727003615cca6d85b8803709c44288717109e1cd4291818f0e4e228445886830b964e142c593350326244494b801b01860c0490b84e322de49c454d48518b164e1499a80c3252e56a414f867d10a214a418080850c86548a428c18f0a462cfc5a08b470e3a3d1c543484fa70a0ccc4278d4318022de46789271258e54f2427c523031e345c94b869704e2213c42887330b5634a45b7853718d9214638b88a1116221448f18bd718ca09dcb0448518e2e2cdc1e98b66909f063c291867d17fa2fdc5fa871d1e8e2a92148c68d0522098c11d4847979233346c78e250e361eaa315cb7b20a2352c69f8ef119e505360a68b648bff2f4c3d58cdc814357a4348862b236a17fc96a854f047e0d24050911c829b2e340a68bbe90571c7c35048299c6a393c4ba82d48c5718acaf44819a4ba37da198c33106562fca2e6ce451652136471544618e4e24942308a850e3e173240bc2711e363c5c39a880f166e24245b3445b84e23c6c78b880f08b5169e0108c5f0a962d345da8b8d0ad2169a3f2c54b04f64cec3f2481398c6352c7398da11ca607e40a8827721451f966798d9f0fca3612408c5bf0fff070412647f7898e0b4c75547f5853e2d345e98b7b250a2efc3f2c1f902a2428a3eecb3716e202d45bb47d98fb231a23edd1e3220250fa3ecc725116a21ec687943f1a251b466908c6b287e3472331cd151c1635ac3318df68ae30084abd806f0a96197c260857105d32214454880710ee4ae417486d0898335246918d4b0e3619d426047a5860211920cdc7a51a7d05b638c83b9110a22843f5880710ee21b4368816d033513062a58d451a9241446a584c1287d01960328d3e8b5b57b40f140659cd239ac7328cd50b5a01923e4ccb5234a32ea3e3c7e11412103c32147c5a3521f82069ca090c860c0406947ab866a2622333c6671af11ea633d8cac8f4f19ec5d18d690cd638223d2ce47179a399466a86631b2d1b5636a8d388f47068484646d59b1e38fc5e481510da905160e0867f02891e3e3f38677024a2aba300ca99175e13645dc43818e2e591c8ae8725115e22d4458884310f61e24a73860111f621c44a882d507011e268de82d50f8d0e062e183808ed709dc7cc47678dfa367a365c06f048a1c6c36547658d06078c3fa95668ec712cc352c725115a22e43f4880f25960dda34dc02119ba1a946cf45d38d36305a1bbcc151802316cae78bea808b19dc022410d9216043478d42679cee0794133837686e30dc42e9875183ca1f8a393c5630ad22eaa386ce8f1c151bf613d86990d9a225444b888110f2121ca1f8c788deb21fc08d8e0a8ddb3a9436546e3850a3a9a259c4b30cfa2f745f9866b180d1b566668e5b12d634e2368c021191a366c6d0943f1b3d1b2e010854b18be0072358c367050a0da46f888070e362c4c68a466f971a19bc5ea46af8d1217cc7f58f6c8d4b352472886631cdd169e5e98bb516ca2dec0fc871b0b4d021e6b5919f010e07b47038719003903de39e80f68d4310fca73469b97da31746018663189519be5e48bb5169a2dec942871b0cfa3e62334ce531b422f547388d4b0cc6337a333ce1b197a38cc5da8d230cc705444b545cd84f629321bbc5d306ed0d9e1b38c36821b159c08643e59bfe0f946fc455b850a3fda17ad2970b160bd2194c3290029063e9c29491031e4a6a194c32903da467c2ad87190b99197e197832b19e5051e5778c8d028e33ca32ecae71afa33ac92e8d708c3b35dc6788aed24ba360a2cec49f0b3a227436846138e661cd456844418ae612221dcca610cee3c8a122cd23197a35e46218e39067a0ee20cdc2450335071e34581c7244a4e5422045ad8b5a365a09fc0db0eba0d6c09f460d862a021c13881ed068e03d41ce81310c1751ec45046038d1e1c44799865c8bdb09bc81045e79a92394471b925d1661151e51e80d683af151c0eb84e08b9b021c00e8cf31b1e0eec6d04147828e) (ReplayFast.packedGroup 6 0x197c9c28523031e0ccc18a8347259101a60438d6b00ca021c144801b01ae152c32f80691bfe18ac094831517521eac65741298036021c032806901ae051c2c981290ada3eec11941478cbe051c38c851c828f197c2a582890c56051c1428dff110a2254369852505a5051e1448b65179a2f2419a912881af174435b8117286501a6144865f252e148c0c786970d6e48dc18a9647110a22541138ba880cb021c00d806500d233cc6cf867501ae25a40708d5d1af21c6c07b83bb1b1d03de9c2818f0666051a06bc08700d235aa069c27b182d01a604380650036034c142806901ae03843d286ca81af197c9c28523031e0ccc1a391ed18be035a034c0d3050a021c032854b0036172432f957b01ee37fc0b680690d2204647de82d306161b4ca078895113e1c6c3f9880f081105b614286cb053e37fcabd854b0b92197c52182b702de1fda07bd57b0036197c9c28523066648dc05080d78a9647ec38d824481a7021c032854b0036172432f8bd30cea034c06b80f7179204640ee856701c20e7c09086a31769035e29187a50b4d034e0438ba880cb006c2e486b7022e29b477680650c49021e00d80210ba21adc08b8625286629b47768065803a008e011826306ba030c15280650a2256f2032c119089e1252011c3e70d6e3bfc2e887fd0a36180c38a401d87ce1adcacb401b8046197c00e80230cbe006c043854701ae068c0328d9719e6366c6468b8d0e3219ec39a85bd0e420aac8fb816d0f8208846c284d51af10196011801b010e151c0d180d70d26197c069854b077218ac0cd80650e3217fc45385c50d320ba466c41a380de0a8c8cf419b979e2f245e98bcd0ace1a6438c85c5114d035e09387a481a7021c2a380230cbe1f043e2919f0daa07b40cd87190cf61d0c31587fb029a0a147cc4087804635ac011801b010e034c34887c701ae049c2b88cae824f0184321842681a732bc144863d050a034c6ff866305460c541808eb50b1d034e14493850a46063c1999237062a07b459140879752008e38b80210046478404380d30a8e1f043e28221024e36646458cf11b2a360c6bb871d24e216f410141279136049c66b8c771306261c6658cd3198632ec38e927109aa437c7fb865b116e401414182730672218c2bd92eb2aad049e38f8725115e22b43f987e9024e068cae78403119d068e38f8725115e1ecc23f88b9101e22dc43188b510f6210c69b8d43135a34846968a1509aa3e0479c83692aae0cec4b041279cc619ac69e40d3810e008c010801b0f8e35a48f080d31bfa12d4656871f29d21c94a548d132b9e1e9c73140d3a3c200843439297270a162c291818f044a1a5c35d9335150a06ac39280c329ce22bc45a82a504761fcc43d81f701a6048e3d48cd281a7476c6a18a151a79021e01191e100422e2c5bc8b63010e1f048d38bbc810f2e9c011c0210036008c04380d303461f043e285ab1af618f41108123024e09444bb412780421c7c8f183f729ce22d4483887b142a1a5c10481e306021e0a091cd7b0b561c5c33d888f19d635f464289c31b2235c47a382ab0e4a073c26a88dd115e22b4451812702461fa43af42218f8a18f419441a381a6008c01087c703461cd467141a3a2ea24cc0d18717114222c48f19271190d034e043802300420a1406987c10f8a18f4110832922ba0d5c1978f1a86af1ccc39a8eaf18da39dc1bb432989ba1494180913f07f2447a110c2850e7e19ec4478ff681a7021c14280230042034c82987c706ce24cc78d86f9087e088452640d3810e008c010801b09ba0a8c89f80d306ae18f41b3832904a20df682c83d318d90ca619483778e661cd475081cf1a510d9e33d908f1c0219ac6534087804600840438b51170a2d9c2b3873506562dfc3e284eb170d021e0118021010e1f1431e830103424372043c32f16d6400c5aa4023803600843439297270a162c0c791ed0e8e1aec99a80d30aba030c31e82a50046021c2d58c7d03460ca638f893329cd068e33d8d64810f0a14180918480472e8c5bf832f10562d5200dc01b0042008c6318cdf1a962f546d08e7304ee10e2011c01b01ae008462f80f70046366c3b38c168047006c06b802101ee0a7c14286cb05460c048cf86ec803709c4011801b003b40e47388cdf1a962f547d98da08037008c00d827101ee068c04387c1233e1b540f685d304f600746798d9b191a274c4eb8d8505561c841948d790e36135484588a1281e47dc0938123108a127c9568eb886531f04011801b0a4a1184194401d8036008c07b80870f82467c0d1801d0036008c07b80870f82174c13d81ed233e068c2308596810f008c6b5801b004603dc6ff808704e21ac200ec66703da1c6c00e40878036008c1518461010d068e1b3867d0f82174a07bc29f169a2f245b28b7b250a2e3433e83350ace240c74381a31d51008e00d82710e2e008c1be83890f8206ac07b8377114223b41f08d7a81ef0e243e0802306fa09c407b84371b3210c46bb8c8b1b0633c49388151055622bc3f988050622271c0fb841d269910de13883e119ae2fac38e82771fed0f8638f86a481ef008c1c487c10356118407b43898036008c1be871704e237f41c483771012228439a8c01259633c21bbc71711621fb493883771cb2350c3b58d988713008c1be8cad1ad21c7c3b1437d84e22e2c5bc900316c5))))) (q (q (q (ReplayFast.packedGroup 6 0x2ffc5fb8bfb034a2fd202cc01b003a099c01581bd032200bc292806501ea1cac45788b710c6050431e884302da06ac8ae832b0b9a10cc043819b00b20284661925d1589028619588430f661c5c0b58e4b1c7a2ef458c81cf024a1814aab9267249e05d2043ce191c622ecca628cba80cb006c00e8267005606f40c8802f0a4a019431e81a3031e05a2032c01b003a099c017802b0a4a06f48ae819106be021c03280a0837b1f0403741a3837a048c0e6816f0252073c850915102a22c6c09281a2839b32f45da94c51c3506f66a28b7b18f2348c56e81cf024a45440d1cffd21864a0c1b8418f8656063c39a915d0e56542478d8433115e22d445b884310f6218c30081a3197e3d1c56041a383462c94a628b1483473d1c51b8e411c761c1c93986c52aad063e8ae8cb70e4a22bc3e491a51c4e2ebca628e1482d34574133818f04ce068c33d872b115e22d4421887b02d22ad426c8c6c82d3210c0c8871f03fa1cec0de81cd1e8e0b5456b8169299d07366928d29249616f49fd9272837b2dbc7a38a8a8347223c56a8f471a4d063e5b68d1d1a3231ac3c181cf2496430c2bc8a488283006c00e8267005e00ac29285b1010e06448ae80652c8e153c0a080f50e2e1cac45788431052063c0de867911f622120cdc32b132238f426c8b20831f1194992828f02e70dac1eb416d9a5a34841bc82d4828300bc292915d06be028605080050282048c33a816d0e3605bc09487af287d05be550925d177d05b633a8cbd176a386c0e7943f02a221dc7409012828335145bd8c791a4634bc56e943f069621da050c02f0a4a1a3c0a0816d22ba591c050416d8cea19f48ae872b115e210c347816d02de073458b416f90861ecc39f81250f1241d4abc416d9c2e30fc3da812103b905365d88bbb24ba2a720a0c117029a1cac45788b5108621ec0e68140829b2dbc69487db18d905063688b6c822f2b646958d1f05ba3502032c01b005e00ac1db87e08057006c017802b00ca1e1c1f184e50b261d3caef88bb0a420d44473406580ca045c0a08d14828f0f3416541419be2206458440d7805e0f8c2e886b72bbe05cc3a640c19c8e38b492e8b2a80cb045c00d802b0f0e00bc1f180c12bea4aaca66843b01ae01942c988ba81af1d5425140c1803600bc01583e300ca13942c9960b0a421d3ca6f81930181019608b801b003a15dc3a380650ce6414c39a80a186563c6a032c01d18d21c7c8298d0708be1354684402b8036088c00e80650c7a045c13380a11752345406b85932c1601bc3a7869706660d440158e0b195e073c39084e50a420f44303887d0eda3b7206bc1910246035c09dccbd0253331492e8ac682473934596925d1c65035e0e780d72141045e011801a81af05446fb40a18036007403287170046414c05084b501ae1cac45788ad0fd2344c08b85930e9e0ccc5898e091dba048a08bc01b003a008c0508d130e5622bc82987170aee1d1c3398b128143006c0328023003a02842c9960b0e9e1a5c199811680574ee40a0802b003207c208bd053025204ec08b8c691a1a478c45a887b142a343a09dc67b211e2c146f6888f194e380451b870708a904a68298ba316d6045e39a80f7865621ca050c01b00ca008c00e85770e8e03dc339843f20a621cc08b86870142414c38f95fd0fb2344208bc08b1216255438f91e3027622bc0e088430bc6136461640f7804600742bb8747045e1c7c33990532bfa2daa06bcdfd16f22d8c1958ba329d1028642b8c6906560df2034cb6f16e62cdc3998ed480cb006c017801d010e05bc0f1822300460194037854f0aee06443a391b50ce601a45d480a11ce239cc7298c6319be352c0e7815129c102865d480a119b2337437e8bec81432ea435384c10d4e152c6ff8e0f186e1bf40fc8e330dea1c6c4534069803600bc043816f0446008c00e806500de15dc3a38673236a01a46fe85a111f6028466b8ccb0aca32ea050c5a129d1021e011875480d3006c00e822300460194037857700d21d1c8da8673010e21c44a887db01170cac9534087ac8e414c78d406f89ca164cb05874f04d61b047d4848f145d01a600d801d0446008c032857d118a414c38b8577236a1b842dc4065805e1a0c2e587470aee139438a82b70572177c3f040238a4a00ba00ec529005d006e00d806523c2007406b80210a960ee481c8da11cd61c648368e610a4601a200ec01d00ca47840118cdf1a9636843f8814b02a20bb47294069a072063c1d740238036007434785c900421adc08b910914da008c312401d80ca006c0348da10042007406b406980ca006c03480d700423842034c06523c2006c00e80210a9655ec81c8cdf1a9601a4730906d0fe21c6c0a581511c72569c729406980ca006c00e802117aa4a5c291818f0142064414f91f5102500762e486b7022e3bb400e862480cb006c043865f00ca035c2a58069077201bc6798c8d171a367c6cb82ab0e32022c8c488110e8622a44538c170ff6213434985c5028e35e407b88df1b0903de0a883110ca2271a045c52301ee35e2037c069010e019400d80d70772152c32f81290c56051c18a806f0bfe22143a18807112a1ee43fd814d050a1eac423898b19aa32f4408836522be5074a0786cd066e0ce41d383a3037e127425285a301163de20a6cb65029a107c46741478a4a0c040d082ae8253) (q (ReplayFast.packedGroup 6 0x1492d829f04e203dc159830f034618f40e681050a660574aa885930bd6045c07e84071e9d0576002925b22ba05740f4845b073a19bc0e081a4820b199431e829f04e20b5c94b93850b1614a40ff941f0d76491451a8729002a0faca4880b30f763d3c0978017009a196400385f902090736159830f1486148c095812d0a0e14942ec86c92452080451a801507d602fc26682bc834711840a9413d85ee145c09e875300621aec05f81a283971a1c2c48ed107810726a9084ff05ed06e61ce820d03da4574138962b034b069462541aba49630320d2cc0318864974559415d83d218348ae8278822f164c08b960b06b639fc0ae880083470a94b0e40f1898e03c20cdca21129e3c6a050c6db01410646199819082df1a3c0b74191862a0a7c186834701a61fd20a2c5d1028a1c520c7c69102df17243b085f282db2c8c6b5416b847608e43488169809a0b620a9c5cb0ec21f82069c8130fca034a0a6c095012202fc065904a824f4c849be823881c30acc0dc948d2a8a57443a9851705ed0186096812b000a0acc093855700c20ff407085028053001c3f1890e804f009c01485da828b577c2a6897882833c6c510413b8e4e3c6c3fa412992663c6a091c4471ead045e99782f681fb06841d487e301fa20fc5d48e971e35043605b952c820b2d145a58b41168e2d343ab8563239103de00295872a55001600280f70b263ed4a5040f7800a041407b94a0820b500c00240f7856a48f421683da81a7318460b8c6301831cc44c440b3853e3e0a050c6d901fe1b3a045c6ab07521bac1038640810f4a1c06940698d7a072a032c0eb2c1e1f8a02cc2b5064658ec23440458f76106c00a402b863e09543a740258d761ae406d40239102221438d86f31c6e0cf432a4021910a1facae7401d864e1fc2002c00529660074272859329823edc523874f004200bc233815306a23b64823810510010086002801d2c161ad42c9874f1f6e0c041ae885d032651f40e4401d800a52cc00e8a470d5a54142cc8025004200bc23384ed0c5e52aa010c005003a54143568023004241bc2994021800a0074a8280250e12008c3f78a470b320d74131955b0042591c18a83330aee10ac769806501410076002802b2c0600ac0178023000a119c00e8ed90536130c02c80d7011650dc0558697008a01a409180c1021a050474788691006285409d4069980635145bd8c791a7e021c50a4045862a01a4b23915d065602cc08b8045104a0932022d64722ba1c7c07b94e70f1e011208bc88f0e4a539c45a87e7104a21ec08b8679215a314208bce431e8e2c9a07bc71f028902ce18a80692c8e4574117814d0e3e02cc33b94e6816712c45a24069a2ba01a405981170e5622bc45a887b016a2f5c5fe8a1517f502ce8ae80691a6634c45fc871d028901a65ba86e100d1022e002802b08ce0a6c01784c300b2008c76c8315003a15dc769808b01662ea409180c10b7a30dc38688691bee591c6f8812909aa0aac87540b3800a00ac233829b005e130c02c8023003a3b642bb8ed30116380cb23915d01ed022e8ae8d1518d21c7c70183310d41016634094948057008c002830101160084333802b12e6068402c81230b5a0684180810d043e04a2032c021068e0c040c881d700c901661808add00b204940f186651fb900ae04580210cbe591c18080050322008c05986d50aee345476981d7237600aa059c08b000a52cc21e80210602008c94b93850b164a6c0618d1501661e9434680d704761b6c36e8529002a0f1404283b081af1d542a740b3804206440eb8ba90d36174c0fc916d214a45c429d8df68117001434084e104c21aac059825d04c629b41d486eb09721902011c0050a4600940118593148e0a8a012c0c90196426cb01849100420c041ae89d9136a4b344c74023800a13742918025148e1fbc35685991f92008c180835d0a4a031412e808b0dd64634a9840a18cbe33cc8368d38811713743a283b31486189415b825b07ce1082012c0230049021ea138e8e804b00148c6802480cb068484090c51d16054418383091ca2532462540599a8a2dec10f8c78804b148c18084dd000a064405980212c8e197c36a802500b210ac68a802b00bf06e42a7405980be441c2f4830a804b008436a865f2c8e0c040c881d723760094015c1a1210243147458151060e41b46c240258042345200dc4e105220982002c01b005e01641f1801d0a4a001400b8025017e0324a4e88e5025e067c16483750e261c441364005803600bc02c801d0056149446f808b01ea25a403280c10cf61cd48ae80a10f0e0d7c06b8005010e1a9c086881102832acc621925d189504360b78bb48117019439a801b005e016400e802b0a4a237c8ae810d005e02844b4878701ae021c2e0808a821b019400d802f00b20074015852511be1c7c017852522ba02844b483150f0e035c3928087115e314c5894065803600bc02c801d0056149446f915d014225a43c3806503da03d469f8add16f634e46918d2f09b207544218c0310be49d42bc95df010d019600d802f00b20074015852511be25a418a80648117022c78d4065805e0074292915d014225a43c380d70e56591c457808718a61f74032808b110901968ae8c530d2a591c38f806529aa0432043c693010e1c2c14a87d081430d3cac740878a1e1d74b54943680cb) (ReplayFast.packedGroup 6 0x1a41f180830e1e074c31186bf01b60acc3aa854f299a021c03d80ef083608fc34981468117020c3878031000a001c024925b2a56008c029806f0a660f8c15987550a9e05349c894cd0c121064043840f082a022c96c85170ea5022e137915d2c8e0c5417b852106660d642bc875d244a03bc11f84630ce624cc059838a810f00c400280070092496ca95802300a601bc8ae96470eaa153c0d093250fa604a416f8ba8810700c400280070092496ca95802300a601bc8ae96470eaa153c09083152a7250cc27184d30d2e013411f82390ce61a4c137812912660f2a037d25b029a4e443aa82b3270a1f5c06b92d905ea0454026823f04721d1400f8f5712f90126018800700921ab4a4495050a65012601880f70cca008c003800500a6084c02484e50b264e440378073a9ee4b643a7404980921c3c003802300a603dc0dd80310cca084c002925b00de591c18a827122ba314c453886f08b60e743fa81a52ade179a037c00524b6001c159938505ea0e449c8404981ee001401884e3009a012400b8007004650cc35e86bf00a606ec332821324b60a7c03781a1027e03fc061853307c612b43cd862080df314c002925b03224e12032d4492a71014e2e886b7286500c6002925b000e0acc52180530baa00c40398963032e02447aa814c8063001492d80070566290c2ea84dd00a6008ca66815901ee04b40be80bf2aaa485c0148031129e4634b1182711c060502018c5250c8900a604880288047001c00282b30ab2008c0c782ca80470014159800725a61394274816303c21564813925b0bee0b3c07b866502a604bc0b78a350426005c026878703920ccc1ad835901b60374619829f088a48dc3fa81a51612034c40980871d763a6c74c80710851001e011800701ee1994013d53b2a5a1d32011c007000a0acc52184dd036e0434a9d874c800f008ca598005096e4a7407b8031000e199410a80270d1a08fc0b5806181221512013c0f7000e199432b8031000a496c01182b3004e0b642ed8017009201440269539039201840d080650a66086cacf4065a53a028482b4061800a008c94e84b7296603dc0038031004e0b6400b80db00a2012433286570bb60acc26280610a520f62030c0270a521902013c0f7000e00c401194b30d12009c03692630a66195c0e386af0bd21d82013c0f7000e195c018800500464a74a0f94b30876009c531948f0aed009e00284b70cca085432b925b252e4e142c593910722009c1539314804f1a2432b863509a21bdca9f8520800f00c401180f709ba04b402f80070d1a3be41a44007800a496c29181a10062008ca5982a30566290c94e84b700c246347018027000e59e4037808300ca09945d44083907e37e41f281c106f501be0308082800f00c400280610046463470180f7232a496c29181a109ba017c151808300de09c4b23800681071494320406f81da2ea2003c00707690196701827111210186002925b04e200c4151964701ee04b409582b31486008c419873905f2066a018c00524b6008ca5984b7253a03dc159830f21361a0413086ab1f6e036c19992970e9615e40188153011609bc14c8315037209c48ae94b50b5619740d5867f1e3500c61598a430bb205f2011c02301ee0194030866500620b64026806f0d2615aa037c005056603dc030866500ca195c01885db2aa20b6402680510046496ca9382f72a8a05ac11f80fd0e8a1222018c0230d220184032800524b6053407b82b3022e14cc01885f50ef201440b8806e8063496c0d086910cca195c9c882b32bb610142f9870f03a6507c03780e1047e0294018873906b20eaa037c6910cca01bc280954504b259f2037c665092a05ac1bf9545021501860328005004603dc030863d0a4613741598a4324b6141c284852501c228d400a80f10d264c9493480d080cb001407b82b300ca55442c9960b0e9e19841ad941f1001019607b81bb000a496c011814d27220b6c0a9863d00de0684332868705660c3c2998065010608fc052803106b204f2041c0650046001492d814d272203dc16d81530c7a01bc299915d0376068418a86650d0e0acc1878121040a00c4120826f26fa3d5c080839f00a21d8409e85bb0666020c32f839d01ea07b47d0867b0d4647ec6b94083873e4574090872b115e21ac421808309f220b42f081b51109040620d84f52099020e39b873f0e564574332839f00a204f419994b5010619748e4861c806302940518031027e1d741ef8f4e80cb008c002925b029a4e4407b82db02a618f4037915d056624bc21f80fd00ca040207ec93322ba10fc299863d062a09bc9be81230836146417b833301660db40b640b3a2ba3c6ca5a84e70c3901960268065174604a45d4406f85b6199400282b3061e47b42c4892f0a9214a40e580148047001492d827101ee0acc07e802318a601bc32b866505b2084c2ed80492aa202cc0dd9647027501be07e8005004618f492d827101ee0b3c15184dd0a4614940dd80e1034228d405987f50f464324861849b0686196a011c0fd00de03dc07e8105000a496c08b853307da19941098271024206ec8ae964702ba317c3fa80f50bce04c404386990d9a008c44a415da2ba116c2268380822f14a422084890dee190c3a285f4820b00141598a430a4604ac096852510661ce47878a350c86278425d82bc81fb))) (q (ReplayFast.packedGroup 6 0x3e604f819e80673eac85e818700664a2c7fa8eef0167059c84f4033816642f40c38033013e06741b782b305dd00f628c87a08067027c04a9147242644e47d580330d8e454c8a88165007a4522019c09f012a451c9098f13217a027c93f914f08e6454404a914724263c7402b91391f56038c044849900661e840b29153049603e42cd81a5095503e60cf81a102ee0d7c78440338066038cb33877b107a12a204ac09f012a0fb41fa80851e3902567d5839f093242f407d819301f2007c04a40f9a17a03e478e80e302f6085c9d587810f0a1dd441e8f65117e12a42cd86c30216493c8a4911f080a00ba0bdd0bd003e451407c8f1d00ae038c044809f217e06ac41d8839106e20f43ba882f1eca06d40cc82a10486096412f8865002244dc8a9817f02f6453c2379055213e25b48a54199833203e4071808909da06dc8a9825710ca00440bf817b229e415484f85871f7d06de2d98792836b42f400f91451e3a015c044809f25fa05dc3c8825722a64dbc88f41ab917e12a42cd86c3117902568a28093012a025c190909f226e118c1838994832703ec89c8fab03561e040c941ab9e3a1dd47898f6481f7454404f938a81f311d423991530ce2453a023c09f0826451c28c8419271a452402390fd22723eac114924e81e74c847d540dd8a4e0012063c82126a9027e85e80c3018a031c2a08fab01e63c7401980f9227203ec06e8f1321fa3d9411487730efe027a0d2c1810347146482a419780c22a82089c113032d063e2088f1c807b44e487e8037259e00f208fc4050a22047a01bcf1d1e2600dc87e40fba2a2068c07d80c7034a183c0c780f3217906963a5851503470fb407d914d0f4245241f79577228d066e2ee801481f703ec85e419780a20e1a0c9c03d21f9064628b9054831f3c748a687a107ea4e248a3417d8e3219ec45441758e964d8c3a6416f800a1a1caef8aab0d6e124caac874d111a4a24098855282db2234002416b8c6e486205ec27b038202f204dc2ff013600ba0b1c7c10b22164c06b40bfa0a6157405f932b0fa902fe3e7915d20a63dcc05f81c102c6226c13d873d0e82150c3428249043253c4b0d9485005240da0b1c8c320a5057617d88d682ab09a40aa87e282b70cbc40787b906d217b40ba4159a6421f8a055c4670d5602aa0a7c52d005d04062b78ef480070f0c00182b0811b02349b440778cfa4f82034c1010009019634885cb04161f84034807700c904065018015029e340c15a81010c5203842e482fb27be290c7a8864d02460f1c9a14101829e340c915802f1736053c681942b002a0bec07f81010e961cb407e8a090fc6036436041018b16374c2c98dc90abe00bc6ad857917360054293859f1b7a217c43384d51086203c27982d525960e7c0908101184d055606c8066829f00bc6ad888d193a0cd45cd8327002a05541b18c2710121a443f695b3029d05560178d5b173609dc193876f22fa07e46f08de502a71adc0a6414fab9e3782025c679009505367628014828f15fc03a4145850e3c3209fc6292bcd04b628b812d0e9d048e165813f25561454a0182cd000a04fc16592ab0266048c17f851f059a0b2c15c84cb21d224a2099c00505fe101c042851502621d3a091c13f05961c440029403059a0bfc15b92ab0246187c35e8f6b0d5a04cc38985150e9e04ac18b87e30aaa200407b41238c36048a0a0c32d22cd04fe002872d059903de49e8a951516054407b4133800a1cb4099413d9f164e64373413b8cf6182a098c0c501860d72096c1930b0904a6094872f002a48ac5b486290c662e3c0de852717262e4492e8a8e825301845ce40d581aa04a2095d44d04ba04a606182a481df03bc5d741278c22048e3a686170e95036606c92f082331b741cd4117a89a1d32085c83501aa042a08ac561034102be00c80ae822315a4549410d8e321c6c5d7410b81f20a92082ce851f7104061658711023103fe77e95a90e9903f651a9577043903de5448a8d0fe22a2a068cef301a20fcc75e40f5877a575a078d14908fa453a077ca9916e649745dc40e18c521cba06bc7b10e95034e2c08ebd07de03467d19088819b19f4a4c93e08197123433e8675169103265d98bbd24ba2de205fc5670ad230ea05bc67b0cfe2d2a001c0031fde08a47ff40b3857e55c2052c2bb068a056a02ac0a1074a0152051c7350e622b62050c67b07fd01563808703034e01547c0409185a6384203dc67f0ffd0096342820b051a0294051807b01220b0437f963b06aa0094217866c8117159c15440878e6a0fa2041c155000901ee2eb814e80534f640024017802e00a2039cd251d723462037c6ab14d901a610582fc80cb2574027828c80c31c8c00240538302286a024d4df274a0112014c0c9012a02fc06580cd14b2485c01440238ba20bc40a24007812a00a2002c007000a46e415980f7022201249c8802305ce10b40af95510b2607ba011c007000a46e415983530045012689191b906a60acca46802385ee3efc2c9901c800f0014003802305664e4417180318e9a1d3c28780b68047001c002803100921d54011929d096e52cca828a470d5a3b4c2c980650aee1744468932500c23d52011c00500924e4492d952b00621d54011800700a601bc2a7812700d213942c9807280d30124002925b029a008c018952b000e014c03785330116) (q (ReplayFast.packedGroup 6 0x48a7853b213e42f40c283ed02be006403f4001a292002c8a59055007a1e5c4178f770a6a1e743e190bd013e062c0208001226e014c3a49145009a427c0af913b003200b437f404d849e0d7c0bc936c80834524005914b070611dc82a804307ba00f43cb882f084a170c3238f770f3a1f0c108803900123fd4081805d011e454c3d6869f0bf6192487e80410eb206a40d7804d213e05e429c853d00a607141af8e9d1d3e4514182834080a742f40c5809f14e1013602e800b2296023c0048ff502060e0c0208759035242f40c58477105e10943238f770a6a0fb404f804d228a05fc538835f06820c0cad69564809b0c64aa2403d8016452c8a49055070611dc0048ff50206017485e808f0066027c09b809d020e52e40bb914f213e451487e8041007a1094418875b035a44dc2c183190b2a058201ec09f012613dc00586470079010e0048ff50206002c8a5838308ee00cc04f881f104620bc9178425013a041ca5c8647229e427c8a2809309ee00f63d682d10632017a01cd0552292002c8a580091fea00cc78e8035007a00e4108403d807a00247fa8f1d006a4154081800b229645241c1847700ba42f4047803307da1e848a881d122a6003c8a78181013a4d2c3cb879f035220bc413842507ba191c3d6869f251a039406f91391f5608c48e5400fa17a027c00794f3241d00f60048ff51e3a4154005914b229211dc019914711fe010c9aa80399046209c917877b12a604da007c5af2a61003637286d90071002e85e800b1f560034241844900f100368a6800d228e00cc01e8771247e003c78e403d801a451c40e87951eea452428a8011229d003e079800b801a451c0048ff50016003c8a493a1229a038c7ba847107de059c410909f1076079c0d8400f8016027c031400b813202240048ff50066027c78e80df02ce427c007848b0726145428c87b7229e4154121810303024a34240915300164542007cf1d001a451c0048ff50066452447f81470ee220743ca9355017603c409b8190801b003c0068faa8077560c03a401180123fd401985192c024152007c09f089e4f1a006c04d00123fd4019800d007a145428c914f20aa060409b922f0eee3da40c7400d801a45342418443118e42f2006c00d01023c72006c0091fea42f4059914900a6038c01980091fea00ec03a877b107a11c43b8881d07aa003c0489055031a145c8a7851300ba022404b809f1dde02c424780db001a090c00891448163452401980091fea00ec07180750ee20174044915322a202c48a28257002102c69a785e9002902460198f15245e11c404b80091fea027ca5c809d217a45148a781b309ee09748a9930f2271020604f808080a7126420887a0807b14548a7809107da122ca09809f007a481c29a8053229a094c26490270a460f12029c0091fea00cc04f84730a32415402984a1012a4f1c7d5403d87da122c04f8443089e45347d580e308e6025482a80810079025604480091fea00cc04f810303024a3412187b72179024628a83ed00123fd484f8091089e059c7d54091a8260e34245947f0ba2027c90394910c7650841fd83c50e8a4534ad985ef00c2189c0484079819e231a031c4070109002601b80088073454c1259138801300e40678008809f3c74019911f00f100e685e914d001200e48a3804d881e454201cc03925063c7201cc033013e00e2004c033013e018c8a395911e3a42f4004914d007348fc3b8881d0f2a3dd48a4851920aa041c0ab909e8013002485e8063228e027cac88f1d0072013401980952292013c3b8881d26aa0844236914b21961322027c033009d0256ac88485099e1cbc04a8a8e801342f404f959100c6451c00488ff016245448a686df0dca4d2491d8746809b013429940b180c6451c04f800911fe21048a6406380c60134028c051025d02563728f1280c70134057951b0bd24542026c04d229a13bc04f8509228e0254031922d1e39018e0048033007248fc3b9881500c605ec8a44095809a45342849147001213bc019809f2b223c7401c923f0ee620540cd83ac8013027c1f783f52292002478e404d813e013406784c729661322026c4ef0066105c2848f1d228e00e485e804d229223fc031881b0ef6013e7b480751f5603949bc9138809b1004242918d1f7100de2958004806700cc8a680cf217a00cc8a685b7032500ce019803726423c7201bc037217a027c02685b3033d013601990bd0312061c06390550342050c1b993a31fe900de026914908e200cc24c90bd013e04242cd80c7033a03ac04a87a10162013c04f90bd0212031c0ce8095016202e41af803301d601348a482170e8e08dc89c8f13254600da063c033264242f40c3905500663c740a18ff5077e47b494a40958212166c026914908e200cc24c90bd01d63c743d080e7012a013e88a804f094e451c063883a812b00cc0758f1d01ce0d7c026914908e201743a390fd046a08dc04a40eb81d648443df410980664c8485e809f033e061c82a80331e3a050c7fa83bf24224a5204ad1391e2649f489b404d80664c840198499217a3c7404a81091fea0efc94a8693009a11443a34193805e0682026d295009a0efc991850726ad04260848f1c82f710148a84095806642f404a8ff50213050c0d1409582120efa019c095228e00cc82a84111e3a050c7fa850912ad) (ReplayFast.packedGroup 6 0x1060178037172a159c00a8005034e2df41978129151e01bc0348b8f0e5a282407a95d717322e441cf8675008101be5478037172a2df41978567002a001434486330bea41841cf95a10a4e2e42032d4230029018e0d0803480af1d240ca944d0dd1014e2d4823c809f02fc0508018809b0404397404b8b6e041201cd0651e6a050c804402d8b5a00e2008c0050a5a0044016868f1a1500b60308d39005e33a41978b71009602fc00c8cfb005a0e7c24b8ad2805b0044ad98d330fc217d469a87310096006438d80bf002218cc5b88d37050a1a64016404b8a4e0132008cd3116e200bc002804b0022013c02b404b805e2dc467d82fb15a606840388f03146a4ef200dc2fb056615449a840119a16018469c806316e2018469c801117f20704025862d0a4e014a008cb71002234d47b98d252c2e3be400c84d52279004663780611a7201946998721039e004443b84bd0d2e3d8467d802f0096070400d8bf88023018469c80650bba016c008405d85fe23cc017404f809e34c4674832f00b9019631686810d523dc4b1e86e8809f33a4314804f1a6e0a1456995e9053e019467d80fd00e23cd2032c9691a150176002852719d234dc142867b017e521402e8d370032284c1d280638a5a33ea02ec67b0e321c042df91fb04fa34d202bcd3719d20a14637867b0e3234cc05e852717f202fc6858f731a4a1ccc2c7405380320e94569805316e201c478c8411224d014e00c80bf01362dc40e08bf9024605bc09083a11a69013e4cf8708809b018469c40119a6233ec02581c117f234cc4358d0b009a34dc29783a51df20042026cd0b10863dcc8c68019074a01ca025cc6f1a6616f4025886b1e8a179468583a5231a0042025c1cf0f9607cc0388ad280072cfc0018a92808f58c48784043a1e243b41f88f0c80830494351403d841e472c78f403b863a3e0201cc1cf000100d674a9462805743a441a92b7079d0066002888d002332cc00c95490022001417f85ad00010066002809b0023289c00c8c3b0056388c346800505ca387c01a8e1d0032004461d40358056388c0028633003230ec3468cb32b6655248cd80050c660684861402b996635bc01a8e1d065e001400c8c3b0d222eb4142802b2b66387c1b0917d1012346443c8065287e3882015c01918760ccc19a8d19236a0ad401582ca806b2eb46b782851966006461d80bf0e3219ec0fa8d19006a0ccc3a6869727de4fb43668e2103ee3ca201ac0bf1ade32cc5d682850cf61c640fa8d19056a1b0c01a82cb00724df4585810b004a2eb487c8db480734fcc0024035803230ec05f8d6f19662eb4142867b0e3207d468c828101823882019c2fb230900b633a8898804b14b40024019800a00640a78d6e803300e400c8cb3004a346419a80bf0e6a00cc70e8719005a00d201cc02d003232cc0128d19066a1cd405f8e250e2e00d60a08bac8067006465980251a320cd439a832d017e3fc40198e2326761dbc1b086f103ee07e44048e210fda1a0c5559549149d00ce31980191966009468c82ab065a289c8f787090e0a388470f86970b86012a016c67d1c4619e4710867f1c3a009400c8ff1196634643b781f700dd009600280251c460064659835f042e289c5d68277006600b434494fd05ca0794aa4914124ae430a016ce1d0cfe1c64016832d017e1d0c33f8bad038209dc196880f0fbe08ac0fb81d927d900ce5d68277003232cc10b86330c5a387470f9549038223a48b0402d8e661cc47098e210f8237aa012c025175a1ccc70980191966582c3988e210d2e1adc29b8e1e804b02fc196867d0d860d7c10b829f04fe06841a688071d0e221200cc0190106346200cc32d017e0094711867d005a0064712402d804a388c13f867d0e6a0cb41af8217017e0bec14f8ea5212d009639a8005175a0cb405f914318aa387470f85bd00f500660c18908802335bc2ee85f7017e2eb400c8d190e6a0c9c0088e2302fa1fa4ae78cb302ba0012008c011000900662fb922b056a00148e2888d03ca32cc0d095490e5a430a008cd6f065e35bc4468cb30e321774008902f001e006a008c68d017e00440438d1880233b4c05f82b5280600ac199800f1c421cc4964400fa8060094278400d85ca03fa005cc4f189a19f472e4009a23e09a40aa825f02e50006004817b0001002607d8f1d000242f4005914b011e00247fa8033013e003c8a38019229e11e400883f522a2453428c84850b6e4154267810303020034372928d01ca44e2008c019229e003c8a380091fea03ec78e8035000242f4019809f002248bc3bb923f2a3e453407284850b6e44e426786e5009d006628a8000801f00247fa80fb1e3a015c00090bd0016452c0478033013e45440b2915308f6003c8a680e70a2a14648a790550022040c0c087970f32490c170808d0efe090c1259145226e44e41b7829d042e08c44528faa801f00040d1809f0002115c7d584850016452c8a8816522a611ec00c800f229d006607d8f1d01be00247fa8095016500060009149217a002c8a580091fea00cc016914d0032486c78e87a1006a039c01d4019805a4534000859b0032011c8a84019805a4534005914b229211dc78e87a1003100b685e85b7217a00040c380f8803300247fa8033006a039c9728074800300e482a800b229645240218211007a1e5c4178f770a6a)))) (q (q (ReplayFast.packedGroup 6 0xc5c3a7400f800a23cc1fc800e802704b42e3954a801f0014479872f0c66003c915907300ba14ac293801b01fe00d47898046801f0014397800f056a00cc7d4811e801f00ac24c800500ca052401d80050e5e18cc83988f300ba0e5c28a94131f5214641f585110a56149ca9c874b0cae004c05f81a10d56591c8b790070052003c14b8ae1161e008455e403b800a1cbc83988f300ba13bc02883970a2a3ea428c83eb0a22047c2959539097e195c09c82b5034200d401d405189de0014397863320e623cc02e80332456006c01a80ff1e2614ac00288f309de01743978633006648ac023c0af000a014400d812d10a600a201ac6db0e9a09740ba4033800a00ac24c814900c900ae01580050e5e1b643a5874d032a1b94319907311e6017495b93a1006a03fc28b8033079200ee8b78f13005100d6159850f0a2e0bca019c02b000a1cbc36c874b274201743a68195256e145413a8064805700144798065005600cc28a8034806700ac002872f11e601949ca8033056600ea019c0050e5e4e5401588f300ca00cc15a803b823e00d61fc81488067001402e851f21d24362015c00511e61cbc31983c90599004e3be859309b5003e00780370021003e002803b001e028c01a8adb15b219d42b380131f36001438d80328027004c002400f800a003c009c14f1279003e002800f00262b548908acc80270014009872f006a2b6c33d80530c26011c01540538f822b32007c013006a2b6c2b3800f14122b5438c867b00a9004e0098ad50fc200140098ad50c6e2b343e08ad1006a2b6c007849f073e0ef45678eb91086217caab4013800a016c014863115ae0fb45668053159a16f401a8adb0cf61c643238567000a23bc475817d239204ec03d884d100606fc0e18aa5111a3dcc8c18ab515a22b3c3908a1509ae0e8c34b869d23ee1d2c1568579002653bc29f405b806a2b6c33d87190ace003c02acacd1f36014e3e08612806b00d456640478ace166c1af8062806b0154564893d0b36068447880050d160b9456b805315b2170c05185670052011c56a87190cee01ec4508035154a21b431c8ed3001e15d45128ace808f028c34582e50e0a18cc03686b30d6a0cfc7e58313006a003c1f590c91e1a05143278047088643ca02ac05d0009014e35582610e960ccc2bc807f159224f42c68362807714b400740338a4e2b3a015c2ff1591009e769868d0e9a1d2c0ca802702ea513402b82630dd618e402940279da61d14396878c80430c9c010400f800a009c57e800f00d2285c00a400f800a00bc0158aa900b6009c57e8033001e2b2a019cadf00520a140138afd064e45f40b78afa80572b7c0148285004e2bf4196802b159600cc55c917d02a62bea019c6c3042e0a7c56f8029050a009c57e82fb056600cc8c2863f0b961c5417d91fc8067009c0a98afc805700ac0418ab880571b0c10b829f15be009c57e802b0aba221c00a402b80561a5c0a682cf0cfa00a414281a715f6073c3a680ff06663a6c0a0402b859e0cb40148285004e2bf40d38015253e1a0c57d87650e8e073c2ae8e9b0199009e0198ab9007600a4013806900aa2aa413d800500ee225c43c943f002a2bec0178629053e3ab4295802b15ed00ce019803b80760052019c029004e01a402a8aa904f6001400a806115f618a449d829f0065018602a8aa90052009c0348077113e203c44a8881000a121c08d8acb03ee029409a8ade80ab00bc02a403b804e01a400286970d3200ea02ac01500aa009c034802915be0a1433a80050c522bec34c86cd112e21e4a1f805b911a2ae202ac02700d200a456f82850cea00143e68afb0d321cbc366889710f250fc17d8ab8804f009c00a402b80522b7c55480b527e9009e34480050c660c4c01b802911ee1c2402a8aa926e2009c017802b04c90156002806100b601540178ade80c31c6c2938af280b700dc2b38af680ab0cb401b8af70cf2069ca31403b9d8a2bea014c00500b6010402a806102222a4c014852b152d00a60268a99074a00a48af8a9d1f6e1aac54a874b09aa15e401d405b80aa01840888029009a2a6438c863924322a3402d8531153a2a5c398867728c5008e7b595b1004501560268a99010e001401b8a9700c2044454980290a5a0154020406180c2149c550402986560cbc545802915190136548844b1522065c04680910c6e02240268a97008218a4549871b017e024c33a867d011d024e3618f9b02c61ccc54a4089865e0222048c08d15261c6c05f8a970126282454e873101222a3419794628127013433a8a091539024690c8196809b2a440cb8087228618cc048802b11c21c1435a87090a5a1a241898041009a0cfc07b813d086a0bac0a24091829e065a047ca9d150e172c9ff84e303b902364198a908113053c54640438342010a043c03700c22f540438a9f034202242938bb3024a3f743968fe881130224030852717a902265d380890d1e498c5d9808717162a7c1978bbd0192136421a884b07b6203c42a88d481132ecc38d8121011201a401b8bc7153e021c5c581a1065e159c5e584af074a568c746884b10922304339815b016d0226030852d17a9021e030814f17a902060b5802e809728d431f85fd051609d4025814880ff426c055406591e6019203cc5c9027d00fe05f803e80eb0b0c89d4073a2760472037c6292685) (q (ReplayFast.packedGroup 6 0x320c6c481cf00021cb4010914126ee3032004c003000a002c44680088017026c31495ea8013001c001800501fe002c17f872d1b120a7c5c28d8d212a28242088d8b0d320022005c007000a1cbc31b802f170a320c0168d88800f000c002835f001e0034003829f01b222348da812b00f21d3403385cb0fc228248eb85510a0a138c1664007800a2234006800f000e0d7c00580ff00221f8c2088f5f043a000c03e850d24590046002800b01fe0d7c007800d000e000c00884112716031406187e10a1500463968f1280170014007800d0022001c29380bf003200740028ec50d7e000c94f86292bd2002c2e483270e6a29042f884d32725007600280e10c52417c09987e2801b0014013872d05f6007407f800706be009401b800d001e03b401dc0030f7a04ac9b24037800a0bec07f872d001e001c1af80030fc6042c14f80d901aa04ac28f874d00ce1aeca6c83992c7207aa012c005004e0bec00e80ff0a4e1cb4007800706be0b140128015146a17f401a87e2803b001401382fb024600742968a34803b009c002800f000e0d7c00e80318a5a005200ec00505f6048c16285270e5a000c1f685fd0f0e00d43f180311f9204c4267801c806b0fb4002872d05f6000c06a926911b2147a013c00f0022001c1af8003000a1cbc0138631002a03749c881270246048451a8f1302160a7c095816f21a60cd401f4027800a000c46b400fa45650ac041800f03ca001c1af8003000a1cb4013810b0f7a0992013c007004e0a1400780050e5a0d7c01a800d21a100d6002872d2856020c3a840278006001ca158083001e0794002872d1cb2332c0e7802706be1f8c00690c2804f003c0018e59000e020c66581cf000a1cb4a1581e506be042c861402182b21252007c083056a001400793f30045007638780350009003e007870f000a020c293942b0246199491581df0e5a1444310400f801e0014003835f003a14b4002872d2856020c52082b50e2a149c1af83970c46048c002872d000617f451a804924d21f8a00ec0050a4e1cbc31880170029003e003835f0006001431495e9053e002c18d833300420074197800e80430d7c0d087311cba0a14744400f89de02fc38d92c8800f00140038bc3001e037405f80190e36008439780270b9257a494f8b43178a446c42486190245009e01080dd003202fc00780071786000c0438005178200dc00882b500462f14398832f004d00de39a8327004f02842968040804303740038bc306be000c04380050c5218c45e08041002e004439a8327009d005e00286310c521cb400182b50096552a007c00717860d7c0018087000a0bec159808300221cbc0708735064e18c45e080410e3219ec027880d03421d3419992c906c620fc045880b1ee61da414f8b431d064772003c005000e22345ad4007800e004401485f7000a0cbc0078bb7002e0ccc1b188071086136400ec5270031005ea1582b500061d3c3a6831f07ae4fbc03a400f8bee000c0b18ba0800f0b3c2fb835f000a0c0c0968007176e00740a5852d0b2616d44a6400da1d256ba003c1510039000e002800f0e5a000c3568005001e0bec29387550fde510411686228007001400782fb01fe149c00691ef0eaa000c0128007056a500c8c781db02e1001e002800f0a4e001c00b82c50bfa008200bc00500ba003c17d812d2642149c006852b000e005c3a3802708b24332013d321015a009a00bc00500ba003c17d812d0a4e003429580070d1600ec0134003800a003c17d80ff0a4e017429581a1001a47bc00380030e8e4d7c01280151dea0f1400b812d007601cc0108027274200ce09980d2804f0f140d087e3005217e40194021800e0054002800f0a5601741628a350042010a00bc2b50846500a001c0050a4e1d5400691ef0e8a00f42968005001e0bec00182b528060164010810f1299000e0038015000a003c17d87450a4e017429581a1001a000c28f80572c7214542c9874d0aee1ad400b9555023258943dd84af01a1005e377801705d5000e002805d001e0bec0968007002a1d1407f85270a56068400680c3251e166404295350dde0c943f1845301de00a402193990cae000c1d28032801b00148f7800f05f601743468ed32066009c35986b5006e151421a800d047e15ac02f84fb0ea90036346800520660b9476991ef000e00342838168801b001476991ef001e1a34819805d05f6009c35a803726421acc2a28435025a43a40068265008f24a401440378d1a1bbc120823b1dce07ea003c0050c661a24003840d000a001c34490330e0a1acc76987f90b9e18cc2fa8a170532151488e84350ad5001e002800f0c661a242fa841105f6409c07f87f90b9e1c4402e80370342285c01e80072aaa4a3c08c8047025a147c0288265034224a402640518d1218cc2fa85150822017401b81a100a201b4029c05300ab0514020405383420992028c6890c6617d42968292808f500c19183850c95001e002800f0c661a242fa841105f6409c07f80070dde1ba420586b5008e10d4a0182eb0525011e002800f05f61a2431985f50dde102c81380ff08221f8c02686e90d6a480400387f90e1e017401b81a1025a14842cc82eb052624a201dc005001e0bec02e928f0dae045a01ad04d0a5a1692019d0411e0a050c7f0402b866a03a2010d4b3072a08b41f5401ba4f6) (ReplayFast.packedGroup 5 0x1cb417f800301fa004403795d70025004600080050e5a03f417f816d1156001c137852700120e3c07f87e3059603f41e3800d0d1e2462005c00704de05b400080050a4e1cb415a9403048e22ac4a6800b1412108c32b91b5212a125422e83c68017500c51a8001056a22ac00285270e5a0bfc00a85fd0085001e00080050e5a0bfc0058007056a500c4558a35002e010c00a400782da0004002872d05fe000c09680070a2a144409988ab0e9e0b140958fc90021001e005816d0002001439682ff002e005400382c5255639d400c93a10076464c8c583ef23210066002800105fe05b4096872d006a004200bc00b000a000439682ff02da000c07e909500de575c14f801381fe131c3f1800c800f029c00a800b02da00040028527017e1cb417f80070006011401a905b0a3e15e4287920d018a29040ba96370d2e1674043400b800a05b40008009224a03fc20885270e5a0bfc005838f05960f1c2fe868f0e8e06842298052801b068402a400b800a05b40008009224a03fc208872d05fe000c38882c505720ad4265800d002a0044934800b028900463f180390051003600280010e5a0bfc0b680032bce0a7c3f18029022a137a004c009072e4134162812280130014293872d2556533400492d30c2a128a004c8b302450006009816d000a002404d801100021cbc00681a11195004e002872f001218a4318801502da026c0038003010e127c06e80bf021a005c0098b73170e0c9c0158b5c8027000c04380130031005e002872f0c5218c400a809b002d006624f8b6d133613f2009c003010e19ec1dd401180220012006c0050c6228d4091400b82da000c00f810b1d7e1e2a004c0050006235c0b6800d00260014397863701fe001c00182c707f2002c004400f800614547d480d680173c4c14f8fbd220e0b34054829280131c441fc82b50342021c0148041093e45bc08991070fc217cc13880cb0afa1a3c3cd883f1d263e6a003c005111a00140a78005001603fc00480071b0e2b945c28c831b12073c000872d0a4e00640188071074a3c92005c009000e0014007801d0e5a149c05f8019000a026c7b58d8b1b0e048c090800a803b001c004806b001e001404d8b851906000c3978013000218c400a8071024648ac51a8f131dd2042c09592e0801f001404d800f00231cbc9158126801f001404d8d870e5a149c05f80190246048416280231b16002e1d08030801300140b6800b0c523b1429386bf0012077c037852d0c29002600580050c52001c0068b850012003c07e87e2801f002c006800712d2358a005c00d02da00240038003000a03fc005400d81020012005cd8d170a))) (q (ReplayFast.packedGroup 2 0x6c00993a1264200ca009c7e3008d00460b6800100120b14091800501fe0bfc005812d000e09bc39684110fc600a408a89288013001400082ff02da002c096800704de149c39680110026104400485fd01fe1f8c0d080468027004400a88ab014e0014000872d05fe010a008c16d000222ac003826f000a) (q (ReplayFast.packedGroup 1 0xbfc0018009058a0ae409180ff001603f450484bb0fc6003c006400b800a05b40008009058a048c07f82b905fe002c096800704de1cb400a80110342) (ReplayFast.packedGroup 0 0x50a560014296800704de05b400080050e5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39471 : (runProg 6 (evenMask 217) (s39471,get4 s39471 0) p39471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h38 h52 h64 h76 h82 h84 h90 h94 h107 h108 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39471 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3611,Z7110,(R u1 Z5 1)⟩,⟨Z1049,Z4503,Z1049,Z1049⟩,⟨(R u108 Z1849 108),Z5232,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2634 u52 52),(R Z5738 u38 38),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z190 u84 84),Z3803,(R (R Z7297 u16 16) u28 28),(R Z190 u84 84)⟩,⟨Z1198,Z4716,Z1198,Z1198⟩,⟨(R u7 Z1997 7),Z5435,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2800 126),Z6241,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z387,(R Z4022 u76 76),(R Z7496 u82 82),Z387⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4847 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2169,Z5528,Z2169,Z2169⟩,⟨(R u57 Z2942 57),(R Z6782 u16 16),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4356,(R Z7690 u28 28),(R u7 Z723 7)⟩,⟨(R u1 Z1668 1),(R Z5117 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2426 u43 43) u63 63),Z5628,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3375,Z6905,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3645,Z7153,(R u65 Z26 65)⟩,⟨Z1082,(R Z4548 u38 38),Z1082,Z1082⟩,⟨Z1888,Z5252,Z1888,Z1888⟩,⟨(R Z2663 u123 123),Z5770,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z285,Z3833,(R Z7330 u52 52),Z285⟩,⟨(R Z1231 u84 84),(R (R Z4766 u76 76) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2048,(R Z5454 u38 38),Z2048,Z2048⟩,⟨Z2848,(R Z6443 u52 52),Z2848,Z2848⟩⟩,⟨⟨Z440,(R (R Z4148 u38 38) u84 84),(R (R Z7530 u28 28) u82 82),Z440⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z4886 u76 76),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R u107 Z2241 107) u123 123),Z5548,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R u57 Z3033 57),Z6811,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z4397,(R (R Z7746 u28 28) u52 52),(R (R Z807 u76 76) u78 78)⟩,⟨Z1715,(R (R Z5141 u38 38) u84 84),Z1715,Z1715⟩,⟨(R (R Z2478 u16 16) u64 64),Z5650,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3433,(R Z6939 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R Z7194 u16 16),(R u1 Z43 1)⟩,⟨(R (R Z1128 u82 82) u94 94),Z4638,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z1923,Z5274,Z1923,Z1923⟩,⟨(R Z2716 u84 84),Z5823,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z319 71),Z3874,(R Z7416 u16 16),(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),(R Z4807 u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2072,Z5484,Z2072,Z2072⟩,⟨Z2874,Z6723,Z2874,Z2874⟩⟩,⟨⟨(R Z540 u76 76),Z4206,(R Z7586 u52 52),(R Z540 u76 76)⟩,⟨(R Z1577 u63 63),(R Z5065 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2318,Z5577,Z2318,Z2318⟩,⟨(R u62 Z3193 62),Z6849,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z877,Z4445,Z7809,Z877⟩,⟨Z1757,(R Z5172 u84 84),Z1757,Z1757⟩,⟨(R u57 Z2515 57),Z5680,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3500,(R Z7014 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3760,Z7241,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),Z4682,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1971,Z5308,Z1971,Z1971⟩,⟨Z2757,Z5850,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z3980 u76 76) u84 84),(R Z7454 u16 16),(R u7 Z337 7)⟩,⟨Z1370,(R Z4828 u76 76),Z1370,Z1370⟩,⟨(R u121 Z2117 121),Z5509,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2917,(R Z6746 u52 52),Z2917,Z2917⟩⟩,⟨⟨(R Z649 u78 78),Z4314,(R Z7616 u52 52),(R Z649 u78 78)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5098 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2354 62),(R Z5600 u38 38),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3326,(R Z6886 u16 16),Z3326,Z3326⟩⟩,⟨⟨(R Z966 u84 84),(R Z4472 u38 38),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1797,Z5214,Z1797,Z1797⟩,⟨(R Z2581 u52 52),Z5699,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3545,(R Z7074 u16 16),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3616,(R Z7126 u52 52),(R u1 Z13 1)⟩,⟨Z1056,(R Z4514 u38 38),Z1056,Z1056⟩,⟨Z1854,Z5237,Z1854,Z1854⟩,⟨Z2640,(R Z5744 u38 38),Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3809,(R Z7302 u16 16),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1203,(R (R Z4753 u76 76) u84 84),Z1203,Z1203⟩,⟨(R u71 Z2013 71),Z5439,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2809 126),(R Z6307 u16 16),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4034 u76 76),(R Z7504 u82 82),(R u1 Z401 1)⟩,⟨Z1464,(R (R Z4857 u38 38) u76 76),Z1464,Z1464⟩,⟨(R u108 Z2177 108),(R Z5534 u38 38),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z2946 57),(R Z6788 u16 16),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4360,Z7705,(R u71 Z739 71)⟩,⟨(R u1 Z1678 1),(R Z5123 u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u127 Z2430 127),Z5633,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3384,(R Z6915 u52 52),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3653,Z7158,(R u65 Z30 65)⟩,⟨Z1088,Z4566,Z1088,Z1088⟩,⟨Z1897,Z5256,Z1897,Z1897⟩,⟨Z2694,Z5775,Z2694,Z2694⟩⟩,⟨⟨(R Z295 u78 78),Z3841,Z7337,(R Z295 u78 78)⟩,⟨Z1235,(R Z4772 u76 76),Z1235,Z1235⟩,⟨(R Z2053 u38 38),(R Z5459 u38 38),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2852,Z6497,Z2852,Z2852⟩⟩,⟨⟨(R Z464 u26 26),(R Z4162 u84 84),(R Z7547 u82 82),(R Z464 u26 26)⟩,⟨(R u62 Z1509 62),(R Z4891 u76 76),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5561,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6821,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z811,Z4404,(R (R Z7752 u28 28) u52 52),Z811⟩,⟨(R Z1734 u38 38),(R (R Z5146 u38 38) u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2482,(R Z5657 u38 38),Z2482,Z2482⟩,⟨Z3443,(R (R Z6957 u52 52) u82 82),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R (R Z7200 u16 16) u52 52),(R u65 Z63 65)⟩,⟨(R u7 Z1137 7),Z4650,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1954,Z5289,Z1954,Z1954⟩,⟨Z2722,Z5828,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z324 71),Z3878,(R (R Z7432 u16 16) u52 52),(R u71 Z324 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z4813 u76 76),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2078,Z5490,Z2078,Z2078⟩,⟨Z2894,Z6731,Z2894,Z2894⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4216,(R Z7590 u28 28),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1582,(R Z5069 u84 84),Z1582,Z1582⟩,⟨Z2323,Z5582,Z2323,Z2323⟩,⟨(R u127 Z3257 127),Z6860,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z888 u26 26),Z4453,(R Z7825 u52 52),(R Z888 u26 26)⟩,⟨Z1761,(R Z5176 u84 84),Z1761,Z1761⟩,⟨(R u121 Z2535 121),Z5684,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3506,Z7045,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z155,Z3775,(R Z7252 u28 28),Z155⟩,⟨(R u71 Z1174 71),Z4695,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1975,(R Z5420 u38 38),Z1975,Z1975⟩,⟨(R Z2766 u125 125),Z5858,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z3992 u76 76),(R Z7463 u16 16),(R u7 Z344 7)⟩,⟨Z1378,(R Z4833 u76 76),Z1378,Z1378⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5514,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z2926 u128 128),(R Z6754 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4328 u38 38),(R Z7641 u52 52),(R u14 Z658 14)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5103 u84 84),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z5605 u38 38),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3335,Z6890,Z3335,Z3335⟩⟩,⟨⟨Z971,Z4484,Z971,Z971⟩,⟨(R u107 Z1808 107),Z5218,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2589,Z5705,Z2589,Z2589⟩,⟨Z3572,(R (R Z7080 u16 16) u52 52),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R (R Z7135 u28 28) u52 52),(R u1 Z17 1)⟩,⟨Z1073,(R Z4528 u38 38),Z1073,Z1073⟩,⟨(R u108 Z1859 108),Z5242,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2646,(R Z5750 u38 38),Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3825,(R Z7308 u82 82),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1212,(R (R (R Z4757 u38 38) u76 76) u84 84),Z1212,Z1212⟩,⟨(R u71 Z2021 71),Z5444,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2816 126),(R Z6323 u16 16),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4130 u84 84),(R Z7514 u82 82),(R u65 Z418 65)⟩,⟨Z1472,(R Z4864 u76 76),Z1472,Z1472⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5538 u38 38),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u121 Z2962 121),(R Z6795 u82 82),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4374,(R Z7716 u52 52),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z5128 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2438 107),Z5638,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3390,Z6921,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,(R Z7173 u16 16),(R u65 Z34 65)⟩,⟨Z1105,Z4578,Z1105,Z1105⟩,⟨Z1902,(R Z5263 u38 38),Z1902,Z1902⟩,⟨Z2700,Z5780,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z304 7),Z3860,(R (R Z7400 u16 16) u82 82),(R u7 Z304 7)⟩,⟨(R u57 Z1254 57),(R Z4781 u76 76),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2059,Z5465,Z2059,Z2059⟩,⟨Z2858,(R Z6549 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z493,(R Z4176 u84 84),(R (R Z7564 u52 52) u82 82),Z493⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z4899 u76 76),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u108 Z2285 108),Z5566,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6832,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z823 1),Z4412,(R (R Z7761 u28 28) u52 52),(R u1 Z823 1)⟩,⟨Z1743,(R Z5153 u84 84),Z1743,Z1743⟩,⟨(R u108 Z2491 108),(R Z5661 u38 38),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3451,(R Z6980 u52 52),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R Z7208 u82 82),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),Z4660,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1959,Z5298,Z1959,Z1959⟩,⟨Z2735,Z5833,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z328 71),(R Z3903 u84 84),(R (R Z7442 u16 16) u52 52),(R u71 Z328 71)⟩,⟨Z1355,(R Z4818 u76 76),Z1355,Z1355⟩,⟨Z2082,Z5495,Z2082,Z2082⟩,⟨(R (R Z2903 u52 52) u64 64),Z6737,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u14 Z609 14),Z4234,(R (R Z7595 u28 28) u52 52),(R u14 Z609 14)⟩,⟨(R u127 Z1589 127),(R Z5089 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2336,Z5590,Z2336,Z2336⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6866,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z932,Z4460,(R Z7848 u52 52),Z932⟩,⟨Z1765,(R Z5187 u84 84),Z1765,Z1765⟩,⟨(R u121 Z2544 121),Z5689,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3517,(R Z7053 u16 16),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z161,Z3782,Z7267,Z161⟩,⟨Z1184,Z4700,Z1184,Z1184⟩,⟨(R u7 Z1984 7),Z5425,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2771 u125 125),Z5866,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z3996 u76 76),(R (R Z7472 u16 16) u52 52),(R u71 Z364 71)⟩,⟨(R Z1390 u123 123),(R (R Z4838 u38 38) u76 76),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2141,Z5518,Z2141,Z2141⟩,⟨(R u57 Z2933 57),(R Z6762 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R u14 Z676 14) u16 16),Z4340,(R Z7649 u28 28),(R (R u14 Z676 14) u16 16)⟩,⟨Z1649,(R Z5108 u84 84),Z1649,Z1649⟩,⟨(R u126 Z2386 126),Z5611,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3351,Z6894,Z3351,Z3351⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z4490,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1822,Z5223,Z1822,Z1822⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z5715 u38 38),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3589,(R Z7088 u82 82),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,Z7147,(R u65 Z21 65)⟩,⟨Z1077,(R Z4540 u38 38),Z1077,Z1077⟩,⟨(R u108 Z1864 108),(R Z5247 u38 38),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2655,Z5765,Z2655,Z2655⟩⟩,⟨⟨Z247,Z3829,(R (R Z7318 u52 52) u82 82),Z247⟩,⟨Z1224,(R (R Z4762 u76 76) u84 84),Z1224,Z1224⟩,⟨Z2030,Z5449,Z2030,Z2030⟩,⟨Z2826,(R Z6357 u82 82),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z427 65),(R Z4138 u84 84),(R (R Z7523 u28 28) u82 82),(R u65 Z427 65)⟩,⟨Z1487,(R Z4880 u76 76),Z1487,Z1487⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5544,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6804 u52 52) u82 82),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z794,Z4384,(R Z7736 u28 28),Z794⟩,⟨(R u65 Z1703 65),(R Z5134 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z5644,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3425,(R Z6933 u16 16),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R Z7186 u52 52),(R u1 Z39 1)⟩,⟨(R (R Z1123 u82 82) u94 94),Z4624,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z1919,Z5269,Z1919,Z1919⟩,⟨Z2709,Z5786,Z2709,Z2709⟩⟩,⟨⟨(R u7 Z314 7),Z3864,(R Z7411 u16 16),(R u7 Z314 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4801 u76 76),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2068,Z5469,Z2068,Z2068⟩,⟨(R u127 Z2865 127),(R Z6716 u16 16),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4184 u84 84),(R Z7578 u28 28),(R Z515 u43 43)⟩,⟨Z1556,(R Z5060 u84 84),Z1556,Z1556⟩,⟨Z2304,Z5570,Z2304,Z2304⟩,⟨(R u62 Z3182 62),(R Z6841 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z854 65),Z4424,Z7797,(R u65 Z854 65)⟩,⟨Z1752,(R Z5166 u84 84),Z1752,Z1752⟩,⟨(R Z2504 u128 128),Z5667,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3458,(R Z6994 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,Z7222,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),Z4668,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1965,Z5303,Z1965,Z1965⟩,⟨Z2744,Z5844,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z332 71),Z3927,(R (R Z7448 u16 16) u28 28),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),(R Z4822 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2102 57),Z5501,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2910,Z6741,Z2910,Z2910⟩⟩,⟨⟨Z641,Z4242,(R Z7610 u52 52),Z641⟩,⟨(R u127 Z1597 127),(R Z5094 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2346 u125 125),Z5594,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3319,(R Z6876 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z941,Z4464,Z941,Z941⟩,⟨(R Z1789 u43 43),Z5209,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2551 121),Z5694,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3525,(R Z7070 u16 16),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z165,Z3787,(R (R Z7293 u16 16) u82 82),Z165⟩,⟨Z1194,Z4712,Z1194,Z1194⟩,⟨(R u7 Z1992 7),Z5429,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2781 62),(R Z5971 u16 16),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4006 u38 38) u76 76),(R Z7489 u82 82),(R u71 Z368 71)⟩,⟨(R u90 Z1421 90),(R Z4843 u76 76),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2162 u44 44),Z5524,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u57 Z2938 57),Z6772,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4348,Z7668,(R u7 Z716 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5112 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2401,Z5615,Z2401,Z2401⟩,⟨Z3357,(R Z6899 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z1032,Z4498,Z1032,Z1032⟩,⟨(R (R Z1844 u44 44) u52 52),Z5228,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2629,(R Z5732 u38 38),Z2629,Z2629⟩,⟨Z3595,Z7100,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,Z7120,(R u1 Z6 1)⟩,⟨Z1051,Z4504,Z1051,Z1051⟩,⟨Z1850,Z5233,Z1850,Z1850⟩,⟨(R Z2635 u52 52),(R Z5739 u38 38),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3805,(R Z7298 u16 16),(R (R Z191 u76 76) u84 84)⟩,⟨Z1199,Z4722,Z1199,Z1199⟩,⟨(R u71 Z2007 71),Z5436,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2803 126),Z6245,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4024 u76 76),(R (R Z7499 u52 52) u82 82),(R u1 Z389 1)⟩,⟨Z1447,(R (R Z4852 u38 38) u76 76),Z1447,Z1447⟩,⟨Z2171,Z5529,Z2171,Z2171⟩,⟨(R u57 Z2943 57),(R (R Z6783 u16 16) u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4357,(R Z7692 u28 28),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z5119 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2427 u43 43) u63 63),Z5629,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3378,Z6906,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,Z7155,(R u65 Z27 65)⟩,⟨Z1084,Z4558,Z1084,Z1084⟩,⟨(R Z1893 u38 38),Z5253,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2664 u123 123),Z5771,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨Z289,Z3835,Z7332,Z289⟩,⟨Z1232,(R Z4769 u76 76),Z1232,Z1232⟩,⟨Z2049,(R Z5456 u38 38),Z2049,Z2049⟩,⟨(R Z2849 u63 63),(R Z6455 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4150 u84 84),(R (R Z7537 u52 52) u82 82),(R u14 Z447 14)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z4887 u76 76),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5549,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3071,Z6813,Z3071,Z3071⟩⟩,⟨⟨(R Z808 u78 78),Z4399,(R Z7748 u28 28),(R Z808 u78 78)⟩,⟨Z1720,(R (R Z5142 u38 38) u84 84),Z1720,Z1720⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z5653 u38 38),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3434,(R Z6941 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R Z7195 u16 16),(R u1 Z44 1)⟩,⟨Z1129,Z4640,Z1129,Z1129⟩,⟨Z1951,Z5275,Z1951,Z1951⟩,⟨(R Z2717 u84 84),Z5824,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u71 Z320 71),Z3875,(R (R Z7421 u16 16) u52 52),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),(R Z4809 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2075,Z5485,Z2075,Z2075⟩,⟨Z2878,Z6724,Z2878,Z2878⟩⟩,⟨⟨Z548,Z4208,Z7587,Z548⟩,⟨(R Z1579 u63 63),(R Z5066 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2319,Z5578,Z2319,Z2319⟩,⟨(R (R u62 Z3194 62) u64 64),Z6856,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z880,Z4447,(R Z7810 u52 52),Z880⟩,⟨Z1758,(R Z5173 u84 84),Z1758,Z1758⟩,⟨(R u57 Z2518 57),Z5681,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,Z7017,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3762,Z7243,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),Z4684,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1972,Z5310,Z1972,Z1972⟩,⟨Z2758,Z5854,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z338 7),(R Z3982 u76 76),(R (R Z7459 u16 16) u52 52),(R u7 Z338 7)⟩,⟨Z1372,(R Z4830 u76 76),Z1372,Z1372⟩,⟨(R u121 Z2119 121),(R Z5510 u38 38),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2920,Z6747,Z2920,Z2920⟩⟩,⟨⟨(R Z650 u78 78),Z4316,(R Z7625 u52 52),(R Z650 u78 78)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5099 u84 84),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z5601 u38 38),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3327,(R Z6887 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R Z967 u84 84),Z4474,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u107 Z1799 107),Z5215,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2582 u52 52),Z5700,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3546,(R Z7075 u16 16),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3617,(R Z7129 u28 28),(R u1 Z14 1)⟩,⟨Z1058,(R Z4516 u38 38),Z1058,Z1058⟩,⟨(R u108 Z1855 108),Z5239,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2642,(R Z5745 u38 38),Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3818,(R Z7304 u16 16),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1205,(R (R Z4754 u76 76) u84 84),Z1205,Z1205⟩,⟨(R u71 Z2016 71),Z5440,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2812 126),(R (R Z6309 u16 16) u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4038 u76 76),(R (R Z7510 u52 52) u82 82),(R u1 Z402 1)⟩,⟨Z1469,(R Z4861 u76 76),Z1469,Z1469⟩,⟨Z2180,(R Z5535 u38 38),Z2180,Z2180⟩,⟨(R u57 Z2947 57),(R Z6790 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4361,(R Z7710 u52 52),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R Z5124 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z5634,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3385,(R Z6918 u82 82),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3654,Z7164,(R u65 Z31 65)⟩,⟨Z1098,Z4570,Z1098,Z1098⟩,⟨Z1898,(R Z5258 u38 38),Z1898,Z1898⟩,⟨Z2695,Z5776,Z2695,Z2695⟩⟩,⟨⟨Z296,Z3854,(R Z7357 u28 28),Z296⟩,⟨(R u57 Z1248 57),(R Z4777 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2054 u38 38),(R Z5460 u38 38),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z2853 127),Z6513,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4170 u84 84),(R (R Z7550 u52 52) u82 82),(R u90 Z476 90)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z4892 u76 76),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5562,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6822,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4408,(R Z7753 u28 28),(R u1 Z814 1)⟩,⟨(R Z1735 u38 38),(R Z5149 u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u108 Z2485 108),(R Z5658 u38 38),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3445,(R Z6961 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R Z7203 u82 82),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),Z4652,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1955,Z5290,Z1955,Z1955⟩,⟨Z2725,Z5829,Z2725,Z2725⟩⟩,⟨⟨(R u71 Z325 71),Z3879,(R (R Z7434 u16 16) u28 28),(R u71 Z325 71)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z4814 u76 76),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2079,Z5491,Z2079,Z2079⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6733 u16 16),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z599,Z4224,(R Z7591 u28 28),Z599⟩,⟨(R u127 Z1583 127),(R Z5070 u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2325,Z5584,Z2325,Z2325⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z6861 u52 52),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z917,Z4455,Z7826,Z917⟩,⟨Z1762,(R Z5180 u84 84),Z1762,Z1762⟩,⟨(R u121 Z2538 121),Z5685,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3509,Z7046,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z156,Z3776,(R (R Z7255 u28 28) u52 52),Z156⟩,⟨(R u71 Z1175 71),Z4696,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1976,Z5421,Z1976,Z1976⟩,⟨(R Z2767 u125 125),Z5860,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z3993 u76 76),(R Z7465 u16 16),(R u71 Z361 71)⟩,⟨Z1379,(R Z4834 u76 76),Z1379,Z1379⟩,⟨(R u121 Z2126 121),Z5515,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2928 u128 128),Z6756,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u14 Z669 14),Z4330,Z7642,(R u14 Z669 14)⟩,⟨Z1637,(R (R Z5104 u38 38) u84 84),Z1637,Z1637⟩,⟨(R u126 Z2377 126),(R Z5606 u38 38),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3337,(R Z6891 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z973,Z4486,Z973,Z973⟩,⟨Z1814,Z5219,Z1814,Z1814⟩,⟨Z2598,(R Z5710 u38 38),Z2598,Z2598⟩,⟨Z3574,(R Z7082 u82 82),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,Z7138,(R u1 Z18 1)⟩,⟨Z1074,(R Z4530 u38 38),Z1074,Z1074⟩,⟨Z1860,Z5243,Z1860,Z1860⟩,⟨Z2649,Z5761,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3826,(R Z7309 u82 82),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1217,(R (R Z4758 u76 76) u84 84),Z1217,Z1217⟩,⟨(R u71 Z2022 71),Z5446,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2818 126),(R Z6329 u16 16),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4131 u84 84),(R Z7515 u82 82),(R u65 Z421 65)⟩,⟨Z1473,(R Z4876 u76 76),Z1473,Z1473⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5539 u38 38),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u121 Z2963 121),(R (R Z6796 u28 28) u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4376,(R Z7725 u52 52),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z5130 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z5639,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3413,(R Z6922 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R Z7174 u82 82),(R u1 Z36 1)⟩,⟨Z1106,Z4582,Z1106,Z1106⟩,⟨Z1903,(R Z5264 u38 38),Z1903,Z1903⟩,⟨Z2703,Z5781,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z308 7),Z3861,(R (R (R Z7401 u16 16) u28 28) u82 82),(R u7 Z308 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4782 u76 76),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2062,Z5466,Z2062,Z2062⟩,⟨(R u127 Z2859 127),(R Z6551 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z496,(R Z4178 u84 84),(R (R Z7566 u52 52) u82 82),Z496⟩,⟨Z1553,(R Z4901 u76 76),Z1553,Z1553⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5567,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6834,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z849 65),Z4414,(R Z7762 u28 28),(R u65 Z849 65)⟩,⟨Z1744,(R Z5154 u84 84),Z1744,Z1744⟩,⟨(R u108 Z2493 108),Z5664,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3452,(R Z6982 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3739,(R Z7210 u82 82),(R Z87 u82 82)⟩,⟨(R u7 Z1146 7),Z4662,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1961,Z5299,Z1961,Z1961⟩,⟨Z2740,Z5835,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z329 71),Z3914,(R (R Z7444 u16 16) u28 28),(R u71 Z329 71)⟩,⟨Z1358,(R Z4819 u76 76),Z1358,Z1358⟩,⟨Z2083,Z5496,Z2083,Z2083⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6738 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z615,Z4235,(R Z7596 u28 28),Z615⟩,⟨(R u127 Z1592 127),(R Z5090 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2342 u125 125),Z5591,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z6867 u52 52),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z935,Z4461,Z935,Z935⟩,⟨Z1771,(R Z5188 u84 84),Z1771,Z1771⟩,⟨(R u121 Z2547 121),Z5690,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,Z7060,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z162,Z3783,Z7273,Z162⟩,⟨Z1187,Z4702,Z1187,Z1187⟩,⟨(R u7 Z1986 7),Z5426,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2772,Z5869,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z365 71),(R Z3998 u76 76),(R (R Z7477 u16 16) u52 52),(R u71 Z365 71)⟩,⟨(R Z1391 u123 123),(R Z4839 u76 76),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2157 u44 44),Z5519,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z2935 57),(R Z6764 u16 16),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u14 Z677 14),Z4342,(R (R Z7650 u28 28) u52 52),(R u14 Z677 14)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5109 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2388 126),Z5612,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3352,Z6895,Z3352,Z3352⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z4491,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1825,(R Z5224 u38 38),Z1825,Z1825⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z5726 u38 38),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3591,(R Z7090 u82 82),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R Z7150 u52 52),(R u65 Z22 65)⟩,⟨Z1078,(R Z4542 u38 38),Z1078,Z1078⟩,⟨Z1867,Z5248,Z1867,Z1867⟩,⟨Z2658,Z5766,Z2658,Z2658⟩⟩,⟨⟨(R u14 Z261 14),Z3830,Z7320,(R u14 Z261 14)⟩,⟨Z1228,(R (R Z4763 u76 76) u84 84),Z1228,Z1228⟩,⟨Z2035,Z5450,Z2035,Z2035⟩,⟨Z2829,Z6405,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z430 65),(R Z4142 u84 84),(R (R Z7524 u28 28) u82 82),(R u65 Z430 65)⟩,⟨Z1490,(R Z4881 u76 76),Z1490,Z1490⟩,⟨(R u107 Z2226 107),Z5545,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6806,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z804,Z4392,(R (R Z7739 u28 28) u52 52),Z804⟩,⟨(R u65 Z1704 65),(R Z5135 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,Z5645,Z2454,Z2454⟩,⟨Z3427,(R Z6934 u16 16),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R Z7191 u16 16),(R u1 Z40 1)⟩,⟨(R (R Z1124 u82 82) u94 94),Z4628,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z1920,Z5270,Z1920,Z1920⟩,⟨Z2713,Z5817,Z2713,Z2713⟩⟩,⟨⟨(R u7 Z315 7),Z3866,(R Z7412 u16 16),(R u7 Z315 7)⟩,⟨(R u121 Z1274 121),(R (R Z4802 u38 38) u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2069,Z5470,Z2069,Z2069⟩,⟨(R u127 Z2866 127),(R Z6717 u82 82),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z519 u43 43),Z4196,Z7581,(R Z519 u43 43)⟩,⟨Z1559,(R Z5061 u84 84),Z1559,Z1559⟩,⟨Z2310,Z5573,Z2310,Z2310⟩,⟨(R u62 Z3183 62),(R Z6843 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u65 Z856 65),Z4430,Z7798,(R u65 Z856 65)⟩,⟨Z1754,(R Z5168 u84 84),Z1754,Z1754⟩,⟨Z2507,Z5668,Z2507,Z2507⟩,⟨Z3489,(R (R Z6999 u28 28) u52 52),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3757,(R Z7225 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),Z4675,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1966,Z5304,Z1966,Z1966⟩,⟨Z2745,Z5845,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z333 71),Z3935,(R (R Z7450 u16 16) u28 28),(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),(R Z4823 u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2105 u43 43),Z5503,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z2911,Z6742,Z2911,Z2911⟩⟩,⟨⟨Z644,Z4244,Z7612,Z644⟩,⟨(R u127 Z1598 127),(R Z5095 u84 84),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2347 u125 125),Z5595,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3321,(R Z6883 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z942,(R Z4469 u38 38),Z942,Z942⟩,⟨(R Z1790 u43 43),Z5210,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2556,Z5695,Z2556,Z2556⟩,⟨Z3528,(R Z7071 u16 16),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z166,Z3789,(R Z7294 u16 16),Z166⟩,⟨Z1195,Z4713,Z1195,Z1195⟩,⟨(R u7 Z1993 7),Z5431,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2783 62),Z6149,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4010 u76 76),(R Z7490 u82 82),(R u71 Z369 71)⟩,⟨(R u90 Z1424 90),(R Z4844 u76 76),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 Z2163 108),Z5525,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u57 Z2939 57),(R (R Z6779 u16 16) u82 82),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4353,(R Z7680 u52 52),(R u7 Z719 7)⟩,⟨Z1659,(R Z5113 u84 84),Z1659,Z1659⟩,⟨Z2403,Z5625,Z2403,Z2403⟩,⟨Z3359,Z6900,Z3359,Z3359⟩⟩,⟨⟨Z1041,Z4500,Z1041,Z1041⟩,⟨Z1845,Z5229,Z1845,Z1845⟩,⟨Z2630,(R Z5733 u38 38),Z2630,Z2630⟩,⟨Z3596,Z7102,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,Z7121,(R u1 Z7 1)⟩,⟨Z1053,Z4506,Z1053,Z1053⟩,⟨(R u108 Z1852 108),Z5235,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2637 u52 52),(R Z5740 u38 38),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3806,(R Z7299 u16 16),(R (R Z192 u76 76) u84 84)⟩,⟨Z1200,Z4724,Z1200,Z1200⟩,⟨(R u71 Z2010 71),Z5437,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2806 126),(R Z6255 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4026 u76 76),(R Z7501 u82 82),(R u1 Z392 1)⟩,⟨Z1450,(R (R Z4853 u38 38) u76 76),Z1450,Z1450⟩,⟨(R u108 Z2173 108),Z5530,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u57 Z2944 57),(R Z6785 u16 16),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4358,(R (R Z7695 u28 28) u52 52),(R u71 Z733 71)⟩,⟨(R u1 Z1674 1),(R Z5120 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u107 Z2428 107),Z5630,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3380,Z6910,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R Z7156 u52 52),(R u65 Z28 65)⟩,⟨Z1086,Z4560,Z1086,Z1086⟩,⟨(R Z1894 u38 38),Z5254,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2665 u123 123),Z5772,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z292,Z3837,(R Z7333 u28 28),Z292⟩,⟨(R Z1233 u84 84),(R Z4770 u76 76),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2050,(R Z5457 u38 38),Z2050,Z2050⟩,⟨(R Z2850 u63 63),(R Z6493 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4158 u84 84),(R Z7539 u82 82),(R u14 Z453 14)⟩,⟨(R Z1499 u125 125),(R Z4889 u76 76),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5559,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6816 u52 52),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z809 u76 76),Z4400,(R Z7749 u28 28),(R Z809 u76 76)⟩,⟨Z1726,(R (R Z5144 u38 38) u84 84),Z1726,Z1726⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),(R Z5655 u38 38),(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3437,(R (R Z6949 u28 28) u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R Z7197 u16 16),(R u1 Z45 1)⟩,⟨(R u7 Z1132 7),Z4642,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1952,Z5286,Z1952,Z1952⟩,⟨(R Z2718 u84 84),Z5825,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u71 Z321 71),Z3876,(R (R Z7424 u16 16) u28 28),(R u71 Z321 71)⟩,⟨(R u90 Z1317 90),(R Z4810 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2076,Z5486,Z2076,Z2076⟩,⟨Z2881,Z6726,Z2881,Z2881⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4210 u38 38),(R Z7588 u28 28),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1580,(R Z5067 u84 84),Z1580,Z1580⟩,⟨Z2320,Z5579,Z2320,Z2320⟩,⟨(R u126 Z3207 126),Z6857,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z885 u26 26),Z4448,Z7818,(R Z885 u26 26)⟩,⟨Z1759,(R Z5174 u84 84),Z1759,Z1759⟩,⟨(R u57 Z2521 57),Z5682,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3503,(R Z7029 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,(R Z7246 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),Z4686,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1973,Z5418,Z1973,Z1973⟩,⟨Z2761,Z5855,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z340 7),(R Z3984 u76 76),(R Z7461 u16 16),(R u7 Z340 7)⟩,⟨Z1373,(R Z4831 u76 76),Z1373,Z1373⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5511,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2923,Z6748,Z2923,Z2923⟩⟩,⟨⟨Z651,Z4320,(R Z7632 u52 52),Z651⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5100 u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u62 Z2360 62),(R Z5602 u38 38),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3328,Z6888,Z3328,Z3328⟩⟩,⟨⟨(R Z968 u84 84),Z4476,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u107 Z1802 107),Z5216,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2584 u52 52),Z5702,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3547,(R Z7077 u16 16),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,(R Z7130 u28 28),(R u1 Z15 1)⟩,⟨Z1070,(R Z4524 u38 38),Z1070,Z1070⟩,⟨Z1856,Z5240,Z1856,Z1856⟩,⟨Z2643,(R Z5747 u38 38),Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,(R (R Z7305 u16 16) u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1207,(R (R Z4755 u76 76) u84 84),Z1207,Z1207⟩,⟨(R u71 Z2018 71),Z5441,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2813 126),(R Z6319 u16 16),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4042 u76 76),(R (R Z7512 u28 28) u82 82),(R u1 Z405 1)⟩,⟨Z1470,(R Z4862 u76 76),Z1470,Z1470⟩,⟨(R Z2187 u122 122),(R Z5536 u38 38),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2948 57),(R (R Z6791 u16 16) u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4362,Z7713,(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z5125 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2435 127),Z5635,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3386,Z6919,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R Z7165 u52 52),(R u65 Z32 65)⟩,⟨Z1100,Z4571,Z1100,Z1100⟩,⟨Z1899,(R Z5260 u38 38),Z1899,Z1899⟩,⟨Z2697,Z5777,Z2697,Z2697⟩⟩,⟨⟨(R Z297 u78 78),Z3858,(R (R Z7398 u16 16) u82 82),(R Z297 u78 78)⟩,⟨(R u57 Z1251 57),(R Z4778 u76 76),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2057,(R Z5461 u38 38),Z2057,Z2057⟩,⟨(R u127 Z2856 127),(R Z6525 u52 52),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4171 u84 84),(R (R Z7555 u52 52) u82 82),(R u90 Z486 90)⟩,⟨(R u62 Z1515 62),(R Z4896 u76 76),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5563,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u108 Z3117 108),(R Z6829 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u1 Z817 1),Z4409,(R (R Z7757 u28 28) u52 52),(R u1 Z817 1)⟩,⟨(R Z1738 u38 38),(R Z5150 u84 84),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u108 Z2487 108),(R Z5659 u38 38),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3446,Z6964,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R Z7204 u82 82),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),Z4654,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1956,Z5294,Z1956,Z1956⟩,⟨Z2726,Z5830,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z326 71),Z3881,(R Z7436 u16 16),(R u71 Z326 71)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R Z4815 u38 38) u76 76),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2080,Z5492,Z2080,Z2080⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6734 u82 82),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u14 Z602 14),Z4226,(R Z7592 u28 28),(R u14 Z602 14)⟩,⟨(R u127 Z1586 127),(R Z5071 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2332,(R Z5587 u38 38),Z2332,Z2332⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z6862,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z922,Z4456,Z7834,Z922⟩,⟨Z1763,(R Z5181 u84 84),Z1763,Z1763⟩,⟨(R u121 Z2541 121),Z5687,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3512,Z7048,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z158,Z3778,Z7258,Z158⟩,⟨Z1177,Z4698,Z1177,Z1177⟩,⟨Z1977,Z5423,Z1977,Z1977⟩,⟨(R Z2769 u125 125),Z5863,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z3994 u76 76),(R (R Z7466 u16 16) u52 52),(R u71 Z362 71)⟩,⟨Z1384,(R Z4835 u76 76),Z1384,Z1384⟩,⟨(R u121 Z2128 121),Z5516,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2929 u128 128),Z6757,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R (R u14 Z673 14) u16 16),Z4332,(R Z7646 u28 28),(R (R u14 Z673 14) u16 16)⟩,⟨Z1638,(R Z5105 u84 84),Z1638,Z1638⟩,⟨(R u126 Z2380 126),Z5609,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3339,Z6892,Z3339,Z3339⟩⟩,⟨⟨Z976,Z4488,Z976,Z976⟩,⟨Z1818,Z5220,Z1818,Z1818⟩,⟨(R Z2607 u122 122),(R Z5711 u38 38),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3575,(R Z7083 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,Z7145,(R u65 Z19 65)⟩,⟨Z1075,(R Z4532 u38 38),Z1075,Z1075⟩,⟨(R u108 Z1861 108),Z5244,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2651,Z5762,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3827,(R (R Z7310 u28 28) u82 82),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1222,(R (R Z4760 u76 76) u84 84),Z1222,Z1222⟩,⟨(R u71 Z2023 71),Z5447,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2821,(R (R Z6341 u16 16) u52 52),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z422 65),(R Z4132 u84 84),(R Z7517 u82 82),(R u65 Z422 65)⟩,⟨Z1484,(R Z4877 u76 76),Z1484,Z1484⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5540 u38 38),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z6798 u82 82),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4380 u38 38),(R Z7732 u52 52),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),(R Z5131 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2441 127),Z5640,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3422,Z6923,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,Z7176,(R u1 Z37 1)⟩,⟨Z1112,Z4584,Z1112,Z1112⟩,⟨Z1905,(R Z5265 u38 38),Z1905,Z1905⟩,⟨Z2704,Z5783,Z2704,Z2704⟩⟩,⟨⟨(R u7 Z309 7),Z3862,(R (R Z7404 u16 16) u82 82),(R u7 Z309 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4799 u76 76),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2064,Z5467,Z2064,Z2064⟩,⟨(R u127 Z2860 127),(R (R Z6563 u28 28) u52 52),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z499,(R Z4180 u84 84),Z7567,Z499⟩,⟨Z1554,(R Z5058 u84 84),Z1554,Z1554⟩,⟨Z2295,Z5568,Z2295,Z2295⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6837 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z851 65),Z4416,(R (R Z7768 u28 28) u52 52),(R u65 Z851 65)⟩,⟨Z1746,(R Z5155 u84 84),Z1746,Z1746⟩,⟨Z2495,Z5665,Z2495,Z2495⟩,⟨Z3454,Z6983,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3741,(R Z7217 u28 28),Z88⟩,⟨(R u7 Z1148 7),Z4663,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1962,Z5300,Z1962,Z1962⟩,⟨Z2741,Z5839,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z330 71),Z3915,(R (R Z7445 u16 16) u28 28),(R u71 Z330 71)⟩,⟨Z1361,(R Z4820 u76 76),Z1361,Z1361⟩,⟨(R u57 Z2089 57),Z5497,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2905,Z6739,Z2905,Z2905⟩⟩,⟨⟨Z618,Z4238,Z7598,Z618⟩,⟨(R u127 Z1594 127),(R (R Z5091 u38 38) u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2344 u125 125),Z5592,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3317,Z6868,Z3317,Z3317⟩⟩,⟨⟨Z938,Z4462,Z938,Z938⟩,⟨(R Z1787 u43 43),(R Z5190 u84 84),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2548 121),Z5691,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3522,(R (R Z7068 u16 16) u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z163,Z3784,Z7275,Z163⟩,⟨Z1189,Z4704,Z1189,Z1189⟩,⟨(R u7 Z1987 7),Z5427,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2774 62),Z5957,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4002 u76 76),(R (R Z7481 u16 16) u52 52),(R u71 Z366 71)⟩,⟨(R Z1392 u123 123),(R Z4841 u76 76),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2159 u44 44),(R Z5521 u38 38),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z2936 57),Z6767,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R u14 Z678 14) u16 16),Z4344,Z7660,(R (R u14 Z678 14) u16 16)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5110 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2391 126),Z5613,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3353,Z6896,Z3353,Z3353⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z4492,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1831,Z5225,Z1831,Z1831⟩,⟨(R (R Z2612 u82 82) u122 122),(R Z5727 u38 38),(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3593,(R Z7097 u28 28),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z7151,(R u65 Z23 65)⟩,⟨Z1079,(R Z4544 u38 38),Z1079,Z1079⟩,⟨Z1871,Z5250,Z1871,Z1871⟩,⟨(R Z2660 u123 123),Z5768,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u14 Z264 14),Z3831,Z7321,(R u14 Z264 14)⟩,⟨(R Z1229 u84 84),(R (R Z4764 u76 76) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2038,Z5451,Z2038,Z2038⟩,⟨Z2831,(R Z6409 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z431 65),(R Z4144 u84 84),(R (R Z7525 u28 28) u82 82),(R u65 Z431 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z4883 u76 76),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u107 Z2228 107),Z5546,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u57 Z3020 57),(R Z6808 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z4394,(R Z7741 u28 28),(R (R Z805 u76 76) u78 78)⟩,⟨Z1706,(R Z5136 u84 84),Z1706,Z1706⟩,⟨(R (R Z2475 u44 44) u64 64),Z5647,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3428,(R Z6937 u16 16),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R (R Z7192 u16 16) u28 28),(R u1 Z41 1)⟩,⟨(R Z1126 u94 94),Z4631,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1921,Z5271,Z1921,Z1921⟩,⟨(R Z2714 u84 84),Z5820,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z317 7),Z3868,(R (R Z7413 u16 16) u28 28),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R Z4803 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2070,Z5471,Z2070,Z2070⟩,⟨(R u127 Z2868 127),Z6719,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u107 Z535 107),Z4200,Z7582,(R u107 Z535 107)⟩,⟨Z1564,(R (R Z5062 u38 38) u84 84),Z1564,Z1564⟩,⟨Z2313,Z5574,Z2313,Z2313⟩,⟨(R u62 Z3191 62),(R (R Z6846 u28 28) u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z859 u82 82),Z4438,(R Z7801 u52 52),(R Z859 u82 82)⟩,⟨Z1755,(R Z5169 u84 84),Z1755,Z1755⟩,⟨(R u57 Z2509 57),Z5669,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3491,(R Z7007 u52 52),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3758,Z7227,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),Z4678,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1968,Z5305,Z1968,Z1968⟩,⟨Z2748,Z5847,Z2748,Z2748⟩⟩,⟨⟨Z334,Z3947,(R (R (R Z7451 u16 16) u28 28) u52 52),Z334⟩,⟨Z1368,(R Z4824 u76 76),Z1368,Z1368⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5504,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2914,Z6743,Z2914,Z2914⟩⟩,⟨⟨(R Z646 u78 78),Z4246,Z7613,(R Z646 u78 78)⟩,⟨Z1600,(R Z5096 u84 84),Z1600,Z1600⟩,⟨Z2348,Z5596,Z2348,Z2348⟩,⟨Z3322,Z6884,Z3322,Z3322⟩⟩,⟨⟨Z943,(R Z4470 u38 38),Z943,Z943⟩,⟨(R Z1791 u43 43),(R Z5211 u38 38),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2560,Z5696,Z2560,Z2560⟩,⟨Z3531,(R (R Z7072 u16 16) u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3792,(R Z7295 u16 16),(R (R Z188 u76 76) u84 84)⟩,⟨Z1196,Z4714,Z1196,Z1196⟩,⟨(R u7 Z1995 7),(R Z5432 u38 38),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2787 62),Z6151,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4018 u76 76),(R (R Z7491 u28 28) u82 82),(R u71 Z370 71)⟩,⟨Z1427,(R Z4845 u76 76),Z1427,Z1427⟩,⟨(R u108 Z2164 108),Z5526,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z2940 57),(R Z6780 u16 16),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4354,(R Z7688 u28 28),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R Z5115 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2405,Z5626,Z2405,Z2405⟩,⟨Z3372,Z6901,Z3372,Z3372⟩⟩,⟨⟨Z1044,Z4501,Z1044,Z1044⟩,⟨(R u108 Z1846 108),Z5230,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2632,(R Z5735 u38 38),Z2632,Z2632⟩,⟨Z3609,(R Z7105 u52 52),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3615,Z7123,(R u1 Z12 1)⟩,⟨Z1054,Z4508,Z1054,Z1054⟩,⟨(R u108 Z1853 108),(R Z5236 u38 38),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2638 u52 52),(R Z5741 u38 38),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z194,Z3808,(R Z7300 u16 16),Z194⟩,⟨Z1201,(R (R Z4751 u76 76) u84 84),Z1201,Z1201⟩,⟨(R u71 Z2012 71),Z5438,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2807 126),(R Z6305 u16 16),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4030 u76 76),(R Z7503 u82 82),(R u1 Z398 1)⟩,⟨Z1461,(R (R Z4856 u38 38) u76 76),Z1461,Z1461⟩,⟨(R u108 Z2175 108),(R Z5532 u38 38),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u57 Z2945 57),(R Z6786 u16 16),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4359,Z7698,(R u71 Z736 71)⟩,⟨(R u1 Z1675 1),(R Z5121 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2429,Z5632,Z2429,Z2429⟩,⟨Z3382,Z6912,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,Z7157,(R u65 Z29 65)⟩,⟨Z1087,Z4564,Z1087,Z1087⟩,⟨(R Z1895 u38 38),Z5255,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2693,Z5774,Z2693,Z2693⟩⟩,⟨⟨(R Z294 u78 78),Z3839,Z7334,(R Z294 u78 78)⟩,⟨(R Z1234 u84 84),(R Z4771 u76 76),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2052 u38 38),(R Z5458 u38 38),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2851 u63 63),(R Z6495 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u14 Z458 14),(R Z4160 u84 84),(R (R Z7544 u52 52) u82 82),(R u14 Z458 14)⟩,⟨(R u62 Z1504 62),(R Z4890 u76 76),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5560,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6818,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4403,(R Z7751 u28 28),(R (R Z810 u76 76) u78 78)⟩,⟨Z1732,(R (R Z5145 u38 38) u84 84),Z1732,Z1732⟩,⟨(R u108 Z2481 108),(R Z5656 u38 38),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3439,(R Z6950 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R Z7199 u16 16),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),Z4644,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1953,Z5288,Z1953,Z1953⟩,⟨Z2719,Z5826,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),Z3877,(R Z7427 u16 16),(R u71 Z322 71)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z4811 u76 76),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2077,Z5488,Z2077,Z2077⟩,⟨Z2888,(R Z6729 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4212 u38 38),(R Z7589 u28 28),(R (R Z570 u28 28) u44 44)⟩,⟨Z1581,(R Z5068 u84 84),Z1581,Z1581⟩,⟨Z2322,Z5581,Z2322,Z2322⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6858,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z887,Z4451,Z7820,Z887⟩,⟨Z1760,(R Z5175 u84 84),Z1760,Z1760⟩,⟨(R u57 Z2522 57),Z5683,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3505,(R Z7038 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3764,(R Z7250 u28 28),Z141⟩,⟨(R u71 Z1172 71),Z4688,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1974,Z5419,Z1974,Z1974⟩,⟨Z2764,Z5857,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z341 7),(R Z3990 u76 76),(R Z7462 u16 16),(R u7 Z341 7)⟩,⟨Z1375,(R Z4832 u76 76),Z1375,Z1375⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5513,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z2925 u128 128),(R Z6749 u16 16),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u14 Z657 14),Z4322,(R Z7633 u28 28),(R u14 Z657 14)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5102 u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z5604 u38 38),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3333,Z6889,Z3333,Z3333⟩⟩,⟨⟨Z969,Z4482,Z969,Z969⟩,⟨(R u107 Z1805 107),Z5217,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2586 u52 52),Z5703,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3550,(R Z7079 u16 16),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R Z7132 u28 28),(R u1 Z16 1)⟩,⟨Z1072,(R Z4526 u38 38),Z1072,Z1072⟩,⟨(R u108 Z1858 108),Z5241,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2645,(R Z5748 u38 38),Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,(R Z7307 u82 82),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1210,(R (R Z4756 u76 76) u84 84),Z1210,Z1210⟩,⟨(R u71 Z2019 71),(R Z5443 u38 38),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2815 126),(R Z6321 u16 16),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4124 u84 84),(R Z7513 u82 82),(R u65 Z415 65)⟩,⟨Z1471,(R Z4863 u76 76),Z1471,Z1471⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5537 u38 38),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u121 Z2961 121),(R Z6794 u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4364,Z7715,(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R (R Z5127 u38 38) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2437 127),Z5636,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3388,Z6920,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3663,(R Z7170 u52 52),(R u65 Z33 65)⟩,⟨Z1101,Z4576,Z1101,Z1101⟩,⟨Z1900,(R Z5262 u38 38),Z1900,Z1900⟩,⟨Z2698,Z5779,Z2698,Z2698⟩⟩,⟨⟨(R Z298 u78 78),Z3859,(R (R Z7399 u16 16) u82 82),(R Z298 u78 78)⟩,⟨(R u57 Z1253 57),(R Z4780 u76 76),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2058,(R Z5462 u38 38),Z2058,Z2058⟩,⟨Z2857,(R Z6527 u52 52),Z2857,Z2857⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4172 u84 84),(R (R Z7559 u52 52) u82 82),(R (R Z488 u76 76) u78 78)⟩,⟨(R u62 (R u14 Z1516 14) 62),(R Z4898 u76 76),(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨(R u108 Z2280 108),Z5564,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),Z6831,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z819 1),Z4410,(R Z7760 u28 28),(R u1 Z819 1)⟩,⟨Z1741,(R Z5151 u84 84),Z1741,Z1741⟩,⟨Z2489,(R Z5660 u38 38),Z2489,Z2489⟩,⟨Z3447,(R Z6969 u52 52),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R (R Z7205 u28 28) u82 82),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),Z4658,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,Z5295,Z1957,Z1957⟩,⟨Z2729,Z5832,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z327 71),(R Z3895 u76 76),(R Z7437 u16 16),(R u71 Z327 71)⟩,⟨Z1341,(R Z4816 u76 76),Z1341,Z1341⟩,⟨Z2081,Z5494,Z2081,Z2081⟩,⟨(R Z2902 u64 64),Z6735,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u14 Z605 14),Z4228,(R Z7594 u28 28),(R u14 Z605 14)⟩,⟨(R u127 Z1588 127),(R Z5088 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2334,Z5588,Z2334,Z2334⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z6864,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z926,Z4458,(R Z7835 u52 52),Z926⟩,⟨Z1764,(R Z5185 u84 84),Z1764,Z1764⟩,⟨(R u121 Z2542 121),Z5688,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3515,(R Z7051 u52 52),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z159,Z3780,Z7265,Z159⟩,⟨Z1182,Z4699,Z1182,Z1182⟩,⟨(R u7 Z1981 7),Z5424,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2770 u125 125),Z5864,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z3995 u76 76),(R Z7469 u16 16),(R u71 Z363 71)⟩,⟨(R Z1389 u123 123),(R Z4836 u76 76),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2136,Z5517,Z2136,Z2136⟩,⟨(R Z2930 u128 128),Z6759,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R (R u14 Z675 14) u16 16),Z4338,(R Z7647 u28 28),(R (R u14 Z675 14) u16 16)⟩,⟨Z1640,(R Z5107 u84 84),Z1640,Z1640⟩,⟨(R u126 Z2382 126),Z5610,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3341,Z6893,Z3341,Z3341⟩⟩,⟨⟨Z982,Z4489,Z982,Z982⟩,⟨Z1819,Z5222,Z1819,Z1819⟩,⟨(R (R Z2608 u82 82) u122 122),(R Z5714 u38 38),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3579,(R Z7084 u82 82),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,Z7146,(R u65 Z20 65)⟩,⟨Z1076,(R Z4535 u38 38),Z1076,Z1076⟩,⟨(R u108 Z1862 108),Z5245,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2652,Z5764,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3828,(R Z7311 u82 82),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1223,(R (R Z4761 u76 76) u84 84),Z1223,Z1223⟩,⟨Z2024,Z5448,Z2024,Z2024⟩,⟨Z2825,(R (R Z6343 u16 16) u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),(R Z4136 u84 84),(R (R Z7520 u52 52) u82 82),(R u65 Z424 65)⟩,⟨Z1485,(R Z4879 u76 76),Z1485,Z1485⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5543,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6801 u82 82),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z754,Z4382,(R Z7734 u28 28),Z754⟩,⟨(R u65 Z1701 65),(R Z5132 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z5641,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3424,(R (R Z6932 u16 16) u82 82),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R Z7178 u28 28),(R u1 Z38 1)⟩,⟨Z1118,Z4622,Z1118,Z1118⟩,⟨Z1914,(R Z5266 u38 38),Z1914,Z1914⟩,⟨Z2706,Z5784,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z312 7),Z3863,(R (R (R Z7409 u16 16) u52 52) u82 82),(R u7 Z312 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4800 u76 76),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2067,Z5468,Z2067,Z2067⟩,⟨(R u127 Z2862 127),Z6713,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z514,(R Z4182 u84 84),(R Z7568 u28 28),Z514⟩,⟨Z1555,(R Z5059 u84 84),Z1555,Z1555⟩,⟨Z2302,Z5569,Z2302,Z2302⟩,⟨(R u62 Z3181 62),(R Z6840 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z853 65),Z4422,(R Z7789 u52 52),(R u65 Z853 65)⟩,⟨Z1750,(R Z5165 u84 84),Z1750,Z1750⟩,⟨(R u108 Z2498 108),Z5666,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3456,(R Z6990 u52 52),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3754,Z7220,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),Z4666,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1963,Z5301,Z1963,Z1963⟩,⟨Z2743,Z5843,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z331 71),Z3918,(R (R Z7446 u16 16) u28 28),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),(R Z4821 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2100 57),Z5500,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2908,Z6740,Z2908,Z2908⟩⟩,⟨⟨Z625,Z4240,Z7605,Z625⟩,⟨(R u127 Z1595 127),(R Z5092 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2345 u125 125),Z5593,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3318,Z6875,Z3318,Z3318⟩⟩,⟨⟨Z940,Z4463,Z940,Z940⟩,⟨Z1788,Z5208,Z1788,Z1788⟩,⟨(R u121 Z2550 121),Z5693,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3524,(R Z7069 u16 16),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z164,Z3786,(R Z7285 u52 52),Z164⟩,⟨Z1193,Z4710,Z1193,Z1193⟩,⟨(R u7 Z1990 7),Z5428,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2777 62),Z5959,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4004 u76 76),(R (R Z7486 u16 16) u52 52),(R u71 Z367 71)⟩,⟨(R Z1393 u123 123),(R Z4842 u76 76),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2161,Z5522,Z2161,Z2161⟩,⟨(R u57 Z2937 57),Z6771,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z705,Z4346,(R Z7665 u52 52),Z705⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5111 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2396 u78 78),Z5614,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3355,Z6898,Z3355,Z3355⟩⟩,⟨⟨Z1023,Z4494,Z1023,Z1023⟩,⟨(R (R Z1842 u44 44) u52 52),Z5227,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2613,(R Z5730 u38 38),Z2613,Z2613⟩,⟨Z3594,Z7099,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,Z7152,(R u65 Z25 65)⟩,⟨Z1081,(R Z4546 u38 38),Z1081,Z1081⟩,⟨Z1885,Z5251,Z1885,Z1885⟩,⟨(R Z2661 u123 123),Z5769,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R Z270 u38 38),Z3832,(R Z7322 u28 28),(R Z270 u38 38)⟩,⟨(R Z1230 u84 84),(R (R Z4765 u76 76) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2047,Z5452,Z2047,Z2047⟩,⟨Z2838,(R Z6411 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z436,(R (R Z4146 u38 38) u84 84),(R (R (R Z7529 u28 28) u52 52) u82 82),Z436⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z4885 u76 76),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u107 Z2233 107),Z5547,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u57 Z3022 57),Z6810,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4396,(R Z7743 u28 28),(R (R Z806 u76 76) u78 78)⟩,⟨Z1712,(R (R Z5138 u38 38) u84 84),Z1712,Z1712⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),Z5648,(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3430,(R Z6938 u16 16),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3706,(R Z7193 u16 16),(R u1 Z42 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z4636,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z1922,Z5273,Z1922,Z1922⟩,⟨(R Z2715 u84 84),Z5821,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u71 Z318 71),Z3873,(R Z7415 u16 16),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R Z4806 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2071,Z5482,Z2071,Z2071⟩,⟨(R u127 Z2869 127),Z6720,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u107 Z538 107),Z4203,Z7583,(R u107 Z538 107)⟩,⟨Z1574,(R Z5063 u84 84),Z1574,Z1574⟩,⟨Z2316,Z5575,Z2316,Z2316⟩,⟨(R u62 Z3192 62),Z6848,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z868,Z4442,Z7802,Z868⟩,⟨Z1756,(R Z5170 u84 84),Z1756,Z1756⟩,⟨(R u57 Z2512 57),Z5670,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3498,Z7009,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3759,(R Z7238 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),Z4680,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1969,Z5307,Z1969,Z1969⟩,⟨Z2749,Z5848,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z3978 u76 76) u84 84),(R (R Z7452 u16 16) u28 28),(R u7 Z335 7)⟩,⟨Z1369,(R Z4826 u76 76),Z1369,Z1369⟩,⟨(R u121 Z2115 121),Z5506,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2916,Z6745,Z2916,Z2916⟩⟩,⟨⟨(R Z647 u78 78),Z4248,Z7615,(R Z647 u78 78)⟩,⟨Z1606,(R Z5097 u84 84),Z1606,Z1606⟩,⟨(R u62 Z2351 62),(R Z5598 u38 38),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3323,Z6885,Z3323,Z3323⟩⟩,⟨⟨(R Z964 u84 84),(R Z4471 u38 38),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u107 Z1796 107),Z5212,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2566,Z5698,Z2566,Z2566⟩,⟨Z3534,(R Z7073 u16 16),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3801,(R Z7296 u16 16),(R Z189 u76 76)⟩,⟨Z1197,Z4715,Z1197,Z1197⟩,⟨(R u7 Z1996 7),Z5433,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2790 62),(R Z6195 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z386,(R Z4020 u76 76),(R Z7494 u82 82),Z386⟩,⟨(R u90 Z1433 90),(R Z4846 u76 76),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 Z2166 108),Z5527,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z2941 57),(R Z6781 u16 16),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4355,(R Z7689 u28 28),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R (R Z5116 u38 38) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2423 u43 43),Z5627,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3373,(R Z6903 u82 82),Z3373,Z3373⟩⟩,⟨⟨Z1046,Z4502,Z1046,Z1046⟩,⟨Z1847,Z5231,Z1847,Z1847⟩,⟨Z2633,(R Z5736 u38 38),Z2633,Z2633⟩,⟨Z3610,Z7107,Z3610,Z3610⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39471 ok39471)
