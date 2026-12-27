import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s35592 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162443) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 125354795368472) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614661) (lf 8412580091001303466042) (lf 114912455614661) (lf 114912455614661)) (node (lf 15504023753) (lf 7231799298206673846292) (lf 15504023753) (lf 15504023753))) (node (node (lf 79790579942186610048679940) (lf 3424633) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130303739076749) (lf 109961632350248) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465225) (lf 9150611991234194735176) (lf 5436465225) (lf 5436465225)) (node (lf 132507192090831) (lf 828755799991205910) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14161191059) (lf 126454307012619) (lf 14161191059) (lf 14161191059)) (node (lf 12416491669) (lf 1008926173768187994) (lf 12416491669) (lf 12416491669)) (node (lf 1843401) (lf 7453115184498247565320) (lf 1843401) (lf 1843401)) (node (lf 16577781943) (lf 6272640672762163413028) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572181645) (lf 963875882433953856) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526449) (lf 7896026213243641315372) (lf 12953526449) (lf 12953526449)) (node (lf 15101321377) (lf 1071957875511640072) (lf 15101321377) (lf 15101321377)) (node (lf 3293463) (lf 909828291610361904) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 136347495235608) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712329) (lf 8855419042361449857082) (lf 1712329) (lf 1712329)) (node (lf 61030076604459) (lf 828753600833699860) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1400971) (lf 10470088715) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 1026915283510263852) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 9150621011627589025888) (lf 1728595) (lf 1728595)) (node (lf 1657386792527724592) (lf 8191237156723686408214) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1286293) (lf 123154362794024) (lf 1286293) (lf 1286293)) (node (lf 12416639127) (lf 1080992563899269226) (lf 12416639127) (lf 12416639127)) (node (lf 122610379350219) (lf 6493929528659879837704) (lf 122610379350219) (lf 122610379350219)) (node (lf 892989) (lf 1071957877390688292) (lf 892989) (lf 892989))) (node (node (lf 14966595743) (lf 1035937874518523976) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 8412616112101741101100) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 5682263784414951669772) (lf 15369789603) (lf 15369789603)) (node (lf 3211559) (lf 999906881764573252) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3539301) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 1026922976333217816) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 8633977051981774651456) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 7453376399873705295892) (lf 1941613) (lf 1941613))) (node (node (lf 647199) (lf 109960223064088) (lf 647199) (lf 647199)) (node (lf 35737416572945) (lf 864793393506025530) (lf 35737416572945) (lf 35737416572945)) (node (lf 14832787653) (lf 936830094608564244) (lf 14832787653) (lf 14832787653)) (node (lf 974899) (lf 7453376403172240179226) (lf 974899) (lf 974899))) (node (node (lf 963870386419851398) (lf 1035922479140667403) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 32439015923739) (lf 963872580610506792) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843421) (lf 7305631303900850290696) (lf 1843421) (lf 1843421)) (node (lf 3293443) (lf 909828290939273254) (lf 3293443) (lf 3293443))) (node (node (lf 87046201075363972919787536) (lf 1008926172627337306) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15369543813) (lf 8264979114614571089974) (lf 15369543813) (lf 15369543813)) (node (lf 125909316706469) (lf 6493929530858903093260) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522861) (lf 8781587035567761784900) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 1117010363385823256) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 8412679177889687191624) (lf 6375989323) (lf 6375989323)) (node (lf 15906676909) (lf 7305631311597431685142) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731785) (lf 94568470110252) (lf 2214731785) (lf 2214731785)) (node (lf 131954281685164) (lf 1080969474155085888) (lf 131954281685164) (lf 131954281685164)) (node (lf 14430134423) (lf 101166881873968) (lf 14430134423) (lf 14430134423)) (node (lf 958565) (lf 7231916398394055458848) (lf 958565) (lf 958565))) (node (node (lf 102814874558611) (lf 1116992772206690358) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581239) (lf 1080973869248479272) (lf 1581239) (lf 1581239)) (node (lf 14967070935) (lf 6494019600652427411464) (lf 14967070935) (lf 14967070935)) (node (lf 3260685) (lf 882806693443436586) (lf 3260685) (lf 3260685))) (node (node (lf 11476967587) (lf 1080990361923141643) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 8043744286519220420662) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504007367) (lf 7674638245168773726220) (lf 15504007367) (lf 15504007367)) (lf 3375425)))) (node (node (node (node (lf 286727) (lf 3391821) (lf 286727) (lf 286727)) (node (lf 30239321546787) (lf 136349911810072) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027399367) (lf 8265042167208377647162) (lf 14027399367) (lf 14027399367)) (node (lf 16712081637) (lf 8191029990041315360788) (lf 16712081637) (lf 16712081637))) (node (node (lf 79791760605869320014209030) (lf 3539321) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1062944631225090188) (lf 125354795368488) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7583965257) (lf 9150639012831959007304) (lf 7583965257) (lf 7583965257)) (node (lf 16175194287) (lf 7305703369191469744150) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 131951865421936) (lf 12013756563) (lf 12013756563)) (node (lf 11946721428) (lf 1080983767806247002) (lf 11946721428) (lf 11946721428)) (node (lf 136354475983048) (lf 5903624711100845686792) (lf 136354475983048) (lf 136354475983048)) (node (lf 206716307161204) (lf 7453232293481722200100) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 990878240020267148) (lf 1026926277217255488) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115221553312) (lf 7084387488397454164012) (lf 106115221553312) (lf 106115221553312)) (node (lf 123709890896033) (lf 8191237149027105013768) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162395) (lf 7453367408067613327408) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 1008900880973791256) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 8855446063959214129210) (lf 1663051) (lf 1663051)) (node (lf 109412288167125515646877738) (lf 7674593213570546450452) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 95118293049477) (lf 117656804573195) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433767) (lf 1116987276057837612) (lf 1433767) (lf 1433767)) (node (lf 1761491) (lf 9150666049822886068324) (lf 1761491) (lf 1761491)) (node (lf 16175194321) (lf 8191264178321450680342) (lf 16175194321) (lf 16175194321))) (node (node (lf 30238650343447) (lf 126453166161960) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388631) (lf 900814488306286632) (lf 12282388631) (lf 12282388631)) (node (lf 999920078253867210) (lf 7453160220494521352200) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1933532) (lf 7674737337554715590692) (lf 1933532) (lf 1933532))) (node (node (lf 1302679) (lf 1080973870792310856) (lf 1302679) (lf 1302679)) (node (lf 14161633475) (lf 9150548925446248644652) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 6272559594774731063308) (lf 15772442819) (lf 15772442819)) (node (lf 3326247) (lf 999907981276201030) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3457383) (lf 2483200005) (lf 2483200005)) (node (lf 129204361715875) (lf 900825483422728216) (lf 129204361715875) (lf 129204361715875)) (node (lf 6241787973) (lf 8412679173491640680512) (lf 6241787973) (lf 6241787973)) (node (lf 7315742765) (lf 8191264177221939052564) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695883) (lf 123154362794008) (lf 1695883) (lf 1695883)) (node (lf 91882494582086001678942224) (lf 1008908581582143546) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1810581) (lf 101165405528090) (lf 1810581) (lf 1810581)) (node (lf 811091) (lf 6125057710773940551712) (lf 811091) (lf 811091))) (node (node (lf 18143619768329) (lf 1116987274648551468) (lf 18143619768329) (lf 18143619768329)) (node (lf 94905178115550791936065562) (lf 1053944574500093992) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690034775) (lf 6272631650169745866760) (lf 53332690034775) (lf 53332690034775)) (node (lf 3514795) (lf 7305793449980110340134) (lf 3514795) (lf 3514795))) (node (node (lf 105563922088092) (lf 1035951068658057312) (lf 105563922088092) (lf 105563922088092)) (node (lf 56629748359235) (lf 8855274924974350483510) (lf 56629748359235) (lf 56629748359235)) (node (lf 130307497435301) (lf 7453160222693544607756) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309873) (lf 8781587036667273412678) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3457393) (lf 319495) (lf 319495)) (node (lf 59926672416781) (lf 1035951066443415576) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449862223) (lf 9150548940839411433544) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929871) (lf 6125057705276382412822) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5436088337) (lf 105563586355264) (lf 5436088337) (lf 5436088337)) (node (lf 3691405331) (lf 1008916278163537992) (lf 3691405331) (lf 3691405331)) (node (lf 16577650887) (lf 111063023444042) (lf 16577650887) (lf 16577650887)) (node (lf 8121147447) (lf 891813892027105312) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073868947) (lf 981886982677020730) (lf 120409073868947) (lf 120409073868947)) (node (lf 1532087) (lf 1080981565829988392) (lf 1532087) (lf 1532087)) (node (lf 14967038159) (lf 7674611221371986198536) (lf 14967038159) (lf 14967038159)) (node (lf 3244303) (lf 999900283755282474) (lf 3244303) (lf 3244303))) (node (node (lf 12013854883) (lf 1080992562758418538) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 8855401025763917086774) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 999900281742016524) (lf 16040911015) (lf 16040911015)) (lf 3522881)))) (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 109955994943512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512009) (lf 8855337977568157040698) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664420122824) (lf 7231844334202947633172) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 13422895238) (lf 3391869) (lf 13422895238) (lf 13422895238)) (node (lf 3288719399) (lf 136349911810088) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573321) (lf 9150611998930776129622) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911055) (lf 891813891356016662) (lf 16040911055) (lf 16040911055))) (node (node (lf 1243006692703223812) (lf 100064618266664) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 65424633159703) (lf 1053965468576858208) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398278219) (lf 828743704423596040) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039993) (lf 828759099465662500) (lf 2039993) (lf 2039993))) (node (node (lf 2214846487) (lf 1080969472745799744) (lf 2214846487) (lf 2214846487)) (node (lf 5570601027) (lf 8855274919476792344620) (lf 5570601027) (lf 5570601027)) (node (lf 6913040483) (lf 8191246156226359771144) (lf 6913040483) (lf 6913040483)) (node (lf 3178785) (lf 7674737344151785357360) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 1333088032240467976) (lf 900819985864507416) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 120410416439491) (lf 8855491099955487916090) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411962027) (lf 7453277320681902964756) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 94568470126730) (lf 10469179403) (lf 94568470126730) (lf 94568470126730)) (node (lf 35737416622121) (lf 963870386285101110) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698602707) (lf 891787500862357512) (lf 14698602707) (lf 14698602707)) (node (lf 16175177905) (lf 7453223280784909303834) (lf 16175177905) (lf 16175177905))) (node (node (lf 84022336846697872777953286) (lf 136348502523944) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 864791188308672552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999919527894007962) (lf 7305604282303086018568) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1958111) (lf 828755801064947750) (lf 1958111) (lf 1958111))) (node (node (lf 35736342749209) (lf 1008923973335646294) (lf 35736342749209) (lf 35736342749209)) (node (lf 6778593349) (lf 8634103141776224976940) (lf 6778593349) (lf 6778593349)) (node (lf 13134604257418382426180) (lf 7305577262904345001996) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3162411) (lf 1071967774337515594) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3441003) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695816810634) (lf 963880277192015896) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12249124504285802479628) (lf 8634085138372831739968) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 893029) (lf 6125012669280108625942) (lf 893029) (lf 893029))) (node (node (lf 1433759) (lf 128649974185991) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 1080966175620202554) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 101166076616740) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 7453223284083444187168) (lf 2023651) (lf 2023651))) (node (node (lf 1261025489527685128) (lf 963870384875814966) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12550758555) (lf 1008911876090232872) (lf 12550758555) (lf 12550758555)) (node (lf 105784551419033653416149022) (lf 7453223270889304653832) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211529) (lf 7453376409769309945894) (lf 3211529) (lf 3211529))) (node (node (lf 123158188531868) (lf 1117015861950873696) (lf 123158188531868) (lf 123158188531868)) (node (lf 47834057990211) (lf 7896107283534492270646) (lf 47834057990211) (lf 47834057990211)) (node (lf 61029808365607) (lf 7453205258689818394636) (lf 61029808365607) (lf 61029808365607)) (lf 3522871))) (node (node (node (lf 1368199) (lf 3359091) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 1117018059967332376) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 8634058121173113978952) (lf 16040730831) (lf 16040730831)) (node (lf 61030076833839) (lf 7453223278585886048278) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812111379) (lf 117658214293590) (lf 1812111379) (lf 1812111379)) (node (lf 1466515) (lf 1080973872201597000) (lf 1466515) (lf 1466515)) (node (lf 135804653068487) (lf 936856482887630916) (lf 135804653068487) (lf 135804653068487)) (node (lf 2040055) (lf 7305793446681575456800) (lf 2040055) (lf 2040055))) (node (node (lf 8043618171440365453450) (lf 1035930175722176523) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1499295) (lf 1026943867054456872) (lf 1499295) (lf 1499295)) (node (lf 53332689952801) (lf 7453277314084833198088) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178773) (lf 7674728333653995716650) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 94568469331992) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 8634103147273783115830) (lf 1646665) (lf 1646665)) (node (lf 131407143526599) (lf 7453376395475658784780) (lf 131407143526599) (lf 131407143526599)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 125351036780568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455598217) (lf 9150548933142830039098) (lf 114912455598217) (lf 114912455598217)) (node (lf 136355549855944) (lf 8191075026037589147668) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 352267) (lf 3506557) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 900814493943660588) (lf 7449468967) (lf 7449468967)) (node (lf 131955422773448) (lf 9150612001129799385178) (lf 131955422773448) (lf 131955422773448)) (node (lf 1657386792662171728) (lf 1071957876451164182) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 151734215417860) (lf 109960223064104) (lf 151734215417860) (lf 151734215417860)) (node (lf 11437512780695877238806) (lf 1080989265364385892) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357961290) (lf 7674512142180183867400) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007725) (lf 891813892295540772) (lf 1007725) (lf 1007725))) (node (node (lf 6375596055) (lf 981894678989979720) (lf 6375596055) (lf 6375596055)) (node (lf 97322144410151951708749891) (lf 9150449846254446313516) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6913024067) (lf 8781559980984648679432) (lf 6913024067) (lf 6913024067)) (node (lf 3326241) (lf 8781560002974881234992) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 900822184887795736) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982089117834) (lf 8043681241621995257920) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1071986469458690218) (lf 7305793440084505690132) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 647185) (lf 100064618266648) (lf 647185) (lf 647185)) (node (lf 26941055115281) (lf 1035927980323160118) (lf 26941055115281) (lf 26941055115281)) (node (lf 14698569875) (lf 1071931486360158216) (lf 14698569875) (lf 14698569875)) (node (lf 1007733) (lf 7453277323980437848090) (lf 1007733) (lf 1007733))) (node (node (lf 118209782145171) (lf 963864887586111532) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711688377) (lf 1080963973643681832) (lf 16711688377) (lf 16711688377)) (node (lf 794717) (lf 6125039683181291503624) (lf 794717) (lf 794717)) (node (lf 3195139) (lf 7453277330577507614758) (lf 3195139) (lf 3195139))) (node (node (lf 53330676293657) (lf 1035945568885194763) (lf 53330676293657) (lf 53330676293657)) (node (lf 15369543875) (lf 8855491092258906521644) (lf 15369543875) (lf 15369543875)) (node (lf 13134604257418382180388) (lf 8781316788803793485836) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3309867) (lf 7674737355146901635140) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 1053952271081603096) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 8855491103254022799424) (lf 5436465223) (lf 5436465223)) (node (lf 15906726117) (lf 6051252714582900473878) (lf 15906726117) (lf 15906726117))) (node (node (lf 1140957193) (lf 136348770959384) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564880044) (lf 1008911880117026880) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12618104422856248672326) (lf 101166210834470) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1859763) (lf 7305658338692754096160) (lf 1859763) (lf 1859763))) (node (node (lf 10404224882845061103626) (lf 1035927976698888203) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4362575917) (lf 981894675969933352) (lf 4362575917) (lf 4362575917)) (node (lf 123710025195679) (lf 7305658325498614562824) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326217) (lf 8781559997477323096102) (lf 3326217) (lf 3326217))) (node (node (lf 2886000675) (lf 1080989263955099748) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 8486403093894271664182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400242012121219142) (lf 7453232280287582666764) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473723))) (node (node (node (lf 22541666230281) (lf 3539315) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125901) (lf 94568469332008) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 8634085142770878251080) (lf 14966972615) (lf 14966972615)) (node (lf 13503521126143398363182) (lf 7453232285785140805654) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 3422740499) (lf 123155772432480) (lf 3422740499) (lf 3422740499)) (node (lf 12550824083) (lf 1026938373254447190) (lf 12550824083) (lf 12550824083)) (node (lf 1761481) (lf 999913474740699216) (lf 1761481) (lf 1761481)) (node (lf 2023655) (lf 7674737335355692335136) (lf 2023655) (lf 2023655))) (node (node (lf 86322065875085) (lf 1080966174479351866) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223011888) (lf 1080992560946429992) (lf 175926223011888) (lf 175926223011888)) (node (lf 1585320401323032608) (lf 891813890416492552) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3162391) (lf 8191264189316566958122) (lf 3162391) (lf 3162391))) (node (node (lf 10773096719422698307588) (lf 109961632350232) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535120437257) (lf 9150666024534118629430) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805189808295) (lf 8781559983183671934988) (lf 135805189808295) (lf 135805189808295)) (lf 3293511))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 126454307012632) (lf 15369281669) (lf 15369281669)) (node (lf 13490512069) (lf 9150449853951027707962) (lf 13490512069) (lf 13490512069)) (node (lf 16712081639) (lf 7305586274501646270484) (lf 16712081639) (lf 16712081639))) (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 792728653582860428) (lf 117658213859368) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510223439) (lf 8855473093253559795784) (lf 6510223439) (lf 6510223439)) (node (lf 132507192090799) (lf 7453250300183650320406) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10403111059) (lf 126454307315814) (lf 10403111059) (lf 10403111059)) (node (lf 12349489316) (lf 1026940572277702746) (lf 12349489316) (lf 12349489316)) (node (lf 2040033) (lf 7674476113383164837896) (lf 2040033) (lf 2040033)) (node (lf 16577650871) (lf 6494001601647080685604) (lf 16577650871) (lf 16577650871))) (node (node (lf 720662262378037388) (lf 981890280943468608) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953526433) (lf 8264961094718503436332) (lf 12953526433) (lf 12953526433)) (node (lf 123710025113761) (lf 7305793433487435923464) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326231) (lf 936849889374634032) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1138823) (lf 3473755) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652230) (lf 837764092583575576) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027399305) (lf 9150566947541339553850) (lf 14027399305) (lf 14027399305)) (node (lf 109412288176133265261609034) (lf 7231871355800711905300) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1663115) (lf 9060024331) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 1035922482765021228) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 9150666047623862812768) (lf 6107619411) (lf 6107619411)) (node (lf 16175194349) (lf 7674737329858134196246) (lf 16175194349) (lf 16175194349))) (node (node (lf 1220741) (lf 123154631229480) (lf 1220741) (lf 1220741)) (node (lf 16577405111) (lf 1117021360918298730) (lf 16577405111) (lf 16577405111)) (node (lf 122610245066955) (lf 828744803935240200) (lf 122610245066955) (lf 122610245066955)) (node (lf 761917) (lf 7305793448880598712356) (lf 761917) (lf 761917))) (node (node (lf 10671579287) (lf 1035937872303685643) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 8486403088396713525292) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 5903624713299868942348) (lf 15772475619) (lf 15772475619)) (node (lf 3227943) (lf 1071964475802632260) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3359079) (lf 1409392645) (lf 1409392645)) (node (lf 129204361732267) (lf 1035930175722176536) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436432453) (lf 8855337980866691924032) (lf 5436432453) (lf 5436432453)) (node (lf 7584194667) (lf 7674737328758622568468) (lf 7584194667) (lf 7584194667))) (node (node (lf 81605370723245044590002182) (lf 109960491499544) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446953) (lf 900822190525055034) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832787605) (lf 720658412006014998) (lf 14832787605) (lf 14832787605)) (node (lf 1007715) (lf 7674755346455666966554) (lf 1007715) (lf 1007715))) (node (node (lf 7896026205551422750854) (lf 1053936879865249836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11585104750433446281258) (lf 981886979388424232) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 15101304989) (lf 7453205256490795139080) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 936849888703545382) (lf 3318163) (lf 3318163))) (node (node (lf 106113677910173) (lf 1035947767908483083) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026930679425286276) (lf 8412553067204515938358) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 828744804203675660) (lf 15906676933) (lf 15906676933)) (node (lf 3178801) (lf 7674755370644922777670) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (node (lf 33538124898317) (lf 1008926169741606936) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449731147) (lf 8486466154184659615816) (lf 7449731147) (lf 7449731147)) (node (lf 1080994218402152620) (lf 7453205264187376533526) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3288473609) (lf 100066028216374) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 1116998271174115392) (lf 1466419) (lf 1466419)) (node (lf 14967038151) (lf 101166881923120) (lf 14967038151) (lf 14967038151)) (node (lf 2023543) (lf 7305703374689027883040) (lf 2023543) (lf 2023543))) (node (node (lf 120407060603027) (lf 900822189115768890) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581231) (lf 1117002666804314152) (lf 1581231) (lf 1581231)) (node (lf 122610245099679) (lf 7231889363602151653384) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293453) (lf 891813892698193962) (lf 3293453) (lf 3293453))) (node (node (lf 12013838499) (lf 1117019160485757030) (lf 12013838499) (lf 12013838499)) (node (lf 127008023060679) (lf 8265105215404137693238) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504007335) (lf 882806691430170636) (lf 15504007335) (lf 15504007335)) (lf 3408193)))) (node (node (node (node (lf 155659) (lf 3457357) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 94560953106456) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399367) (lf 8412616119798322495546) (lf 14027399367) (lf 14027399367)) (node (lf 16175112393) (lf 7453178241490100633620) (lf 16175112393) (lf 16175112393))) (node (node (lf 9195012228) (lf 3187075) (lf 9195012228) (lf 9195012228)) (node (lf 1062946280693858444) (lf 126454307012648) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7584096337) (lf 9150666034429723279432) (lf 7584096337) (lf 7584096337)) (node (lf 16040943847) (lf 7453277321781414592534) (lf 16040943847) (lf 16040943847))) (node (node (lf 14161240211) (lf 131951865454704) (lf 14161240211) (lf 14161240211)) (node (lf 12349374612) (lf 1117012564825276506) (lf 12349374612) (lf 12349374612)) (node (lf 1794139) (lf 6051198663690790535176) (lf 1794139) (lf 1794139)) (node (lf 206716307161204) (lf 6494019616045590200356) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 990879889489035404) (lf 1035933476472012864) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1597507) (lf 7379535393577343860780) (lf 1597507) (lf 1597507)) (node (lf 15101206689) (lf 8781532959386884407304) (lf 15101206689) (lf 15101206689)) (node (lf 3195163) (lf 7674728336952530599984) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204363) (lf 3342687) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 1053936877918584856) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107553867) (lf 9150611983537613340730) (lf 6107553867) (lf 6107553867)) (node (lf 131407546245323) (lf 7453250299084138692628) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 774704907278172292) (lf 123154362793995) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040452263) (lf 837769596718497846) (lf 16040452263) (lf 16040452263)) (node (lf 1794259) (lf 9150666053121420951658) (lf 1794259) (lf 1794259)) (node (lf 16175194289) (lf 8781559988681230073878) (lf 16175194289) (lf 16175194289))) (node (node (lf 47830836387863) (lf 128652189450280) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282290327) (lf 1053936877918584872) (lf 12282290327) (lf 12282290327)) (node (lf 999920078253867162) (lf 7674521149379438624776) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 16577847519) (lf 7674755351953225105444) (lf 16577847519) (lf 16577847519))) (node (node (lf 14966579351) (lf 1117002667811340360) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 8265123224305089069100) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 6493920523659648335884) (lf 15772442787) (lf 15772442787)) (node (lf 3375401) (lf 1071965575314260038) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630683653) (lf 3539303) (lf 4630683653) (lf 4630683653)) (node (lf 129205167022243) (lf 1008911876090232856) (lf 129205167022243) (lf 129205167022243)) (node (lf 7315529797) (lf 8412697187890150195264) (lf 7315529797) (lf 7315529797)) (node (lf 7584194661) (lf 8781559987581718446100) (lf 7584194661) (lf 7584194661))) (node (node (lf 1302663) (lf 123154631229464) (lf 1302663) (lf 1302663)) (node (lf 91882494649641645491191824) (lf 1026922980091658298) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1613973) (lf 792721503602212896) (lf 1613973) (lf 1613973)) (node (lf 811059) (lf 6493992592248802672672) (lf 811059) (lf 811059))) (node (node (lf 18143619751945) (lf 837769595577647158) (lf 18143619751945) (lf 18143619751945)) (node (lf 11585104749883086422042) (lf 1080966172666970152) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690034767) (lf 828752500516749320) (lf 53332690034767) (lf 53332690034767)) (node (lf 3547567) (lf 7453367402570055188518) (lf 3547567) (lf 3547567))) (node (node (lf 123156108132508) (lf 1035951066443415563) (lf 123156108132508) (lf 123156108132508)) (node (lf 47834058006599) (lf 9150422830154240180278) (lf 47834058006599) (lf 47834058006599)) (node (lf 1062975421309026468) (lf 7674521151578461880332) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359031) (lf 8191291228506517274698) (lf 3359031) (lf 3359031)))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651620) (lf 1053965465221333016) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448523) (lf 8265123239698251857992) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929839) (lf 6272631657866327261206) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5436219409) (lf 109961632866376) (lf 5436219409) (lf 5436219409)) (node (lf 1499315) (lf 1026930676673052744) (lf 1499315) (lf 1499315)) (node (lf 14430036119) (lf 114361558278224) (lf 14430036119) (lf 14430036119)) (node (lf 7986798679) (lf 909828290536620064) (lf 7986798679) (lf 7986798679))) (node (node (lf 6862900449933387776138) (lf 1008908580172857402) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1532079) (lf 1117010363385823272) (lf 1532079) (lf 1532079)) (node (lf 14967038111) (lf 828759097586614280) (lf 14967038111) (lf 14967038111)) (node (lf 3260687) (lf 1071957877793341482) (lf 3260687) (lf 3260687))) (node (node (lf 15235080355) (lf 1117021359509012586) (lf 15235080355) (lf 15235080355)) (node (lf 8486466154191170060422) (lf 9150548930943806783542) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 7305793435686459179020) (lf 16577781959) (lf 16577781959)) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3342673) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 117653515862040) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512009) (lf 9150485882748046737466) (lf 13490512009) (lf 13490512009)) (node (lf 136355549855972) (lf 7305631310497920057364) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 819749700650844204) (lf 7449485359) (lf 7449485359)) (node (lf 132505178595529) (lf 9150621006130030886998) (lf 132505178595529) (lf 132505178595529)) (node (lf 8855513644349823500462) (lf 909828289865531414) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1243006692703223812) (lf 102263641554984) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1396146124410372118) (lf 1080987066341130336) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 51133398212635) (lf 7231790284410349322248) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007723) (lf 7453277329477995986980) (lf 1007723) (lf 1007723))) (node (node (lf 6375612447) (lf 1116998269764829248) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 9150422824656682041388) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 8781541966586139164680) (lf 7181475939) (lf 7181475939)) (node (lf 3211553) (lf 8781541988576371720240) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 1333091880732491784) (lf 1008906378532012056) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 129206509461699) (lf 9150639005135377612858) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411765419) (lf 891813891221798932) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 139275) (lf 10470121496) (lf 139275) (lf 139275)) (node (lf 62125695688745) (lf 981884784794615862) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134467) (lf 891787501265010696) (lf 14430134467) (lf 14430134467)) (node (lf 132507057660081) (lf 828753601236353050) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84023517438318590189256710) (lf 837764098019508268) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526455) (lf 900819985864507432) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 7453178234893030866952) (lf 1810525) (lf 1810525)) (node (lf 16510730462) (lf 7453250308979743342630) (lf 16510730462) (lf 16510730462))) (node (node (lf 53328528793625) (lf 1026938371845161046) (lf 53328528793625) (lf 53328528793625)) (node (lf 11953940559313576148996) (lf 8855464070661142249516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13134604257418382426148) (lf 7453151215494289850380) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3195179) (lf 999913478834339920) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074084997) (lf 3457387) (lf 11074084997) (lf 11074084997)) (node (lf 8633913990596238000266) (lf 1008916274136809496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12249124504285399777292) (lf 8855446067257749012544) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 7315693613) (lf 828747003898052630) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695903) (lf 128651921014808) (lf 1695903) (lf 1695903)) (node (lf 132504104607919) (lf 1116994972639232058) (lf 132504104607919) (lf 132504104607919)) (node (lf 47834326425623) (lf 792724801734443046) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023635) (lf 6494001599448057430048) (lf 2023635) (lf 2023635))) (node (node (lf 1261025489527668744) (lf 1008906381149601846) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 102816283967642) (lf 1080969471201902632) (lf 102816283967642) (lf 102816283967642)) (node (lf 12913153249393488019486) (lf 7674584199774221926408) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227913) (lf 7674737338654227218470) (lf 3227913) (lf 3227913))) (node (node (lf 1335331) (lf 1035953265466703883) (lf 1335331) (lf 1335331)) (node (lf 56630151012419) (lf 8043681236124437119030) (lf 56630151012419) (lf 56630151012419)) (node (lf 56631493189671) (lf 828752500785184780) (lf 56631493189671) (lf 56631493189671)) (lf 3359035))) (node (node (node (lf 1630343) (lf 3391859) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 1117019159478976536) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 8855419050058031251528) (lf 13893198023) (lf 13893198023)) (node (lf 13503521126143666995246) (lf 6494001593950499291158) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3422724115) (lf 119857237516378) (lf 3422724115) (lf 3422724115)) (node (lf 12282388643) (lf 1117002669220626504) (lf 12282388643) (lf 12282388643)) (node (lf 122609976533143) (lf 999906877268279364) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130791) (lf 7674728328156437577760) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618172539877081226) (lf 1035930178205564986) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864793395251757214) (lf 1035951066443415592) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1585320401457348688) (lf 7674638242969750470664) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195157) (lf 7453376411968333201450) (lf 3195157) (lf 3195157))) (node (node (lf 55528088969251) (lf 100066027552792) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535120453701) (lf 9150611981338590085174) (lf 44535120453701) (lf 44535120453701)) (node (lf 127008828350631) (lf 7674737324360576057356) (lf 127008828350631) (lf 127008828350631)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 126450682626072) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646789) (lf 8265123232001670463546) (lf 1646789) (lf 1646789)) (node (lf 136355549839560) (lf 7305649324896429572116) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 614411) (lf 3539325) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 963864888726962220) (lf 11879702699) (lf 11879702699)) (node (lf 131956429430990) (lf 9150621008329054142554) (lf 131956429430990) (lf 131956429430990)) (node (lf 1657386792662171696) (lf 7305793441184017317910) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10537312403) (lf 109960491499560) (lf 10537312403) (lf 10537312403)) (node (lf 1396180759362191382) (lf 1117018062383415396) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 104576584816600607743361050) (lf 8191020976244990836744) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007709) (lf 909828290805055524) (lf 1007709) (lf 1007709))) (node (node (lf 10805829787) (lf 981894679258415176) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 7896107278036934131756) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 8191291192222633558024) (lf 15504023779) (lf 15504023779)) (node (lf 3195173) (lf 891820490707484740) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3424613) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 963872580610506776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053955576127045770) (lf 8265042170506912530496) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1071986469458493610) (lf 7453367392674450538516) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 385035) (lf 102263641554968) (lf 385035) (lf 385035)) (node (lf 62125695672361) (lf 1053942378832674870) (lf 62125695672361) (lf 62125695672361)) (node (lf 1810643) (lf 666609718516678668) (lf 1810643) (lf 1810643)) (node (lf 958563) (lf 909828290133966874) (lf 958563) (lf 958563))) (node (node (lf 819742003734659206) (lf 1008900883591462956) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 1116992771199516712) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305051) (lf 6493974564656153624584) (lf 15101305051) (lf 15101305051)) (node (lf 3219847) (lf 8781442903887011250214) (lf 3219847) (lf 3219847))) (node (node (lf 53330676293649) (lf 1035945571368353878) (lf 53330676293649) (lf 53330676293649)) (node (lf 15369576645) (lf 9150638997438796218412) (lf 15369576645) (lf 15369576645)) (node (lf 15906676963) (lf 6051207673089068548108) (lf 15906676963) (lf 15906676963)) (node (lf 3326251) (lf 8191246189211708604484) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350187) (lf 1080973869248479256) (lf 33538393350187) (lf 33538393350187)) (node (lf 6376005711) (lf 9150639008433912496192) (lf 6376005711) (lf 6376005711)) (node (lf 15906726061) (lf 6125039690877872898070) (lf 15906726061) (lf 15906726061))) (node (node (lf 2214731789) (lf 10470088744) (lf 2214731789) (lf 2214731789)) (node (lf 131953275027628) (lf 1026926278626541632) (lf 131953275027628) (lf 131953275027628)) (node (lf 12618104422856248672278) (lf 101166479269930) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1728691) (lf 7453232291282698944544) (lf 1728691) (lf 1728691))) (node (node (lf 10404368998033136959498) (lf 1035927979182309430) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953542839) (lf 1008916274136809512) (lf 12953542839) (lf 12953542839)) (node (lf 15101321431) (lf 7453232278088559411208) (lf 15101321431) (lf 15101321431)) (node (lf 3178765) (lf 828759099868315690) (lf 3178765) (lf 3178765))) (node (node (lf 3422871587) (lf 1080989264223535204) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768226848774) (lf 8633977046484216512566) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400242012121219110) (lf 7453250294686092181516) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506491))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390243469) (lf 100066027552808) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 9150593976835685220424) (lf 16040714439) (lf 16040714439)) (node (lf 13503516619794991923246) (lf 7674593214670058078230) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5570224147) (lf 125354795655268) (lf 5570224147) (lf 5570224147)) (node (lf 12416606373) (lf 1035945572509204566) (lf 12416606373) (lf 12416606373)) (node (lf 2040023) (lf 5460866824533992112136) (lf 2040023) (lf 2040023)) (node (lf 2023639) (lf 7674755349754201849888) (lf 2023639) (lf 2023639))) (node (node (lf 88521223348365) (lf 1116994971229945914) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223011872) (lf 1117024657037197352) (lf 175926223011872) (lf 175926223011872)) (node (lf 15101321437) (lf 909828288926007304) (lf 15101321437) (lf 15101321437)) (node (lf 3211543) (lf 8781559999676346351658) (lf 3211543) (lf 3211543))) (node (node (lf 11611185315) (lf 117658213859352) (lf 11611185315) (lf 11611185315)) (node (lf 1477224663142154308) (lf 7379562422871689527354) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 9076870067985174806694) (lf 6124994653782087483412) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342663))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 128653330300952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512069) (lf 7896107285733515526202) (lf 13490512069) (lf 13490512069)) (node (lf 16175128777) (lf 7453160227091591118868) (lf 16175128777) (lf 16175128777))) (node (node (lf 79791760605864921497911300) (lf 3473785) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062946280693907620) (lf 119857237147688) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843434569) (lf 9150620998433449492552) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194343) (lf 7674611229068567592982) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 128653330538602) (lf 12013723795) (lf 12013723795)) (node (lf 12349489300) (lf 1035947771532460122) (lf 12349489300) (lf 12349489300)) (node (lf 2040009) (lf 5534689829625983565832) (lf 2040009) (lf 2040009)) (node (lf 2039929) (lf 828753601907441700) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489084564) (lf 1008911878707740736) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953460897) (lf 8855256905078282829868) (lf 12953460897) (lf 12953460897)) (node (lf 15101305041) (lf 7453367386077380771848) (lf 15101305041) (lf 15101305041)) (node (lf 3424537) (lf 999900284157935664) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 864785690750451736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399305) (lf 8486511182484352008250) (lf 14027399305) (lf 14027399305)) (node (lf 109412288176133265261609002) (lf 7305658332095684329492) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1155085) (lf 102263909990407) (lf 1155085) (lf 1155085)) (node (lf 1433771) (lf 1053936881274535980) (lf 1433771) (lf 1433771)) (node (lf 5839151171) (lf 8855491123045232099428) (lf 5839151171) (lf 5839151171)) (node (lf 132507192107217) (lf 8191246163922941165590) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237015) (lf 126452897726504) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 1117024659453182064) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 7231799291609604079624) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020074998952721350716) (lf 7674728330355460833316) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1302683) (lf 1053952273028038728) (lf 1302683) (lf 1302683)) (node (lf 14161600707) (lf 8633977040986658373676) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 6051198665889813790732) (lf 15504007363) (lf 15504007363)) (node (lf 3260711) (lf 909835988728627270) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3408231) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 1053944574500093976) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436432397) (lf 9150485886046581620800) (lf 5436432397) (lf 5436432397)) (node (lf 7315742821) (lf 8191246162823429537812) (lf 7315742821) (lf 7315742821))) (node (node (lf 1302667) (lf 117656804573208) (lf 1302667) (lf 1302667)) (node (lf 62125695639569) (lf 963872585308356666) (lf 62125695639569) (lf 62125695639569)) (node (lf 14161584277) (lf 101165137092630) (lf 14161584277) (lf 14161584277)) (node (lf 1007699) (lf 8191264180520473935898) (lf 1007699) (lf 1007699))) (node (node (lf 18143619768341) (lf 1053936880133685292) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104750433446281242) (lf 1008908577555300392) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1810589) (lf 7674566185375712411656) (lf 1810589) (lf 1810589)) (node (lf 3449251) (lf 999900283486847014) (lf 3449251) (lf 3449251))) (node (node (lf 123705863954589) (lf 1117012563415990362) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630279) (lf 8486340043499488362550) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 7231799293808627335180) (lf 15906676901) (lf 15906676901)) (node (lf 3211569) (lf 8191264204709729747014) (lf 3211569) (lf 3211569)))) (node (node (node (lf 73735) (lf 3408241) (lf 73735) (lf 73735)) (node (lf 33538393350181) (lf 1117012562409111576) (lf 33538393350181) (lf 33538393350181)) (node (lf 6375989319) (lf 8634040106774604464200) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 7674566193072293806102) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 100066028249142) (lf 5435957257) (lf 5435957257)) (node (lf 3959873587) (lf 963880281889751112) (lf 3959873587) (lf 3959873587)) (node (lf 16577716439) (lf 936845487368699952) (lf 16577716439) (lf 16577716439)) (node (lf 8121147495) (lf 7453277327278972731424) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073885339) (lf 900822189384204346) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581215) (lf 1008923970718318632) (lf 1581215) (lf 1581215)) (node (lf 14967070927) (lf 7305676339897124077576) (lf 14967070927) (lf 14967070927)) (node (lf 3162383) (lf 909828291207708714) (lf 3162383) (lf 3162383))) (node (node (lf 15235063971) (lf 1117019159478976523) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 8486466144289054965814) (lf 127008023044291) (lf 127008023044291)) (node (lf 16577847527) (lf 909828289194442764) (lf 16577847527) (lf 16577847527)) (lf 3440961)))) (node (node (node (node (lf 286731) (lf 3490125) (lf 286731) (lf 286731)) (node (lf 56628003282983) (lf 102258474024984) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912455614601) (lf 8486403096093294919738) (lf 114912455614601) (lf 114912455614601)) (node (lf 16711983305) (lf 6493974571253223391252) (lf 16711983305) (lf 16711983305))) (node (node (lf 109960357789828) (lf 3219847) (lf 109960357789828) (lf 109960357789828)) (node (lf 1433647) (lf 128653330300968) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 9150566962934502342742) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943823) (lf 8191147084731138834454) (lf 16040943823) (lf 16040943823))) (node (node (lf 7748434236364146507923) (lf 136349911933048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1026943870812586080) (lf 1499191) (lf 1499191)) (node (lf 52233044189259) (lf 6124985639985762959368) (lf 52233044189259) (lf 52233044189259)) (node (lf 25233924212) (lf 7453250307880231714852) (lf 25233924212) (lf 25233924212))) (node (node (lf 1302559) (lf 1035933474257109003) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 8043618180232095678508) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714698912) (lf 7453376393276635529224) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244315) (lf 8191237171017337569328) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 1080958476085461016) (lf 26940786647049) (lf 26940786647049)) (node (lf 7181393995) (lf 8855473085556978401338) (lf 7181393995) (lf 7181393995)) (node (lf 130307900137643) (lf 7231916391796985692180) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 85771370446980) (lf 126452897726475) (lf 85771370446980) (lf 85771370446980)) (node (lf 1958063) (lf 864791194482769974) (lf 1958063) (lf 1958063)) (node (lf 1728707) (lf 666607519493423112) (lf 1728707) (lf 1728707)) (node (lf 132507191877809) (lf 7453205266386399789082) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 47832447000599) (lf 131950455947304) (lf 47832447000599) (lf 47832447000599)) (node (lf 16577388711) (lf 1080958476085461032) (lf 16577388711) (lf 16577388711)) (node (lf 999920078253801626) (lf 8191029983444245594120) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2023663) (lf 8781559996377811468324) (lf 2023663) (lf 2023663))) (node (node (lf 1826975) (lf 981902375571374166) (lf 1826975) (lf 1826975)) (node (lf 8338874188302428700867) (lf 8855446056262632734764) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8634112179769926238370) (lf 828743704692031500) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424553) (lf 936859785516154954) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630814725) (lf 3359083) (lf 4630814725) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 1053947873035026456) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436383245) (lf 8412724209487914467392) (lf 5436383245) (lf 5436383245)) (node (lf 925805) (lf 8191291198819703324692) (lf 925805) (lf 925805))) (node (node (lf 1433735) (lf 125353386082328) (lf 1433735) (lf 1433735)) (node (lf 91882494649641645491159056) (lf 1035930179346415674) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14832672917) (lf 101165808181280) (lf 14832672917) (lf 14832672917)) (node (lf 679987) (lf 828752502127362080) (lf 679987) (lf 679987))) (node (node (lf 1261025489527685140) (lf 864791193073483830) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12550824107) (lf 900825483422728232) (lf 12550824107) (lf 12550824107)) (node (lf 53332690001951) (lf 7231862342004387381256) (lf 53332690001951) (lf 53332690001951)) (node (lf 3383707) (lf 7674728331454972461094) (lf 3383707) (lf 3383707))) (node (node (lf 1008911880453079196) (lf 1053965467167572064) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 56630151028807) (lf 7379562420672666271798) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 7453178237092054122508) (lf 1892455) (lf 1892455)) (lf 3408183))) (node (node (node (lf 1122439) (lf 3506545) (lf 1122439) (lf 1122439)) (node (lf 90673421238059478307651596) (lf 1080987063388209176) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027448519) (lf 8412697192288196706376) (lf 14027448519) (lf 14027448519)) (node (lf 62129856897103) (lf 6493992586751244533782) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1204243) (lf 109961632899144) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 1035937875927810120) (lf 1532083) (lf 1532083)) (node (lf 16577650839) (lf 114361558327376) (lf 16577650839) (lf 16577650839)) (node (lf 7986798647) (lf 936849888300892192) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043492070650799079562) (lf 1008908580441292858) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1532063) (lf 1008926169741606952) (lf 1532063) (lf 1532063)) (node (lf 8265145767599913156766) (lf 7231916385199915925512) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293455) (lf 7305793452179133595690) (lf 3293455) (lf 3293455))) (node (node (lf 12013887651) (lf 1117024658043895920) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489772093574) (lf 9150566945342316298294) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16577781927) (lf 7453367388276404027404) (lf 16577781927) (lf 16577781927)) (lf 3391811)))) (node (node (node (node (lf 548899) (lf 3359063) (lf 548899) (lf 548899)) (node (lf 88859811120682653817520134) (lf 119852807553048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399365) (lf 8265105217603160948794) (lf 14027399365) (lf 14027399365)) (node (lf 131956832239816) (lf 7453205263087864905748) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 106507) (lf 3441021) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 837764099160358956) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353743) (lf 9150666042126304673878) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 936849887629803542) (lf 1974385) (lf 1974385))) (node (node (lf 1243006692703223812) (lf 102263909990440) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1396180759362289702) (lf 1117015863360159840) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 52232909905995) (lf 7305577260705321746440) (lf 52232909905995) (lf 52232909905995)) (node (lf 1007707) (lf 7674638258362913259556) (lf 1007707) (lf 1007707))) (node (node (lf 2080595991) (lf 1116998270033264704) (lf 2080595991) (lf 2080595991)) (node (lf 5570617411) (lf 7379562415175108132908) (lf 5570617411) (lf 5570617411)) (node (lf 6778806339) (lf 7674755336560062316552) (lf 6778806339) (lf 6778806339)) (node (lf 3244321) (lf 7674755358550294872112) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1116992771199516696) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 9150666026733141884986) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207851638955) (lf 909828289731313684) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 253969) (lf 9060024344) (lf 253969) (lf 253969)) (node (lf 62126769446959) (lf 1008906382558887990) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134419) (lf 936823497136144392) (lf 14430134419) (lf 14430134419)) (node (lf 16174948529) (lf 7453232287984164061210) (lf 16174948529) (lf 16174948529))) (node (node (lf 84023517546408279848181766) (lf 864785695515344940) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16711622839) (lf 1008906378532012072) (lf 16711622839) (lf 16711622839)) (node (lf 6510321755) (lf 7674539163777948139528) (lf 6510321755) (lf 6510321755)) (node (lf 3162371) (lf 828759099599880230) (lf 3162371) (lf 3162371))) (node (node (lf 35736342700049) (lf 1026938372113596502) (lf 35736342700049) (lf 35736342700049)) (node (lf 13490495683) (lf 8855473077860397006892) (lf 13490495683) (lf 13490495683)) (node (lf 13134604253569890156580) (lf 7674512144379207122956) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244331) (lf 1071971072872398928) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3506539) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 1026930672914726936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 8855464081656258527296) (lf 1695823) (lf 1695823)) (node (lf 892973) (lf 7305604289999667413014) (lf 892973) (lf 892973))) (node (node (lf 1695919) (lf 131950455947288) (lf 1695919) (lf 1695919)) (node (lf 132504104607917) (lf 900825489059938368) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 792724802137096230) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 828753601639006240) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 1026920779927552054) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 1116998268757737512) (lf 4362575931) (lf 4362575931)) (node (lf 12913148743045081579550) (lf 828753600028393480) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260681) (lf 7674755353052736733222) (lf 3260681) (lf 3260681))) (node (node (lf 2617548835) (lf 1053967666190827620) (lf 2617548835) (lf 2617548835)) (node (lf 56630687883331) (lf 8265042165009354391606) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808136231) (lf 7453223273088327909388) (lf 61029808136231) (lf 61029808136231)) (lf 3391803))) (node (node (node (lf 1122313) (lf 3424627) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 1117021358502264856) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 9150566955237920948296) (lf 14966972619) (lf 14966972619)) (node (lf 110620845065368920025317422) (lf 828753600967917590) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570207763) (lf 119857237549146) (lf 5570207763) (lf 5570207763)) (node (lf 12282388627) (lf 981902376980660310) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 999906877670932548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 8191237162221244547104) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521223397525) (lf 1053944576715079738) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 1053965465221333032) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348640) (lf 8781442887394336833544) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227925) (lf 7674737340853250474026) (lf 3227925) (lf 3227925))) (node (node (lf 55528357437477) (lf 102265050841112) (lf 55528357437477) (lf 55528357437477)) (node (lf 40136939708425) (lf 8855473083357955145782) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941383) (lf 7674755338759085572108) (lf 135805726941383) (lf 135805726941383)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 128649974317080) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490495625) (lf 8412697184591615311930) (lf 13490495625) (lf 13490495625)) (node (lf 1925227) (lf 7453223277486374420500) (lf 1925227) (lf 1925227))) (node (node (lf 1155211) (lf 3383707) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 981879287236476972) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670280) (lf 8634103170363527299168) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312605488510795824) (lf 7453367393773962166294) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220755) (lf 117656804573224) (lf 1220755) (lf 1220755)) (node (lf 101717107957927) (lf 1053968767111741542) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825607806998102042) (lf 8781316786604770230280) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007677) (lf 936849888569327652) (lf 1007677) (lf 1007677))) (node (node (lf 10805829783) (lf 1008916276754251848) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 8043681230626878980140) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 8781587002582412951560) (lf 15772459235) (lf 15772459235)) (node (lf 3227941) (lf 909834889216999492) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3457381) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 981886979388424216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173398212746) (lf 8412616123096857378880) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1062978719843958954) (lf 7674728321559367811092) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 385031) (lf 102263909990424) (lf 385031) (lf 385031)) (node (lf 62126769446957) (lf 1080963976596946998) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728709) (lf 666609718919331852) (lf 1728709) (lf 1728709)) (node (lf 1007735) (lf 936849887898239002) (lf 1007735) (lf 1007735))) (node (node (lf 963857191810515078) (lf 1026915282369413164) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1531963) (lf 864793387331960872) (lf 1531963) (lf 1531963)) (node (lf 1810651) (lf 828750301493461000) (lf 1810651) (lf 1810651)) (node (lf 3227907) (lf 882806693175001126) (lf 3227907) (lf 3227907))) (node (node (lf 10625612834976808763408) (lf 1080981567373705302) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13490495621) (lf 9150666019036560490540) (lf 13490495621) (lf 13490495621)) (node (lf 15369789637) (lf 6124994649384040972300) (lf 15369789637) (lf 15369789637)) (node (lf 3391789) (lf 8781541999571487998020) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 1117002666804314136) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 9150666030031676768320) (lf 7449747535) (lf 7449747535)) (node (lf 16175177957) (lf 6493974572352735019030) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 10470121512) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564880044) (lf 1035933477881299008) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14967038163) (lf 909820591069544490) (lf 14967038163) (lf 14967038163)) (node (lf 135255098540210) (lf 7453250305681208459296) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 85232590957989897410068490) (lf 1053942377691824182) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581243) (lf 1026930672914726952) (lf 1581243) (lf 1581243)) (node (lf 15101321423) (lf 7674593206973476683784) (lf 15101321423) (lf 15101321423)) (node (lf 3195149) (lf 7453277332776530870314) (lf 3195149) (lf 3195149))) (node (node (lf 6644097059) (lf 1117018060974129252) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768159698950) (lf 8855337975369133785142) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400238163494748198) (lf 828759097855049740) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3522875))) (node (node (node (lf 40134926016521) (lf 3375481) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577765) (lf 102265050841128) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 8486529204579442917448) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090855) (lf 8191102048734865047574) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10134659219) (lf 125354795688036) (lf 10134659219) (lf 10134659219)) (node (lf 12416606357) (lf 1080981568782991446) (lf 12416606357) (lf 12416606357)) (node (lf 16711950551) (lf 7231754255613330292744) (lf 16711950551) (lf 16711950551)) (node (lf 2023607) (lf 8191264183819008819232) (lf 2023607) (lf 2023607))) (node (node (lf 121506840682645) (lf 1116994971498381370) (lf 121506840682645) (lf 121506840682645)) (node (lf 175926222913568) (lf 6863008545114027376684) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025212113) (lf 936849886690279432) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227927) (lf 882806693846089776) (lf 3227927) (lf 3227927))) (node (node (lf 15369281699) (lf 119857237147672) (lf 15369281699) (lf 15369281699)) (node (lf 1477220814650114056) (lf 8043645209526441345082) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175128805) (lf 6493929535256949604372) (lf 16175128805) (lf 16175128805)) (lf 3457353))))) (node (node (node (node (node (lf 548869) (lf 3375437) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 131951865233432) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 8043681238323460374586) (lf 110514274869385) (lf 110514274869385)) (node (lf 16711999689) (lf 7674521155976508391444) (lf 16711999689) (lf 16711999689))) (node (node (lf 79791760605869319544422404) (lf 3506553) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062946280693907596) (lf 123155772080168) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510223433) (lf 8855491107652069310536) (lf 6510223433) (lf 6510223433)) (node (lf 16175194319) (lf 828759098526138390) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161207443) (lf 128653330571370) (lf 14161207443) (lf 14161207443)) (node (lf 101167016476820) (lf 1053962170041974874) (lf 101167016476820) (lf 101167016476820)) (node (lf 16711950537) (lf 5682263782215928414216) (lf 16711950537) (lf 16711950537)) (node (lf 206716307161204) (lf 7305658340891777351716) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 990879889489084556) (lf 1008911878976176192) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115288670369) (lf 9150404810258172526636) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101304993) (lf 7674728314962298044424) (lf 15101304993) (lf 15101304993)) (node (lf 3490073) (lf 7305793455477668479024) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335431) (lf 3277151) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 900814488306286616) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646729) (lf 8634085135074296856634) (lf 1646729) (lf 1646729)) (node (lf 109412288176133265261412394) (lf 7453232284685629177876) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9887652990688889487364) (lf 109960223064075) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040452267) (lf 1080958479038808108) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 9150639028225121796196) (lf 5839151123) (lf 5839151123)) (node (lf 132507192107185) (lf 7674755344256643710998) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 30238247673875) (lf 126450682626059) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282388647) (lf 819749693805658152) (lf 12282388647) (lf 12282388647)) (node (lf 122610245001371) (lf 7305586267904576503816) (lf 122610245001371) (lf 122610245001371)) (node (lf 1941725) (lf 7453376408669798318116) (lf 1941725) (lf 1941725))) (node (node (lf 14966579355) (lf 1053952273296474184) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 8855337969871575646252) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 6124985642184786214924) (lf 15504007331) (lf 15504007331)) (node (lf 3309863) (lf 936857586492899398) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3424615) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 1080966172666970136) (lf 129205167038635) (lf 129205167038635)) (node (lf 5033730061) (lf 8265105220901695832128) (lf 5033730061) (lf 5033730061)) (node (lf 893035) (lf 7674755343157132083220) (lf 893035) (lf 893035))) (node (node (lf 1433739) (lf 119855827861528) (lf 1433739) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 981886983817871418) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1810629) (lf 936831194120192022) (lf 1810629) (lf 1810629)) (node (lf 1007667) (lf 8781559990880253329434) (lf 1007667) (lf 1007667))) (node (node (lf 13745439023113) (lf 1080958477629521964) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104750433446215706) (lf 1035930175722176552) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1826911) (lf 8191075019440519381000) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 1071957877524906022) (lf 3482023) (lf 3482023))) (node (node (lf 123708011454621) (lf 1026943869403299936) (lf 123708011454621) (lf 123708011454621)) (node (lf 43435608825923) (lf 8633913996089433210934) (lf 43435608825923) (lf 43435608825923)) (node (lf 15369543845) (lf 7305586270103599759372) (lf 15369543845) (lf 15369543845)) (node (lf 3244337) (lf 8191291226307494019142) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 3441009) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 1026943867054456856) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 8855401035659521736776) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929895) (lf 8191075027137100775446) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288604689) (lf 102265051504698) (lf 3288604689) (lf 3288604689)) (node (lf 3691405347) (lf 981894680399265864) (lf 3691405347) (lf 3691405347)) (node (lf 14967038103) (lf 111063023394890) (lf 14967038103) (lf 14967038103)) (node (lf 8121147479) (lf 882806692772347936) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073901723) (lf 963872583899070522) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550856863) (lf 1026938369496236072) (lf 12550856863) (lf 12550856863)) (node (lf 14967070879) (lf 7453250292487068925960) (lf 14967070879) (lf 14967070879)) (node (lf 3211535) (lf 936849888971980842) (lf 3211535) (lf 3211535))) (node (node (lf 11476983971) (lf 1080992562489983082) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 8634040096878999814198) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911047) (lf 936849886958714892) (lf 16040911047) (lf 16040911047)) (lf 3473729)))) (node (node (node (node (lf 548875) (lf 3539277) (lf 548875) (lf 548875)) (node (lf 56628540153895) (lf 105557411561496) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646791) (lf 8633977048683239768122) (lf 1646791) (lf 1646791)) (node (lf 16712081609) (lf 828750302298767380) (lf 16712081609) (lf 16712081609))) (node (node (lf 109960357789828) (lf 3375485) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288719403) (lf 131951865233448) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298454544) (lf 8855446079352376918102) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040943791) (lf 882806692101259286) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 136349911965816) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 1035951070067343456) (lf 30239992635415) (lf 30239992635415)) (node (lf 52233044189211) (lf 6493920521460625080328) (lf 52233044189211) (lf 52233044189211)) (node (lf 2040055) (lf 8781415881189735350308) (lf 2040055) (lf 2040055))) (node (node (lf 2214846491) (lf 1053947874981527616) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 8633913990591875072044) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 7674737322161552801800) (lf 1859683) (lf 1859683)) (node (lf 3277083) (lf 7453376415266868084784) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 1333091880732508196) (lf 1116987273641295896) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 99740291233317385788735498) (lf 9150620990736868098106) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 7305703368091958116372) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 94567463469188) (lf 10470088728) (lf 94567463469188) (lf 94567463469188)) (node (lf 1450033) (lf 900819991501799478) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 666607519896076296) (lf 1728659) (lf 1728659)) (node (lf 16175177937) (lf 828752501724708890) (lf 16175177937) (lf 16175177937))) (node (node (lf 47832447049751) (lf 131950724382760) (lf 47832447049751) (lf 47832447049751)) (node (lf 16577388695) (lf 837769590141796392) (lf 16577388695) (lf 16577388695)) (node (lf 990912328639266970) (lf 7231817306008113594376) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2023647) (lf 6494019617145101828134) (lf 2023647) (lf 2023647))) (node (node (lf 1318945) (lf 981902375839809622) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 9150593961442522431532) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069)) (node (lf 3457321) (lf 999910180299456586) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9463472261) (lf 3391851) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 1080969471201902616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124504285802479684) (lf 8486511185782886891584) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7584194605) (lf 8781587009179482718228) (lf 7584194605) (lf 7584194605))) (node (node (lf 1695879) (lf 126452897726488) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 1053944577855930426) (lf 106114751783085) (lf 106114751783085)) (node (lf 120960373522580) (lf 936836691275677728) (lf 120960373522580) (lf 120960373522580)) (node (lf 111830139851395718072385586) (lf 7305649331493499338784) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1261021641035644936) (lf 900819990092513334) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12550824091) (lf 963875879145439272) (lf 12550824091) (lf 12550824091)) (node (lf 52232909938767) (lf 7305649318299359805448) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178761) (lf 8191237165519779430438) (lf 3178761) (lf 3178761))) (node (node (lf 123158188531870) (lf 1080987064931844192) (lf 123158188531870) (lf 123158188531870)) (node (lf 56630687899719) (lf 8265006136212335362102) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808365639) (lf 7305631306099873546252) (lf 61029808365639) (lf 61029808365639)) (lf 3424567))) (node (node (node (lf 1237127) (lf 3539313) (lf 1237127) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 1117015860944044056) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966989007) (lf 8486484168583169130568) (lf 14966989007) (lf 14966989007)) (node (lf 62129856897071) (lf 828752501456273430) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1543675923) (lf 117658214260822) (lf 1543675923) (lf 1543675923)) (node (lf 1466531) (lf 1053952274437324872) (lf 1466531) (lf 1466531)) (node (lf 122609976631495) (lf 936856482484977732) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986667575) (lf 1071957877122252832) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618172539944263818) (lf 1026922978950807610) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1499311) (lf 1053962166686400552) (lf 1499311) (lf 1499311)) (node (lf 1843297) (lf 7305703361494888349704) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 7453367404769078444074) (lf 3326223) (lf 3326223))) (node (node (lf 15235113123) (lf 10469310488) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489704943750) (lf 8855446061760190873654) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 7674728317161321299980) (lf 15503777959) (lf 15503777959)) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 123151745089560) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399365) (lf 8634040099078023069754) (lf 14027399365) (lf 14027399365)) (node (lf 136354878750920) (lf 7674566191972782178324) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 221195) (lf 3473789) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 864785696924631084) (lf 7449468971) (lf 7449468971)) (node (lf 123159329751240) (lf 8486511200076538052698) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129856716849) (lf 999900282413105174) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 151734014066692) (lf 105562176487464) (lf 151734014066692) (lf 151734014066692)) (node (lf 1396180759362289686) (lf 1035953269090599012) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 52232909840411) (lf 7453151213295266594824) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007675) (lf 882806693040783396) (lf 1007675) (lf 1007675))) (node (node (lf 6375596059) (lf 963880280480464968) (lf 6375596059) (lf 6375596059)) (node (lf 6644359235) (lf 8265006130714777223212) (lf 6644359235) (lf 6644359235)) (node (lf 7181492323) (lf 8191264170624869285896) (lf 7181492323) (lf 7181492323)) (node (lf 3277089) (lf 8191264192615101841456) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 864793387331960856) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314768067) (lf 7896107289032050409536) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071986469458690250) (lf 936849887495585812) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 385041) (lf 94567060045848) (lf 385041) (lf 385041)) (node (lf 35737416605737) (lf 1026920781068402742) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569923) (lf 936823497538797576) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919390896) (lf 7453250302382673575962) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 84023517546408279781031942) (lf 900814492534374444) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136902151184567) (lf 1026920777309929512) (lf 136902151184567) (lf 136902151184567)) (node (lf 761947) (lf 6051252706886319079432) (lf 761947) (lf 761947)) (node (lf 3187075) (lf 7305703377987562766374) (lf 3187075) (lf 3187075))) (node (node (lf 53328528744465) (lf 1035945571099918422) (lf 53328528744465) (lf 53328528744465)) (node (lf 125907571876035) (lf 9150620983040286703660) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076771388835266596) (lf 8191020978444014092300) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260715) (lf 7453376426261984362564) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 3539307) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 1035937872303685656) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 9150611986836148224064) (lf 5436465227) (lf 5436465227)) (node (lf 16175177963) (lf 7453178242589612261398) (lf 16175177963) (lf 16175177963))) (node (node (lf 927837191354269830) (lf 136348502523928) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 105564995961004) (lf 963875883843240000) (lf 105564995961004) (lf 105564995961004)) (node (lf 65426780905495) (lf 101166210785318) (lf 65426780905495) (lf 65426780905495)) (node (lf 1859795) (lf 7231871362397781671968) (lf 1859795) (lf 1859795))) (node (node (lf 32437673615379) (lf 1035927978913873974) (lf 32437673615379) (lf 32437673615379)) (node (lf 4094124077) (lf 963880277192015912) (lf 4094124077) (lf 4094124077)) (node (lf 15101321435) (lf 7231871349203642138632) (lf 15101321435) (lf 15101321435)) (node (lf 3293449) (lf 8191264187117543702566) (lf 3293449) (lf 3293449))) (node (node (lf 2885984291) (lf 1053967666459263076) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 8412616117599299239990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 65427854647335) (lf 828753600296828940) (lf 65427854647335) (lf 65427854647335)) (lf 3440955))) (node (node (node (lf 22541666164741) (lf 3506547) (lf 22541666164741) (lf 22541666164741)) (node (lf 130303739125925) (lf 1117024657037197336) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714443) (lf 8412724213885960978504) (lf 16040714443) (lf 16040714443)) (node (lf 13503521126143666798638) (lf 7305658333195195957270) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1812127763) (lf 123155772399712) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 1008923974744932438) (lf 12550824099) (lf 12550824099)) (node (lf 1843415) (lf 936857582399258694) (lf 1843415) (lf 1843415)) (node (lf 16712130743) (lf 7453376406470775062560) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223397517) (lf 1080966174210916410) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738221944865) (lf 1080987063388209192) (lf 35738221944865) (lf 35738221944865)) (node (lf 1585320401457250336) (lf 882806691161735176) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277077) (lf 7674755355251759988778) (lf 3277077) (lf 3277077))) (node (node (lf 55528088969221) (lf 105563585773592) (lf 55528088969221) (lf 55528088969221)) (node (lf 44535120453641) (lf 9150620988537844842550) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143297191) (lf 8191264172823892541452) (lf 131407143297191) (lf 131407143297191)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 131948911853592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490495625) (lf 8634058113476532584506) (lf 13490495625) (lf 13490495625)) (node (lf 61030076801099) (lf 7674584206371291693076) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1269899) (lf 9059893259) (lf 1269899) (lf 1269899)) (node (lf 1450159) (lf 1008900885000749100) (lf 1450159) (lf 1450159)) (node (lf 131956429430984) (lf 9150612004428334268512) (lf 131956429430984) (lf 131956429430984)) (node (lf 1657386792661942320) (lf 7674728322658879438870) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10537312389) (lf 119855827861544) (lf 10537312389) (lf 10537312389)) (node (lf 12416639143) (lf 1117019161895043174) (lf 12416639143) (lf 12416639143)) (node (lf 122610379350227) (lf 6124994647185017716744) (lf 122610379350227) (lf 122610379350227)) (node (lf 893021) (lf 999900283352629284) (lf 893021) (lf 893021))) (node (node (lf 1319071) (lf 1026930675263766600) (lf 1319071) (lf 1319071)) (node (lf 14161584323) (lf 8265042159511796252716) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 5534689831825006821388) (lf 15369789635) (lf 15369789635)) (node (lf 3162407) (lf 936856486981271620) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3506533) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267570048622602) (lf 1008908577555300376) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1053962173196812426) (lf 8486403099391829803072) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1071985919098699946) (lf 8191237155624174780436) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385055) (lf 105562176487448) (lf 385055) (lf 385055)) (node (lf 62125695672337) (lf 1116992773615976502) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728661) (lf 936830094205911060) (lf 1728661) (lf 1728661)) (node (lf 974947) (lf 7453367395972985421850) (lf 974947) (lf 974947))) (node (node (lf 963870385950048390) (lf 1035922481355735084) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064422427) (lf 900822184887795752) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832853149) (lf 7231844327605877866504) (lf 14832853149) (lf 14832853149)) (node (lf 3252619) (lf 891813892429758502) (lf 3252619) (lf 3252619))) (node (node (lf 10625756950164884619280) (lf 1117010364392734806) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907571875973) (lf 7379535399074901999670) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789605) (lf 6272568601973985820684) (lf 15369789605) (lf 15369789605)) (node (lf 3457325) (lf 8191291225207982391364) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3309935) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898341) (lf 1008923970718318616) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302214727) (lf 8265105225299742343240) (lf 5302214727) (lf 5302214727)) (node (lf 16175177901) (lf 828750302432985110) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957261) (lf 94568470077484) (lf 5435957261) (lf 5435957261)) (node (lf 131954281685166) (lf 1053947876390813760) (lf 131954281685166) (lf 131954281685166)) (node (lf 14430134471) (lf 909820591472197674) (lf 14430134471) (lf 14430134471)) (node (lf 991349) (lf 828759099197227040) (lf 991349) (lf 991349))) (node (node (lf 120407194837147) (lf 1080963975187660854) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953510063) (lf 1053952271081603112) (lf 12953510063) (lf 12953510063)) (node (lf 15101321375) (lf 8191102041038283653128) (lf 15101321375) (lf 15101321375)) (node (lf 3244301) (lf 8781442906086034505770) (lf 3244301) (lf 3244301))) (node (node (lf 11208532131) (lf 1053968763756265483) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 9150485880549023481910) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040911075) (lf 7453277316283856453644) (lf 16040911075) (lf 16040911075)) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304007577741) (lf 105563585773608) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 8634103157169387765832) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 6494019608349008805910) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403094675) (lf 126454307283046) (lf 10403094675) (lf 10403094675)) (node (lf 12013838485) (lf 1117010365802020950) (lf 12013838485) (lf 12013838485)) (node (lf 16711868617) (lf 7305541231908302716936) (lf 16711868617) (lf 16711868617)) (node (lf 16577781975) (lf 8781559994178788212768) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506840682637) (lf 900825487650652224) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441187618913386528) (lf 7379517379178834346028) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101321425) (lf 999900281473581064) (lf 15101321425) (lf 15101321425)) (node (lf 3277079) (lf 891813893100847152) (lf 3277079) (lf 3277079))) (node (node (lf 11611185285) (lf 123155772080152) (lf 11611185285) (lf 11611185285)) (node (lf 1477224663142154248) (lf 8265006138411358617658) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16711999717) (lf 828744804740546580) (lf 16711999717) (lf 16711999717)) (lf 3490121))))))
set_option maxRecDepth 524288 in
private def p35592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e041158d7a900b1f7c402478991161e22897c09501ba099c02280a6a25b03bc0a28130a257027c0d3911ca253077c102408f80da014c047512788f217ea892c605011d448e02790068ed71dac06151218826023a88fc46d01ad447623780d68eef21743bb511b8fe21d3a88cc78b0fe5443e032910ea12b4254061505d852a4172401c7f3111a200a88bc0a10536035a21ec0a30879445603280c30eca222c3a78085000a440a84bc0c3212e04ca220c0a30881444e038829d01ad44463a987b4a21f08ac166902b20b9442e22b80650726442a886c06522170fdc1ec476981861da43a980848edf1dbc061510980ca052409951078c4210ba39fc0650e7d44163b280c2a207418410951018242133a439c89310e61b3a87fc6b505bd428e0328229007e0202837c7530f8d1e060a480e104560a443c047a78ae2123a3c0c0650f0220a43d3821100220014837478180ca1d5c3c090a2a12b425410b50fd8d6a0b6a87dc25705ad43e61c6845920f3005c06190790e7143de07e83048f7320a43dc50f580de06ac273813ca1e703f486547fb8fbe1fea878c38121df1aac16f508fa11e030a876c767018543ae01e806501c2020c874c7730221439e85f81bca10f077c84350e580ca0364053808321c71d4c3af505180e2414211dc099047541161ac82b706fd1eb682287ac8fab224c3ea50e190ba1eda86fc23d014e43763dc88290ec5436e13d82d6a16b027413d90b4a1b31f4c3f250d783e20c2286ac29d04391c2638490d38e4a21fc44988908f5f21ac3d750578186415c0415051853a4142868d0370ae9207e449881ea053102c24c488185860de23e9c88311011db63b680c28f631ec481482c68e9b0de43a687d2a19f41541c447738ee622343a850cd88e2035a865c06f03520c8409d50c987060722863c23d018641e43d950c591161ec2861c053200d43060ec85d504311e8e43d87a2a17f1e543a9c87b0ea542de034822b216d42f603380c3212e04da85dc89d0fa542e62c581ce8f8b1ecc3e282c8a16f00f4040475d911a1d7282cd05905913fb636787251fda21c285ac0590155429e04c806903b2429c11e87a1216722343d95095a12a1e8a858c1c7071142be03490a6a11f1d94445875a8f3f037413382c88e87013c02881888e6f1e7c3d387370e861d3c3fc908e8feb1da4061473f81861d943b487370e7e1d3c3fa908fa11e0212856c0c307b21da4855c87b0fe942a63d388290ff1429e0ec8212985b08e461650a5872613541ee50a38102000c09850a180a64012848d0910185427e05382c70eba1f1644687c4a13b0144045509b814611ac06b5093a126030a84cc87b0ef9425e3be909590f61da2849c76b204204c2848c76d05961f263a187c8a11f001c1ec5055813a05ec82a477991161de239dc0670e754236033803f01c20524845c0812113030c82bd0570e9d421e1548071063e0872842c85d0f1d420e18f8302a10310041e1507f86ea06f2835d06b0f3d41f60ca8130a0f7222c3cf478b911a1e2a3f8c88b0fe141e64468766a0ef1e440df507381ce41ca83ac37508aa41ce0de80c320ae1e420b7c09f02dd1cee07b80c30eca1d9c3b487370e761cfc3c8878b0efa06fc0ad8549026541c607e813a8eff1dfc42e87a4a0df04c4040906d8ef241ae445874ea0d306f4088879320cf22343b9505f8142417a832c7430f4d418e027808a909f224c42750618f4e030c3a1876ca0bf0a941284173813e05ca82ec1d9042105ce0818172a0b70b1c82cc0c30f86415e4458764a0ab015c055505380e20aa4828c1df043921a603882a903be087a3a3c74710d1023602a808c8fa3027c0b9474b8e961f42827c1e903d61b72826c6e50e0d410e82187d28e8b22043a287e506f1412e17583048fc3404c01b474d8e9a1f82824c37b062e411e3f087cb913a1f2a366c6cd062d41163a287e490eb04b418b482590ea1b3a3c3c1090db91d263a487868fb7209441a87da903b227440e5043913a21f240ac89d10290b4e16980d6a08300c401985aca07f1bbc09684daa07b0a94126503b8e0e40e62b990379102220c418503583c607841a9503386a640c605081e1054a093a817c541205b067c0e54ff987463fe2815c79f2053222c3e1502788f206ac279856ca04b034c0e550238fee408642e877ea03f0fa480ec5e10bd61b7280dc2ed0605406606480cf006d405e37085b9202b1c9441d88831129404e0f181e50db94046039847307cd403e0ce81c8a01b11f406b500b88de40260d0856ca00f01b4045500580da109404750038b0611bc24e500180da023a7ffc06d083e023a7fec38705bd3fee37886f90c213fe6051847308713fde2c487288afb15f43944ff581460e747fa441988da01cc200839b07d10236036841901193fd623584389fe712cc25a86db1fde0c0a7f8c72506f2224444987e29fdf080c0fe80369fdb22744474feb83ce09327f4c6df0e1216cc7f3c87f1073224c41c4fe58e2a14dc216851a8e171b7c373870a9fc7042c0b6470d8dbe1c327f0c6df1fbf1ba43854fdd95c20d545684fdb95c20d645534fd9895a12bc01b4b798c922de27ebc64f057a1a827eac71705ca0d541a14fd38a6a1c542a484a30a313f362438fcc889f193429c844e9fa30af4327826a9f9f083c11747078dbe1c1a7e6c3cf07f5) (ReplayFast.packedGroup 6 0x3c247a591408fdb206c3f64f4b807a03c47a08065031e02647a58e79064206a40a084e709d63d5c8c9917d1ea13d2e01e80f100ca063c04c889707e246547aa83f907ee464c7a58f510ef220d41cd887b08aa13441f35195807a03c47a08065031e02641f8871123261de43c4883510f6056c268854f0a1215fc7ab51938ee2044a8bcc0e7051e448c8bc519181ee063c3af875b0ec242643c48797026205640de830d067a0dd41b951858eea04423d9c0091db646143d98d5aa31f389c0a4918da1e639e23d9c7b31e8146260c7803d21cd1ece8c48e2721e639e48c682590f65463614780e702921ecc8c5c1d7007e08f48888080a313039c0a5918781e200f489251858012448c1478edb01ce45e66ec825d22f1438650e90e1141545a602281d721bb029c86e823c80130a3c8b48dd904ba037400491791ab608b47848f410602460e1c1819f039246060e78543031145fe18683211cf2051c83e5179a21a389c02180a70eb6431411e81d72243430c78440099bb2037412e819f051e02648908f0922f2389c02180a70ebe1d6c3a990c5047a00248618d5b0102051c7a08e790642050427384eb1eae3d440cb917d88ca20d28bcd1791e8145ee3268feca2f337643d9912184ba0a3c0229120a2ef1c943f4837aa2d345a48528e271e8203c41868321224639e46ad8147007a41f48bac77b20ce04421cfc3a1073e1b728b9c197106945c602c916f850202ba8b6c08120da41f28b4cf41070645a28b5c2fb06a545a67a091678e220cea8b2d0cb028204141a98373055a44b637d855b0e6544968748080a243075c11e911f8f6a443e3ce81f8a21b01448035109912220cc2b951078522089c84ec0dd008a099c84e510586023b42844d0892299440e1808e2aa1d7095c05750e58b9a1a54860c7110c31429e2c0858b1ef2116c7bb50a580ae05ec056509f80b202ba3bec1990ef91cee0cb873a8f630a3c3d8509d812a427a84ac069220542360349094a03f01cc80f502f8522443a39bc06b0e6d3f460c8908c8f4f116c3d3489d8136441a44dc06b2181226623090a4912f03c48754895812a4392449c545205d223e0c8912c911b01b4892488b80e64482441c073223d21ee0c891088f0306443c0486b88b24432430c295214d0216032808481030194040408780ca021a041c0650105022603280888c4f1c4c31346298e2618a2312c7130c49188e38986228a3b1c5428e45198e2a14622dac6e10b6916de37085b682b3025c0ac421180d2084211ec0990479056e04b815a82bb025c0ae43d980d60f62053c095014d0f5e03583d687bb01ac1ee43db80d60f6a10ac069042908660348218842701a4109421780d2085a09bc067026d04ce0338132826b019c09a413180ce04c2227c48b089d090604c8240885f026c21743438e2e0d0a28dc7150a350d2e38b834a86931c5c1a443478e2e0d1a1a2c717068908fe04c823e90bf0d647e845b98dc216e22d8c6e10b6116ce37085b290bb01bc84e482591062092423c883108d206644188188f9f220c3e7478591061e1241dc88310752166449888e8733224c1cc4809912620223dec8930f791cf643d873c8f3b21ec3ce477590f61dd241ac88b22091cd644587349003222c42c47eb911620023f4c7eb0fd11f763f587dc8f831fac3e04833906a20ca40dc8351035203641a880c8fff20d43ff485390d6214a424c86b1091202e435880a8ffb21ac3fe483d90d620f23a0c89d0e81213644e884c9087227442147df8fbe2182415c7df1055204e3ef8812905320a442f482790ba209a3cbc85d0f2d1ce644687388fdf22343f7479b911a1e6a392c89b0e49224644c8724911f22443924879911e1c9243bc8970e4921c644a87248d9f21e436747ed90ee1b3a3a0c8710d9d0e663f68398802f1d0400b473d8e7a005a39cc739002d1cd639a8016a1cf038403290e6a0bb01a482e507d81ee019c83e515b831e456a86ac07121a9458e0cf90c8a07b028481e4439814610e2057c09d015d0876038821c8877028c21d443f814610fa112c071044908860388220843f01c410f422380e2088a12ac0a104a90936050824c849f02841274251814209427f5c0a11fd5094e050825287d301cc1f4413b80de04ea0a0c06f0281050e0378142812301b404840ab813a02aa058c09d016104fe037813e827b01bc09e4fe3813e3f8a0b6c09f02d905ae04f816a82e3027c0b843eb80e60faa1f6c07307d90f9e03983e6a0230e8c808516180aa3ffa866c2ad21991ec63d8823ca16f039c078814b007a42da8afc26106023c4a873d0e701011d9e1808dd48ecb038c01e80f1216d030e23280c322061d943b3888b111a1d3c39c80850792005a8aec19d20e301bc838515b812e03c40ac51598b5200da8abc3011e19455601e915381c642de87490b68f7f21ac3df515186023ac28a7c0570159453607190b6815b0274056514b80de067409d5149830627ba8a3c25d04b23752045c04f00de022a8a2d0c31e19450e80380531d61402e2c1900aa26b171c1e15133812e44ca3d9c3011e111df63da87b310f622343be8767226a04ca8a0c3011c4d44fe2c5849ca27b0c04718513b83a244e62c3872887a70e2c1e984d10b9a115489bcf8f07df01cc1f751358a9e030a899c15d0f1e0902870c65b050d1e3e870878ea263)) (q (ReplayFast.packedGroup 6 0x38128e4c18f01ce076403491c921e6473c0a48ea723a2474e1808e70a3a30a3c04c8259007e08f43e287b521661d4c87684850109473e0ec8069060246ec0c780e71e5643ac1478099047a1f143da90b30ea643b42428088a393063c0738069051e026404e91c9029605247238e0500de0c840d48141231e134427588350ede39043a787fb07ee4736042800707ad47260c780e703b20a3c04c809d116a47248e5d0eb0479472603487b521661d4c876914d231d471e12b90c68187470c89180c31a663ab40cf8383039e42947059165007a395c0a380ef22a547160279004a387002475a51bf88b646fc0d68f96a383135409b51bf88aa117406b82ad1f3146b641a90769b33116c6cc81ad1ef1366622a845d01ae0ab47bd479d801244c43ce91ad01ce063c0ec8069051e02648df91c11b2a43cc69480f7236e11540ec8069051e026412c8861047a1f142e687b50cda36643988d9708ca363420c84091b0a0fa4026838b0e79470604e81d900d20a3c04c91bd237f1db43dc823d04b246da8dec45508b6116422e8d971b1a36640d68073103546b602b90068a97063c3da87b721664264842879721da056c0df84550a16152c2b78d97035a1cc42b68d9909a2119c0998d8d09e634a28c7c4551c8e116c22e8e491c9606b440d479d83b20a3c3ce91ad231d46d68d88372a35b0274073818f03b201a414780990f6a42cc3dc87a321da084418691231a2e0514694806f0352050427391ad1b2e11a46cc519f89ce05023cec1d9051e1e748c7c23d04b2095c891909f1aa11e76073818f00d20a3c04c87b7216642143cb90ed2246345c07881bf02b61e742a58d511b2e45c4398863b143944c600480c3231e08ac11381d9233e44346a883012261467e14791bd047a1ee43b1919f01d603748da8d01214237528cfd19f200e430c01c80a71ba946f612e9147218634028dacd9521863caa8c7c22b231e08ac113819f236a0e0c89181c91aa205fc3d951b5a24644c288fc17b03911ec60cf837307330bb41a940c380120764147911f01c6030c3d883991ba1437e22d845d21be37da8cac0e304ba00ec0535183810200ec6f2517d83b241ec8629179842209048b7c30d220b0cf41b947b18186447c00487b101c6076414787a1220a37940cf81d900d202641c190f3039e37242b781950b1616046fa8df708b61db43b59065104e08440968552a20b07643d091bb1baa0c046f250df8e6237e2793c4f307dd1ec600481d9223e1e8406191831bc91e86071828f0733026412e803b21bd030e1cc80c31dd51d96285815a8a9f41948bc40c387320264147800903b2447c0718765018638548798e63032a153c06981ad1dfa015c07180af03b201a4147809904ae08f43e290b30d2a43b4232845b1dee40a477d454fa1e6398c07b819501c601a414780990f620c3482e87a10f4a41943c590210eda04dc22a84d102b6142c2a78efd0e6215b477f857f08ba3bea3d8d0f31cc6027407187b104b244123d8c0f7032a0764034828f0132218411e87b10f8a1edc8598375210a43b40ac917d067a03341b940c380d203c401e81471cc63bac19081a9028213ac2738ef71dfa065c06147658732447c3b28eeb237644123c7c1590f1e09023b2c399223e00243b28e149c3b00f487446cd9df6117422d8eff0e623bf21ccd11f01c600240ec8099033e46d41cc91951c6a051c749819f237e0ca41824399833e0e0c0e781c90a861ecc1cc4599a2de1ca21ccc19f070607240bd81cf03b20a3c1cc874f20f64314108823d04820c3412c833d1c3a0dcc0a382ad1ce205042c084ed0e650e660cf8383039205ec0e7858b01c646f4078803d028e02148e083f907320fdc12c8e711e4e0c84275814087330764034828f0132218411e87c50f6a1e8c39e82110b320f2437686970bb2211442583990e961b328e0c79d1e5546f607181d91c3a391c12c803f10c21f1404285cd0d2e0fc41fc83f71c9638ec720847b07360fa28dad1b5237946fe8a0813aa37b42943b28e34a377038c1478259231546d60cf8383039e07242a1817b0f6645ae8b582590eca38728b5c0e303b20a3c8c5823d1c3a1ed43a9914ca23f00248b591b501d603746808df5011a37b40ec828f2186451c6ea823d009a447a8dac1d9051e46d4680825d047a1ee43b1919f22d246e66bd91b7860235428dac1d9051e430c8a3823d0f721d8c803803900a2029c6d9879d1ba945ae8c7916b01d6448c6ca8d7b033e0e0c85c51b386e61bec8d8c2ad0e6545ae0049123214a345c3ce8d5100b243ac8b551af8ade073a8d6c2ad01ae115423e876d032e365a8b2c32122c945ae02c819f03b20a3c04c823d0f621f143da83750f46073c108830d1af645ac6ca916f1fed45ae34b8d99055a45ac1b951ab86ea073a8d4c38d07b1469e33b8d98a34b0cf406a8372a3471bec39951a1835241c28cbcdd1232e38528cfcd01232e345a8cec7e90e49466e0cf9180a333067c0e451978086029a8cad05502f6095c3d883750391463e8918d428f8b0a3c3e2823ca2fb115433680d7055a3bfa3cec1d9051e09643ce823c8f6745c4394479d83b21ed43ce87b2a2f311943b65141820a0c127a5d05d0efe41f240dc2ad01ad1ece02481f88013002476d87b322f2356c7a0881b0296463a40dd1791ab608b4073828f1e82) (ReplayFast.packedGroup 6 0x99c8ab441f883e375401c8ded200e429a6f8d0f31b6537b66ea80e7052205146f68d011a2e09748b491b69bdb00e48034dd583b2063c04b80e7052201a47cc8d011baa372419081a92196050400e80ed09ce13ac6fb8df108ca1fd439e838d1bd9375614881d91f3205148868db2883f07640c7809701ce0a440348f6f044e107c01c8dd5214e3ffc12e8043008e08f43db90b30f2e43b40df8483211243cc74e808d1d4d42268028e469fff00e46e490f31ffd3756034829103b2089c20f8003031e025c07390891baa097411e87b50f6e42cc84c90850f2e43b4099815b037e1df425185370a32120c416c81d105a15ca6ead0c31ba93ffe6d9804b1bdb3ffc6f6441f831e025c0738f991a02375402990a11bea43e46e490cb200203b420f50f9a14237d4029818f012e03dc800841f883e104c6f690f91be1429e6808d29008643cc68b508981ee025c0738d0104ba152c11e4f6f9ede0c04141914714153e6607383d49edf06bc8a443d584ba43721e9c0090522030c1e98eb71b9a076412e80dd07aa1e8469943d5a18645a475843d380120a4403480c32262376c76e80dd07060f4c6b3822b07aa1d94741832122cd1d961c1819f012e06540a38e2b2172376c01d8f77211220d43a7808507f2132c7b743d587a6359c01d822b01ba0a44040875120ce0f54741832121e6452c71580ed02210f5601d80810e9e0e0c0cf809700d2065441a90a7039d0f4e06e90c31e1a07541338227008a029c887875e80133ad40048f328187027489180c31e723ae47ae8d7100d2076414a809707aa3b940c780e10f3a1d947ca83d304523c4c89b91511d1601bc0d490f31c6203c48c988350e6a11541c580d7055a3e6423484671f2e3e3c20584f307cd454607b879d01c2063c04b842122a2020c3a78779106a1cd40998455071613441e883e71f1d454604b818f01ee1e742108f1301c20c0471891930ef220d439a8133071613447a583c71f1d3d2e23683e687a71e74070818f012e3d2c040875120ce0f4c74590f31c623e26078811287a7025c07b83d29e970a540ec8069007201047c480af04ae08f443087b5216617343a990ed083202241e68f8e87a70a540ec806901021d3c3bc907b106a1cd409983d3215d1e760a581491c6243cc745476581c2063c04e879d1d1606a48798e310eca08a47898f4b112d1d9601e818f012e46241ba87648f3b025c14a81d900d203dc3ce82291e263d2c8729137807a44f2875c40507cd4396041874f0ef220d439a813308aa116422e838b09a23e3c7cc85e707dd3d2e1f883f907ee3e247c785c70e22185c2f085eb097a0bec36e479d81ee025c3ce803f007a44f4789479d852a076403480810e9e1de483d88350e6a04cc857845508b20e2c26890ea87ab3ae404b8f5d052a07640cf83831c9642947458e31032a03dc0a3803d0f3a0f541148f1300b202b40bf878f1ee60cf4210900b2006035423684711f2e0dcc7c78f9909aa0c342ea81330efe08621eac097032a1e7407b8383033e0a540ec80691e960c3487280870e9e1de483d917d0e6a04cc85780d5071613441ea90eb8b9a44da872c383033e0fc40e4817f0f1e4694805cf7309313f4623684969ee71abc394479d8706067c14a8069013a3e54072876504523c4c3ce80830e9e20d48df845900e63e3a3cecf9507e20fe41fb8f891f1e45c42e387110c2e186c2f386b68ecb039414a806901021d3c8be8835019a46fa061d12301863ccc75b8d670522025c11580e30eca38ac8798e83032a03dc8528edd22ae052403481d5214600fc7e8874f0ea21ce422a877920f60e2c099821309a20f542e683ef1ee51d9675b80f1007a1d9476e814b22a51d963ce8f771d6e03c40718097052201a404e819f1c963a0c0ca8147229a1d3c3bc8789106a04cc26890e51ef611a47bc87652015439622a82ad01ae01cc3988f7308ca3de23cec0e31d6e025c14880690f3a3b740c7814b229a1d3c41a908988ba116c7bd87311ef11e760718eb7012e0a44034809d0f3a392c7418195028e4222725c3831c93067c6ccd165039d1e766cc845900e63dca061d123238601a40ec80c3044e08ac6a88d3322620c043ce4e4185021ca20c0c18101591e760738d33031e354402c828f0132345c3ce81451a520c840d490cb028200c4083810509ce13b427586dd1b2e36342df8465238e08123cec28f1a66345c07880e71aa2016404c854b2395030e8e19123018645448e480c301ce470c3ce8e4121e639240a484210e22392c0ec886123b21f12725c25923a5392602b818f21d6039c0ec8069051e026411e87c50f6a42cc34a875321da022422a83f1093139060c780e703b20a3c04c809d21ca052c0a48e0500de0c840d4814109ce13ac7248e4108ca42542ea90cd1c954396073916b00b243ac0ec88610f8a108487251d98b9a1a5430c51d780ae02aa8eac7df0ced474601a83c2a39b20d43b7874f0ff647328e4d1c303b201a41478099224602748e48227045635446998d9500b244c40c780eb237a1db43dc91caa39f404c10251c9a386448c06191c922a334cc8e78e0b21e6395c0a491bb22a1473e0ec828f029600f48a6874f0ea241ec8629067042242bc11e82410dda096c17283450fae04443e780ef062d472606191c30f3a472400e805700b2432c8b5814b0292))) (q (q (ReplayFast.packedGroup 6 0x438416b82df04ae197c11e87b521664264876845520fe448476281ad221a3ab4705910f061a223a890c46908b63b1c3568ec2a21f035c1b9809d06a6060c36c863d120d41fe036829f033e41fa054c1911d5a0e1475d9163200e3ae405482d6a0ff41fc06b50e187023aea2a5cd291af643cc87c8d17067a03c43c74053852a0764029854b219b34a439d8d7aa17f42cc718c45d21d91df634a86748e7706a41c090f321f2345c19e82410f6e42148ad8d991a85152e6bd838101ee0a7c14a81d9013201a486e8d430a9609a20c0c1810e51120e86690ec84d342fc16b4053853e1df405290e104d206a47b7885d0306014c0c78eea80a70a541ea806d03b202640348f1b00a63bac2418791037a0dd416b82571c6208f448390b301ae115487644838132431441a823d08aa095c06b82db005a241c1028657078d09a6870829503b201a4877848307aa1cec0d68e931e36023c7758295013209a283bc77920ed1cee870806903b20a54877848300da1cec83fc01b200d1cee877829f052a076404c806901ae115441a90ed0f2242cc120823d067a095c39d82d720fe398a241c0a5053e02641c0910d05ae095c11e87b721661ee43cb90ed0ec6465c05381bf0086011c2418e3b011a391a870c0a51d730e1475c477d852a0764870877d224637440c7885d1b6603c43c7833d1bca43e60d4829f07020c841b950758cae37de33f863a8efb0a540ec806921de448c6e48de501ee0a7c04c838105ae095c11e87b5213241f4186878f0efa0cf47898df68e770a5404c806901ae11543fa909920fa0c3483a8eea84d33ebc39d845b08ca09a283ac0d720ea0dca3bec7b7210a03dc3be815aa1df063c0ca8e62a1c343840458f6f1bc9439e14a81d9013201a43fa876d0f461ee48bc50e5832e3eba870d0dd2246372286ec19f070a0a7c14a81d9032a03dc3c7833d06e60c3483e877b219b0b5c85990bf84ae08f2853cf8f1a65409e034888f009203bc8ba4f8fa24637341ea91429eaf0e1c75d4f5185421aac16d4eb5809e02b211fc0091e660a7c85f90a7047d1d8603085c707360f0a11fcf3300123ad47728d5b1f1e376411f8edb217e063c14f80d90076019404b90ef1eb20b5c12b841f014e00443ad87610f1220d43cb815b08d2119c0df850b1eae3d442b781ad204e464473c50bf87023d02844c6b5093108fe0048f33053e0e1485380091e663b947c78dd9047e0e146ad829f01b20f548448f0902fa0b5c85bc27d0e5108fe1c2829f047e429e14b90ef1eb108fe75a8d5b1c4e03640cf8385053e00ec16b8257014e1d7c3ad9099218a08fc19e837322fe3d02844c19f070a073414f80d907aa3c2416b827d22713ffe1c291989f330a5c3fa4f9781aa125a7c7cee51ab63ad404b8f3300123e3c76d818f01c23e5c6ef8f089f2f0a7c03281d71e820e0416b82df04ae3e5a7c7c0091f1e05fc14f83851ebb3d7416b4f978d561ad47ac8f55052e11748634f8f80123d041c391988b1316247aec27f0e513c9e22e88349e2706b41b94ddf80b2377a772c00922463d041c0829f05ae0b7c890865f03e20a2275cd0c3053e3a2e16b82df0cbe0a22718c27d0c7a1b641824ded853e06b488e4ddf84f602ba2a7c1ad0a9d37562d1863c81870e341eb4009818600247c04d718fbe1ea23eec1a900de43323cec75d0f25002606180091ec91bd619783290db9166623c8f268a9f0ab480643c78b3a18f2004c0c31d7600240ec8291078e097411e87b901ba026403480c32262063c7cc876d083e00e40238d7b1f3a02347d684591f4a101c80043c781863aec0618de52262063c073809900120a4403480c3224635ec11583c70296052471a8e93035203f409d813d21ea0c342758faf20ba153c7d243c7878e08ac8dd8f1b00ae06042cc43d3a17e06fa1e8c47907cd0f1e85b8e3484d33eb42068fa48187030c1348f391d723d746ef829507a63b9406d83d51e261bd46b8913d052a076401d879d01b6063c04b806901e2464c3bc8735106a0f441e38e8a8ecf036c3aa8797037a14dc7f843c788aa0e2c3ce889721960fc41e38107020a407c7c743d188aa0e2c43d84d107a23e3c1f383f1084243947ca46f59bbe3ce414a8ee501b60f548618f1287ab09848b443d39eba076475c82951bbe0f4c6b883d51c62457c20f43d581b20e0c0cf8097052a01a41ea81471d160c840a084d109ce13ac7cb8f8f032e11943b58827235e154a1eac29503b2107c12b83d504523c4c1c1819f0ece3a2c190914b02820cec018801d020e041437a82050b7e1b723b3c0f100760654388833b061a45d4098441f8076036486e43d581e200ec06c912487a70e0c0cf9163039e150c886818884d3030c004829107a6039c1348eb71b9a076412e823d0f6a1d4c1ea8e0b21e6395c20f8d33045600ec0a48080883f0a4475b8dcd03b20f548868e0a87ab039c02183d484d3107c3b38ddb04d2052c0a487819c560dde8798e8284d300ec66e8cdf0456063c07390e701020ddc3a787510eaa1e243ae90670f2e029c0df82690a721c943ee8f891c5643cc74180f70f023f540ac4767852207643b3803b1f311d9e11590b71b6643cc6e4814923761d9a20fc41f1ace37546f68e831edf432c00e90069bdb05148868e2a9bab107c6b38dd5044e45126eac41f035e376c4f7818321c2) (ReplayFast.packedGroup 6 0x6542c08d9708b6120a6ecc0531b29356e0248ee51ab6376476d814b02923d048c68e269c930e9c1d286dc9bb33b946ad80490012392407280d91eaa376479380b31c4d3c9e0a38f411cf20e1c0ce90b89c9339247a04f09833e42e2724cee51ab600240248e491c4e39c46ec8387053e067c0e781c90a861ca47938f0904fa0b5a793c29f07aa0a5c7ac8ec38d4e3ff2738c38702ad39260a38f411cf2021e1c38e4880a7448c75c40498012014c02480871ace03840728edd1dee3dda11fd06b0425021e02980492246376c06f87b11eed012602980b7047e002402480e101ca03647388ead1d8637340438e0b0303015c05c8180810f443c01e829f070a067c8be874f010e0fc435a858b093d39c6029804901b2039407080091ce237446fa8ef7870a0a7c87f4e7180a6012407280e1001239c40598ef69da33fdc0e84e7180a6012407280e1047e002473882291e4e377c7684f27853e0e1487f8f2a9ce303940708e711def3bec763ceeb1d8b0a7c760c38121fd39c605b8e711c6a0a7c0cf80b7070a45f401e80f1232539c61c2829f033e45f43b88e4b1ce200f47c44e71a1ba38126fcc46d07d1012602980491b3334cc8918dcd01be3b0c3d8c42501210126029823f001201246cc910d1a02036c6a18d7b21e61ec26ccc049224635ec14f838102ae350c07490ff1b29055e0cf911e817309fc05740b382f63ffa024c1d9016e01240598d0101b6350c86e90cc816702cc05c81569aa3354406d80e91be935466e880df1df5055e6f280db1dd502e60598385033e02e48c0900e8173437474940b3853e076405c80b707023dbc75c82df05ae055c0c1869504ae197c078823d0f6a1eec3ba90990fbe02cc6a880db01d237246fa907d0d5a083c33a8df89aa3374466fc043022502ce6fb8a8c8093448c68b8d7b016e02d40598cdf1a8603a46ca80f103b21e3c19e829f00d20e0439d90db1a5235448138049061a0dcc06981ad1b2e366484c873d02660e2c26884d51b1a10241f34d99817202dc3da885b047a095c16e86950d5a469a66fcd7b1c961ec686e8d28890344346bd41579c2a036c6d94053847e0024029815709023d923b3c6870e6512063b382291e1a440c1c0829f0ece08a478690db1bb600ec87f8f771d6e120474183211d821ec43c6878b1dba1d4c3c9818f0106337624381be89031d9c1148f0d07020a7c86d8ddb21fe3ddc75b80f11b32025c034819520fa082c87d84808f630a7c3d8476787020a7c75b8cdd19be0abc7388e2b21e63a0c0ca80f71d8a376c01d808122da1d3c3a8830d0f121d74053815902b60d5c32a833d0ece0dcc0cf8edc9d8b38ac8798e8301ee06541c0829f21b63c3401f90a322da1d3c3aa830d0ef21e243cb813302b2056c19e8373035a067c7bc8edd0a9206fa760c0f1070206a419090f9067a456c0ac8edd032e3de40e7855b028139c601e80810ea2419c7c48eb6890300ec44a80a70902423a6ccc03b22e91d860ea90a320d608422ccc2eb0605055e0298d670153109c0484053847e01a4004809903b20a54029829f0152055c6e6803b0b3208a47588ebb0702366475690ff1d861d84041874f218a090411e833d04ae43e416c86ab1cae3b1c0c88f269b33373401d8ffd05ae1ad412b8761047a44440414599807602043a7913d1d75055e054829f02ae08a47588ebb0702436a0abc0a91d760a7c14a838121b63ac485181570e9e06348be4157853e0a5404c80692316428c12b874f05ba20d48be9121035a3b12054c29f052a0764054818f032a055c11485991b323bac6f2838505ae37c612b841e9b3302a40c7819502ae08a42cc819701820a7c14a81d9070236648778dd11dfa43e420f833d04ae1cc412082d91dfe1eec34a91d49b330e04054818f032a055c1148599031a0a7c16b82571b32076414a841f1b9116667388f2c82af02a40cb818f052a076404c80691f6237c48778dd11dfa00ec040874f20f6431485782410b9a055c39a873107163bfc2ea85991ded37c67d88df10152063414f8295070a3b027d8cdf101523ec47964f2b9bbe3caa7d8c18f031a0a7c14a90a30e9e45f41c28eea9be302a40ca818f031a0a7c14a838122fa1d3c8518081007600f47388df11b9139c61c0829f21b639c47258ed081530a540ec8069015242fc7d88de4a26310141f44fb1853e02647d8876d0ed61ee43cb823d04ae0b5c1ba838522853ec614f913105be1ad43558fad08ba3ec2898c03b053e0dd41c28eeb083e06f412b879505b61d4c35a808309023eb286fd0df1be942fe1c0829f01320b5c16f8257047a42cc876841f0d6a1aac6fa845d1bf13b068be874f230502a614f90bf22621d543cb80a904523b041ba8381228706f477540a9852a44c43a781d9218a08f412b91430152461c71a514580de06a406b5143a2621d3c89ec29503b2431411e8257053e44de1c082d6a2630a7c8518ec107023cb285fc29f052a0e140cf90bf0e9e45f4892c2291d8142fe1c2829f21463b02796cddf1e353b0614a81d9013201a486d82d705be095c35a86ab047a3cac85f8f2c9d7f160c0e747619d860fc41fb83f91d821d8475f510f8452377c75850e1835604ea83fd04706f102a602b80ae80a708fc00480531a6602a472b8f6f1d75223e346873281530a7c054806d053e0a540ec809900d2)) (q (ReplayFast.packedGroup 6 0x25c04d851b094613dc4dc4d29848e18e235dc6bb0e52203e2a28900901b0b5435b46bb8c8214e435d89e119d2197432b865f109a274c4ef86e10e26359c43c46bb8a72190440686bb0136025469446bb8c82026c04c880b101e274c33086591282277c38986290d76356c43b480f901e1f043208095013221544ef865b128235446bdc65b1acf25046adc35706b225c41ae898c90ab026c04c8ce6901b14e4320809b012a21544068d289aa309bc0fa89269a871c1c699c7d310a134a6245845092b314f439447db8fae1f4c383434b812e026c04c87330a8e155c2ad836106ba270c4dc895912e2128c172834b0fb61472674c09b0132197432b89d313be339e2c986288f3b01a43fc90ab20ca1e3e3fa800d04251e0604d846310691d9604e80d68e770e6c87546cd80b602b2353c3d9223602122c4c1a12239152e03384d51132408c09b450f8b4618da240c5430315107e02083f507b20f5688d8082878f040c8a54377813e15742ab80d7004a05b21a0c4b10a510cfe0d1810302d50b66053879d037d09060d1813a8303171c0bac41b0785055e07f819b02ea05aa059c20505de0c12029c659078d01260b5816f021614a2004c0090092014c79980a91ace02cc76e814b02921e047b240b39eca02a46b38387016606040ab822922ad060607280d91eee0b646ed415781660ddc0548d671d6e02cc738838700d20a7c0cf876503920a640be8f7b1d861ca2059c0a91ace38ac0a38e4b1d05021e02d80ae80a701240048053010e038407280d901663744775818107a902ce0ab8f09048202cc6f24323833a0e140e742d9a0aa05ec13f8ed084833c2476d8de5013a067414f8385228a073c24a858905b9055e6fa8fad070e392c75381471c8e41540bd827f2275021e0298157010e34cc756806d01b6418c6e6408782ae356c0248009010e0904762848084830a540ec87b10a95021e0ab80531aa2021c89180e91b29055e0048ef700a6055c16c8157224635ea0abc0531b32055c784800882af014c0ab81af01d235448918d9482af014c043824100a60024240910d070e365406f81571a010906029808700a6356c00482411af6448c16c4241833e376406f824101e20e1c05a829503b207240e7829f0a8616043c7833d06e60c8c399833f1d72340219fc3870e521a9c13f82dc85b33eb406f8de48483345c8918db2810f350c8918d5080a70124029808704823ab40a581491d76382c8798e568483021c0298d5b052a076403480990092002420f8241053e0d0419f80fd21e606a409e8faf1dd613ac0c98fa508ca0b621a0ce15067f0a7c76381491d823a4a16cc76d0f7208f412b90fc84d316ac8ac4241852a07640348099053e09040c681a9035a0b640a48e931a5209a216cc29f01321cec77582698eda0e041344241883e0a540ec806901321b3416c80fd21e604ec09e8faf1dd63eb46748ce706520cbc26884e10326116c2b884eb0dba1db43fa88350ed63e942c787b92156204441383f707b6175c1eb82410aa21e9c1ca8341067e143c8bd42d9853e0a540ec8069013243bc71381491d4e3a4c6948ea907021db441a90e70f72204403f823d0f4e095c34a82d89c4f0a7c14a81d900d2026439d8eeb0eda0e043dc8241047a0cf412b82d906e61aac6cb46cd883e1b3470ac0fd21e91b3614f829503b201a404c90ef0d9a1db43dc8829047a095c71381491d260e0439882d91c2a3aaa713c1d9052a0264034876d0f7208f412b8829053e3bac1c0873105b23bfc70ac6950ced1b3636681490e623c9a702ce0508b611947e14e059f9611647e24df18c9a1a6a20fc41f07ab0f5486590f9020a0d4a39dcefb08b63bf220fce3502963baa1eac3d51cc6052c70243d5828e052470a408780a6356c14a804900120f540438e0b1eae067c75d81c902f60c0439d4087828e3aec0438e5687ab00241c283d52172034487f43d5801201246ad80531c4e0a540ec829f070a067c0e481cf02f605f41ea841f1d2603f48ae813d06520cbc2ad8df10e653cae2d686dc9be30c0c394827d09071a9c16e441f870a067c0e7829f032a03dc3c78de50e520cf420f858106e6095c37e82dd0d4e1cca1eace27070a067c0e4817b053e0a540ec8069013243cc1ea81950906067c1c2829f0392389c0bd829503b20b5c6f890de84d31ee413443d59b920f548e94f279d4e11747554f09870e3c22772c09d0311389e7138385033e07240e7854303123b6c14f809d228a11542ae90e5053e44948734edb9d26051c71a4e27870e067c0e481cf0a8606241c3819f039e0a7c0e485431eb934a6753845b1d51014e6ad829503b2012400480531a5234cc6a1854b1af634cc7628e269d6315143944e279af6365414a818f1c4e34041ea91b69c4f0e0414f829503b201a404c809d237a120a2a5cd43031e345c0a2854a9a531ec400480491ab6443414a8f8f21860a540ec80691c4e448c6944e2780da02648319007003600e414f83811ede0b5c8778257047a42cc3dc90ed0ec6463c8cb80a7028a3722029c0091dee014a6cbc6fd0e65014e0048d5b052a014c886819f070a07240bd8d0107aa46e2694cde507aa3c6a029c0091ab6014c6bd80091ffe448c1c2919a80a70a5402990a68e773ac41ea8dcc80a70e1c6ec829503b201a404c8053033e073c14f873b1a52) (q (ReplayFast.packedGroup 6 0x168c345863e86870ce486d834311fa238686988e0927b028c05086510c8e24f4029894491fb0e0447e495b813a02843308fa491fb0274050828705061904393865b0cc207c485d911f0e0e21fc41c890713b623f24aac09d01420b5483543438686434c473490b813a027c86f490381460284324865312ea014c4b748dd8a76440a3edc4630cf2187e414876c86870ce486d90d30686187c05180a100a6239448382e50a661b7c6fb461f92b60d0c19c90db21a61f6c47e8257005a006c10288dd0ca6028405187270c76031c016821d06ae006c0fa8f0d1e023c3c4ae861f0b6621043e0826b055e08ac6a490050d6e242a3edc95b0672436c86988dd04ae00b400d8205018e08741ab80a10fb607d4780838112162394342820f12051f6e4aa86e905ca1f6a4adc3430672436c86982390e4e028c050809f12ba18ec31e87310d161b5c29890f30dd21b944ad495d8a660d5c38b86df12ba1ba432a87089e1715040e54d618452089c6b043438672436c86983570dbe43944728fdf05ca21fc3ea83429217028478588dd0576242a872d0e5223a43cc88fc6e911c943ce32a90f2a23b028c050809f0a5e14b436b87310c7d4446374910f8dbe1c22877c6e921dd440e051809f0aae14b2879c8f521df0d5c38b90eb8dbe14dc38450e780a623f2872c239120d1f6e3ed8342a1bf150c0e38186a1bb10b428c50bf8146027c29e90be90eb1bbc43a50db921e434e2a2809d013e04840c450cd8b2608e42168628a17f12ac29750bb813a027c1808188a14f177c36e509790ee1d1c34c508f8cb61ca2835c65f050d1f6642987d8a0c7214c3124fa584020a226fbc71706ae3e924f4c0a3014237da4edc5930b65275e4eb864b0c8a27a24ebc9d70c86276a81bc7e50fa61c32807c6e9201d409e3ea87cca01f0c5c3838fff8e9622227f2c1d90e693f2e01580c502753f1606382da9f6320e442c86c30b653ebe15181e7043d1b2614e8f768d7f1afc36484d89f4b192411c887921760d0a7c7c1ed03de1b727c4c6dd03de0d4a7bdc81f105e15d27bcc099051e1db27bbc1df043d200e22f839307ba200c2174f6f873644c27aec463072617541ee4f598baa0f6a7abc0f71be93d5604d846110693cce13980ae9e5b06941a8816a9e4f18741274f09833e035a77fc1a101ad3bf623d83ec9df71ad423684989def0a6c1388eeb83c20932738c19f1ce13b767ec8dd89db7192c4f04ed18b263fa2763c5b91d873f9c3834ec186b20dea343c4b10d0d3aee72580d7013e0d4a75cc445088636ba18dc31b06753ade36f8fe106b2434a756c359057a3fc2755c69b1d531d1c44243d587aa0f5a3b9c4390c7d1b06088877301050c6e0cf84fd039d0c4e18986c106350e9e27183a70e6617c41f44e838fbe1eea0acc19501ee0562738c29f06e5398e87180a6912320cc4484e5781ca115c6fa4e4b81420a9406b4e358d2a19e2715c2a90439389e07780f71b41385608487d09c171ce43a84df580ce425a6edc061006d37662d28dd18e021b726e6c5cb0cc202aa6ccc28f03ae096411e4d7b8346040c0a14d6789c6356e23c83ec931b11cc4c64d51834a0d44152837299d30d4481e49e18b2216ca4efc5410e51274e258852a939703fc0b549c386720e224d1c6570e5126361d183e892e320ec428494190ee1d1c35049278db2172a480c5350ae921563228854915b12ac267485784020c22410c2ed0611203e38184f48faf0bac18347bf848e0d4a35dc59d0c6d1a2629f868782ca14aa313d0370e0d11462d0859f006d0d2e255852884df14ec394426d901e1ca4136872104de208c429834b13a621546bd89de869709b4390862704de208c42988210fa61aec4e5809b0132196433089df128218a41ac86bf131a268c1a5426d901e11444f0826f1046214c34389df0c8621544e987290cc209b44a046278d76272c2a0826f1046214c22889e10cca189c4ef86871af61ca2343c45113c21934394826d0cb62502136c26f10461efc04a809904da0aec49346278136026432186268a3b0b4406b4451901e09bc3eb882284df1aec4e580970a3a114413784a10da61ccc33f89df0d0e3f944e1468788a21aec4e5851d04de1b4c399867f0d0e15044568093096e1a2421d852c8d131b4c39986870d12069406b46e38d121a9634380d684df09bc480451ba1b20dea137c4510d76272c28e851b04de1ccc34386890a8222b404986e30b1a1a9439446e3838a035a28dc4510d76272c28e85410e461ca428d865f13862504295835712e20594480426f8daa114435d89cb0a82240404a80990e52190432f86e31282215c3e0826f03e226e609083088faf214c39486e38c8233a2228c6bb139614742a0809701321144391853713862404255852b02ca25c41a384510d76272c2a0851d1ab614dc4e184ab0a521f5c3e986e31aa1147604b809b0a8e155c2ad89c31372128c28e4d5b93be1c7c39186bb1396025c04c8537138624042ab84ab0a5605944b88347013602643eb87d90fa6214c31386290cca1afc4d1873288a31aec4e585410a3611444e14d519aa21cca4f2c6590e511b8e37189a38de21c1c4f244518d76272c4f08d5b0dc61bc44f2870710fe2024326809b012a114424485011345356e35d89cb0aae12ac2948733055a11dc3498d518c561ca228dc6bb1396) (ReplayFast.packedGroup 6 0x45962638728a2c70fcc8afc4cb1aed455e8a88d78a2a7382c04150e58e220334038860f0c0e22fc45a88d505be43941618f349f4b04b41078e748d4f005400286a692af255c7d285051192121c460513b85aa0e22866c3f91d3538ce24388c892af3cdc4ab4e0f80da35da689c0731a260fdc1fc8e389a2701cc03689bd9a2a0fcc68949b180de01b470749578e223e944ab89b107ee0fe4039806f1d223e6c0a384cb1c6526c64ab85050e2223ac090806f219a37fa4afc2391d01255e388807100da355428284fb12ae253c89d899692af13ec3888fa500e601b44d8848d137a44ec4af860312ae0f3c6bc513b825a454a4dec9bd0c0644ea8a9c71100de01b469149b192a626c4037806d20f304b469141278252049c83c515187ee0fe47cd51498e9e1fc41eb5147889a375a8a1c6610e513cde37b83351fd9107e1c6841e9e0f01cc038806d1ab23c1c1168f36a27b254c4e4820f1241439645a90e5117144ee4db8951041e2472707cdff1c1e3444037806d226305146914e0f80de37fc0368d3c9bff383c0a4814b1bfd383e70781471cbd1dfe10c877f026d449632c843aa243051c74a511f89921ca288ec14702923862884c06f00da34b46a381451a35440e49081b9122d43ce19c81cea1df267446081b912fd439e0a4814b1c0d3e963888fa4a1cb083c46750db819e125a824c27105ad3ece29f87289f4b033c06680cb00e201bc0368fa50c1e13fc20d842120923e7c7d98e951e8635f41b0856d122208ac1148f831e3a0b6c13d827d1bce1ca429084471f59433606580290032072c2a281210e520c2c18285c50db60f0c2674fa589f6033c86686030c12125c06580731f4e436c0e78fa521bf233c46083cf1189436e0368d7d00e23d0c0378e950032009c1b08911045608a47c18f1d05aa0812866c0cf019a032c038806f00da12747d98e951e8635f4824856d06c214f4488822b04523e0c78e90b705b5244645a891d025a244285dc07100da355479a822d1e0941ae11582291e2141260368d7d00e23d0c06680cb039e0b7c7d28f83045622d2823c6610402249c1814fed80e201bc17583309f4b01bc0368e951afa05247764f1980e601b46bc82291e313e8e039806d1af208ac7bf4f69819e3e923fbc7550fee0fdc1eb800701053d6e14890948e6f1cdc1094f39832a4122797d04706f53c8629f818a9e37075478ac29904253c3e02790009e0711ec1f44eaf8b4618fa6f4c0d3039d075e1ce8438808b011414b81d704c21cf43da823c9bbb14943e84dd5a09e08720aec51702b9218603381990ed91eee1d586dc8c3f149c7fc42bf852a086215cc06b0baa026c31081d90572425410988610f520afc3ef867485730ae411e87bb21661f7c87682c50ce90ae615d82b90c3e19d26e9c1b91b97146c3864cdb88ee18bc1d5843a999321dc42986229047214c41149bb80e2087c01680d6936b21fc41c85b092fb1a144bcc6f90e6525ce254896f8e061b7249cc65112710146028900092db164c2d8495d8a8616324a5c4b10a52263427a4939876216c2499c19f1c952456178811d0611240e33385970c450ede1db83bf006d239e05180a11ba92386087830a914b3e8c6c083f51f5522366aa8f3d07ea3cfa131c00904c625544ad87db8a0a1852131c00912aa256c30940939076219a004c00911c225f4049834312961ba47e587070fb61ba436f89331206028404f887f10fa1f2c13188590e2a1b1c3898cdb198a332418a829503b2065407b913284c725e449980c7013a028448a82db057637741318f5a8fb71f6c446896c847f08fc042488d9216239a3edc535217e25a2049c343001224cc4a58fcb018e027400d802d043a245449c820b041e25cc44685fd12de08140fa8d4b1ba60364737809f1d5e028c78d89730d2a229404981950d0a1f6c79049399266028c04e801b014200b47988dd71e8209741308f351e0a1ad410285c71e8623e62218f3c91c30024499894b0686006c0168f0f0a0623844b988f911c225cc49980c9018e028c0508979122a0b6c49c82bb041e3ce40298f2f12ea1a4c3108f3a927325bc4bc8933018e006c016891505b6081415d81f5041e3c0a47cc60912de081448a81f5041e3c12470c96d12660324063801b005a181c30185ff122a25944bc82db093a25bc10282bb03ea123478a40098012140c004890b11c2243a004c8e121b60d0c47c800912ba0324062809d0142027c85f854509f6061c49c856d1bd23da412e83851f09257647c895c801342fc47c800912bb13ec47840098a8a0022286c6472199002647c86f10a8e257405180a10e52190400490051b96014c399868b0a1a26be27f86148a2b122434c450d85ca1c5c49c89af137626d41ab85150a1a1bb42c886e11fd9401635187329b971ca406480c71b961a4c39940098e523c3c06480c70146028404f80090c3a1bc439986a30d26372e2ff86629b8b40146e584431b89401622284471d3d23e686988f89fbf3d441c448f989a2032406290bf0ada25741a18fcb1fbe23e42a488f49fbf22cc0968e969f4b1aa424e4f0f818e00b410e4f0d89164422780c2db071137de36d8304920f22442ba48e1a1a6239447090d3217e23d448390ee93d3195c4f44d498cba1ca2483c0a30142192432990e7120d257686988e4928b216443f870c91fb))))) (q (q (q (ReplayFast.packedGroup 6 0x140c26588c5113e235c7508cf319ea3e847a783cf07961b9c269870710fa076c8ed829109cb3b147c643cd89963efa1e4c4cb00e601bc1e483f71f763a6c2c0919087930f247df8e9f0b02052477943c98afe162c75081491de90e567cf857f1f4103e62eb8cad0bae255c4e884e513921b9438388870e920e5436f88ab03ba0fc4067807100da32fc26588c90992053c0a98cc107e603e48de8d5c81f30fcc1e683c912ae0fc403685d523a6013407c8f691142366a07cc1d50322033c0368d9d1972127435a8d7501ce089c07c48a187e201b47b48d17114235ca660c9c900da46bc6c485d50e62362a65fc5d709ca27241ca81dd07e201c40368d550baa36047b491631af913960ee84cb0bae07741ca8cad07e2033c03684e51aee0fcc8e344e58bae077465683f100da132427291071b0e32fc24489ce997f01b42fe89c712420c046a681f512761a7e32f872889cb255c1f881dd0a1201cc37f85d7072a32b44e880cf00e201b41f984e5093a273c6ae870d110a1d1c660859b124217ec33291d3044e1a7a272c5fd1a090e5627281dd072a175c039806d1b0632fc682c3b1138d33061f8861a997f01cc03683f1019e32fc24e89cf0912363a65fc4c91a910e5626581dd872a0774039806d1a2a13962eb8cac872b0774039806d1a2a0e547218e4500de380c2c08e13029201cc0368d151a2601c471283f1005200641e185c7230e386a1cac07303ba39142bf85d703ba01b40398d1500e238941f880cf093a1ad46578e2e83bb07742eb83f1072a436c2724caf84562482272c3f107ea0fdc2728e3c995b232403f892089cb00a400c84e5226a387a272c0711c5208a4490439587e207741fa83f70bae01bc27b83950afe38dc38885811c2e03848738cbf198201c47148e3700de381c03188c5113e235c1e784d309ae0f2c383887d03b6476c14c87311c9d0e5627b806f1c9a382471f858b223a033c014801909320f0c2fe90de83bb07741ca84fd12ad0e562eb806d1a36077426884dd09ca13dc0368caf00e234340378d05195a34441f88063115627448e48d191a2611646838d0923b234741ca85cd1a2e343c03680711a1a248430b82270b8e342a68bc6ab0c310e56455839513913426065806d01d203ac6848d0f070e073a683c06f00da3414065819122fa34221cac06d1a2243c465780711a1a01bc6828cad00c647641ca8d1d05c6429a0eec06d1a36175c1f8919700da01c4686806f1a0a344406780630b0234240c8857f1a32344c22c83f301d21c448ea83cf09a6135c0ee90f123b6026c04b8d171a0e477629381d6a1e301b40388d0d019a0a641488d1d21e2343a8edc1910ed61db43cb906523b507760368d110e2232bc0388d0d195a07540ee81db1a1620dc43e85c70b6a1c1c4ee51db83220864186812d06760dd40e041db83ba076c3a051d580da32bc0388d0d00de34146568063115226fc8ec806d0e6234721cac7f521560f740098397072a42f418891d4a3b3175414c87f521560f740098397072a42f4188830f23ab1c1c81cc74110f9175e036856f090e40e42eb8d1923930fc486d45d78ade40e424385d700da01cc6c784c9019e15bc1f891bc8baf175c81c84872392474e1f880cf00da475403684c91ee6474a8eac49d23a70c046a951c9890e40e41f880cf00da471e6be91c3a39212723c2c5930c8a16ca2ebd039090e255c2eb857710621f4c3c28153237f1c3446b45d7a072175a8d7c07100da132c6ab45d787e2436c03684871b360fc44ab84cb1b0e0e3402684c90bae22846b9909d996a1ca265bc61b0c32166c2e54cb5819a1ac430d866105b52286037806d1a5606440388d5d03aa32d465b822701ce427407c45d780da025404b8d031a6a05e445040f98522018c876876d1eb61ce483285d70ba603e407d82110e82049c43e870711ad427603684670e62367281cc48707e201c403791af2072132c26491bf238e0fd484e91071e9a470c74f5107819e46f284ec4c9099642747b980cb00e23bcc7a691b903960e1c0bd83751f16441c6f7509d819e03340658071093a3bcc7a68ffd2372072c0bd82291f160dd484e8deea38f132406780cd019601cc03891c723a612747a98ef904523ff48dc81cb02f63e441ba8df3213b0a4484e51d380e6472477c91cb870646e28e4c4c91ee5471e8e48f7300e601c403791c6a393033c039807100de12748e3cf531d46470e1148149116946fe81c83f1235e121c8df83f5060213240678073237a3ca28dfd03907e213242658487237e40e418091aea37f033c79291bd9ee6127281cc48707e2255c06780732072390c24e807100e6389472186b51c5e08ac498870d110e20cc2b991bb8a663dca81cc48707e200a400c83f521b638f481c83c2a373032c0e7503980e238a44ab85c71c3e08a4498870d0a7240e28dbcda30322367a8d7c48707e2033c8d784971c6d46be24383f100e6132c86d91a4a34f3a3c0a48ee6a34b3e9c8cdc3f51f3d42ee83590baa3331c342c986451369465e4ab8508a3230524778518f8b861ca28c6c07300de39848c5c1471c2546264518834a30f08a445a5183824222ba8c0c07100e601b46ac82990e62364a8bfc5cd0c3145f61c181cea2f700a400c865d078544062a29100a2f3033c01491689eaf06547ab516b8b860f0a8b4c6570875) (ReplayFast.packedGroup 6 0x1cc03680171af235dc1f98d7c802f34240be86bf0572005c2a383f100e601bc3888cb08baf01cc03685539a7e35141f98d40879b340c1f98cfc857305f4684801700e601b41e685d71a260ae46c18d411a2a162c6c790a5089a33fa15cc54107e201bc03685531a4a34fc0cc858b0e52361c28182b88aa7154c2c5854107e21a722a9c3f308ca15042b780cd00da018c35f8d0d1a8a066426a8729214a340c6a78d730aa634726a7c6b11ff9347604a829101ba1dba689c5d702fa3424039806d1af235dc69e83f30b1635f234ec5470d3a16321bbc0cf06ee12622ebc0170a8e06bc2a0872907e2175a686c06f00da34943d0c3f31a551afe0368d131a31175e39385d70b190f360be8d0907e201cc038806d1ab2355c1f980451ab905f61f8807300e21afc68683f902fa38947a984c90d3905f61e6817d0f4232e62c287288f43033c0be83f1092d05f61e68d0d07f21afc0398fa71c860c04794822902f90f4e0a483d3010105f603780731d4622d40a48ef90e52161c0be43cd9a1a0fe435f83f100e60f3468e87a103aa175c65c4d1d80e6175c72143cd9a1a0fe468483f1019e01cc1e691a48f4334341fc86bf002e151c1f880cf00e601bc0148711196a175c7518f910332038c11587a11a3a228c30d85cd1eb61964230843b1c0932c665885089a9b162c86d47a1819a01cc00c80270d5e195c32f86a322f21e8268ec0cf019a01cc0148019004e184432c8661093210ec34987a1849e02bc7e18fc91eea1e846f94d0d8d7e342400b83f100e601bc7cd8e391d3606646868fb901ca116c3888d1d1a9a3bc42c387291ac601cc0388f49196a3e1c11582911aa6353c8bf82129ac701cc0388f4903aa0c047914d5380e601c47a4829100c61e8c83287f51ef202547b68deb04f241526a7c07300e23d240668019004e1ac432b865f0d4645e47c3824f015e3ef47db8f6d1bd607643d0c6210f4135360398e390a8e06bc264858c9a3b01cc7dc806f1d36472c450857102922322686c0731a121afc71c83f11a1a342435f807300de3a6c2c58ef1029211fc7cd83fb0e22346e3fe88d71a2f22143864d0d819e470a685c4f7118915462a8882b0f051afe1fb83f51a12005c1f880cf00de342c68684c90d7e231426a8d168d7f0fc400b8d0907ea0fdc68684c9019e01bc35f8d17a0163a7a35fc07f1a161afc00b4d0d80de380426a8d0c9a170fdc1fa8d09002e0fc42688d0b1a1b1194067807100de018c71e8e011c46436c24c81990b16161435a83771c2238b46d78149012a1d82685c0170a8e01cc0378cb1897e32c2684c3f11a0f00640148d058786170c8b24cf58aa61dba679c177015933061c086ab062132fe11c8fd4996701cc03786d70da213d2658c6fb09e9154e4158552937f1b6c36a84f482fb032c0be81ca8ec3038c1158291106a37d43a7800301011afe26a891c8ba3076484a44a5852a42ba1e4c2290ec10dde00c869f015d07763d1821281f3089c7ad401781f20fc400b80458b0a1a7200bc3c903ba01b400b80451b360fcc2658d888623033416f404583ba03e41e4801707e216042bd804507e601b48d7915f00de01b439484cb1a4a34fc0c887110573116403683771ac60a5418884a50c361a8c8bc86b11b16361415c8d6c894b033c036802900321984057843b19fa0ff62228d8486ef0334013830f049e0c4632b86590c350c3e330865f0c35011607c857b0e52005c1e4806d03ba35f42658d87071a01bc69580cf00c600a400c830f02420c040568d531a0602542238d950a4e10ec69a861d0c5618b407b8d9d008a35a2026c04d1b290c3e1e4806d03ba132c6c380cf005210e46ca812100da0064056804d888e340a00bc3c900e601b46c7830f197e0f2403680731af21c4407c8d910b0235040ee84cb1b0601b40398d9101964604074806f1a4e06440388d591af20334031812106020ddc6a78d31009a075404b80f7121a1b9c383888510fa212440a84d9094a128c39e8017118e1fd4832812d08ba086435f85d8861f0f2403680731af21c4407c830f09ee26fa187ccbf079201b40398d7901f236442c08d4101d207740388d59196601bc6938cb100c63304188830f0e0e21fc44287fd07fa156c45488c523021cc43978d9308ba174443983910602353c02681d5024d174603980710b1e17442fd89b6998301b403985811a8203a40378d27032201b4039806f1a4e032c012855b23021cc445489511b260da422e87d1217a03dc6984cbf879201b403980f90aae36421e4c0f907e201cc03783c907f20fd427b85030a821a747e38ea30b023be40a488d7118a1b9c383887d102a13642518557118d32e61808f288d3b1ca42ebc0cf079b1abc24c43c981f2175c0ee83cd0afe01cc1e484cb22a23e7a1e4c1dd01f2175c1e6857f0b0232e42bd83c909ee140c26588c50e52235c36f86e7113e0384039807100de018c3208cbf1f723a7c7a68cf1079e0f2c2698707110a21f43a381db23b60a641488fc10d3a1a8c46a4cbf8c821b9c1fb870710fe21f441c88150d7e16c446685c5019a0064013865d0cc2196446a80af116e093c2448def1ee209847924cb980e6132c450cef107ee3bca1e6c3cd11420fdc2658cad9f7e162c77a48a180e622821e6c073079a22862658fba879b03841e4807100de018c1fb83cd09ee)) (q (ReplayFast.packedGroup 6 0x1b42c5857f0d3a351a454c71107e2142408783f1019e032c25484cf0a8a072c24b85d68a2b3424008801707e2145415c810f0952133c452c545115d0ae615c85088a2b044c28a871111ad14566848011002e043c1f8807300e213dc46290df09ae150426787070da61b5c44285fb0e8e1994342868b11aa234c32185148aef03bc464857722ea04c215cc2b912ad045601e811481f3075407c4891819e00a400c912507850f4e01483d28f1f22442bc44e584761ee47bc4395819e1c4435a8cb5072913660c880ef20ee04c427243cb83220384077914d04560a443a787530ef241ec43d83cf07961e3a1bbc4c70a661514089801107ea0fdc3888cef19e201c47a6819101c2018c00c80ad1bde025447b890d0e1a221c419857308ca13543b091d91f1633047e04113802e043c08989b100da00441f8806f06ee348c1fb8d4d22410dde00b8113028e0ddc0368017021e044c4d8801107e2383c1f98d4d1af9120e281861a87a700648c783c286ef005c470801907e200a489a411380da044c1f883771afa00441f98d071aed0dde1f880cf092e13dc036806f0226348c00888c509aa15fc6bf4113822601f445a411380220fdc00b807300e20064013811306ee46947a190a3229a3c747c185c7098e42dc1024377802e044c00883f507e2033c066807106ee3cf4851914d1e2e3df487e86b504fa0e5665c849c86ef005c01e811301020fc4014801906ee44d485d4377819e4222089cd0902250ae626a88c482fb32e424b41318332135409941138e9e1de400883f707ea005c0378f9f1d1e03bc089858b072a3b9c26a887a822700441fa80711e7a0fdc7cf87570f921d3c400907b07e2033c066807300da009c24e8f690d2a1ad44528f7d08ce1754149822b059242bc33a82571e4e3d82008c3f1019e01cc15c8011022604c48a887391f4d04c600b806f00e6044c74880ef0572051c01e919302260ae403780731d220fc40088d4d1f4e039409885811f52066422d858702fa3dfc1c283d30e5105f603980711e7e018c1158291231104c615c811300e60fc400b801100de3a440a38d4d1f4e03940388f3f00c604c47d4819908b605f47bf8483052245348c4874e82fb0fc4008838507a64592098c11300e60fc40088d4d1f4e151c4ab848713a204c40398f7f035e0e144c2903706f904c615c807302260fc40088d4d1f4e121c0388caf1e7d044e1f88113002200a400c838322d60dda089c011002e043c1f880cb0e22044c0e585090a8a05f2089c2b9002e00444548cdd028e044c0e388ae8227004415c80171152161c3888cdd028e235c077803d021e1c3443e88150226133c27b8771094223143bc86e709b20664098830d22cd33d615e835906fd3376039806f219a3a8a454c3f11a991ce62c5849687a70334014801922f60b7433083c286ef44e48dc40118572005c039807100223ba476c83771dc60f4c39c827f04f63b3c1148019015a01cc1f880cf0e52150c24b8921090e3be239cc019015d0f4e039803d1b9e03641e9875f014e095c066913687a701cc0378e6101de043c8c6803d23090dde00b8011057201cc0378e6101de043c8c6807122aa3b62008c017057200f4039807100de052c1bb83d30e7202fc0c88e911cee3a248a6822b0e9e1d44388907b20ce044c00880f30422403c46b47398572005c0a5807300e201bc4548f531d463e4439c914c91530ae400b814b01c200f4039807100de121c0df87950ea61dd466e914d115239da66ec07300de3a24454c0ef0225120e03980711f463cfa1e9c2b901c2005c01e8073021e01c403788a919ba121c67a8f3f1d22120c0c883d30a8612043d98f1899eb22a41f887110a8a427266ec8a906ee01cc7d38381019a0b5c16f8cb18cbe3ac2454c2b9002e052c457473981de052c70e448386ee0ae400b814b00e638cc7d3437787e2033c24b848307e216141bb44838572005c0a5810f090222ba15cc07300da005c1f8806f1af2349c07782b9090635040a28191026642643ca87391152363c2c28cdd01b632c266ec56f00da01cc0378d27032205140df4cb186ee33fa454c56f00da01cc0378d27032203bc0a2813321321e5407481be8e7301b4039806f1a4e005c6bc82b9090635040c880ef028a04cc84c879507e2436c6c780e919b918b604c81d90e71120e8e5806d00e6120c066856f0a86162c2c08d8f1b2213dc4548cb10c5a35ba658c06d00e601bc693819908b601c46ac8063052203ac67a462d9a9e1ca2241c0cb21910ae603680731962363c15c801700de349c0778d7907e2340c0968145025635042c385811b22140c394830f08b601c4039806d1ab2033468a862d05220a646b783830906364a316cd1b00e201cc0368d59019a018c013876b0fea42143d18d131aca0934127833d0c5a36340ae83511a61346e066807300da009c04c809b1aca3634316824e9a2b01cc036801901be02bc67f4d1383b20a541f882190b9a186432e86169a070ae42a0806d00e632c46c783f10e52122446a917b22f2360c2218d8c996301b403982b90b16350400b806d00e601bc693814508fe35e43888d1b07fd1afe4428706857301b403980171af21344036807300de349c1f880cb0a12255c86d8d8f057243cc6a042b9828a15c446440178572472400b417d8952133a00bc17d1a12) (q (ReplayFast.packedGroup 6 0x276e41e8d1684bf194c370825f10b221e46c98865109a1a6c12c862484cb122c350425f84ca219441c884f13b6097c3124fe79fce1c32272c28f09c93f9e7f389daa1bf0cec18250d98676406a7fec3351ff9433603f8232995b19141618cad13b5432642087e906f142ee3ff883ea16f1c840fa89db01260992857c83b106142762c888729ef714d47bd8fd2a1130174894497189161e3a132c5930d36096c13289710c492ec65d886430c9219145d946258b2618927c4cf891cc541de389901512d941b67e38378a0c721dc2c99062a0ab165c3768667206f083c2ed502f88ea15b2411c8230c453c9e0b28f26a0170bb43888ffd82420c127f5c39f078537ae3238dea9f931b846c949458dbe25127e3c7470fcd3f0e06984969f83151c6f94fbf89123e327dec4b31fdd3eee1618cf09f7312cc6c64e05802226a2392c359037238143924fb788ea10f27d4c2bb0d353e8e0f882329f4312cc36e4f9b89163e3615d8cf09f170d648874f85866a412a7bacf5300b606227b8c4a30a9240fa707c4871c1d3db615e869a90c7210c4314f69857a0aec5a84f6188ea10ea7acc6650e653d4e05781889ba3166c6e846878ac21a1a7a7c2b706f1230600888c09e9b10f47a4c47508ee37ca794c5970cce1892793cf151e4b067c0c24f2385360b6a78cc4a91b190be617b82f9006d3b9604f8ee49caf026c72b4f1781aa0b6a78ac1cf03092f8e37386e917c53c3606a856c9e1314e47864ef9873a10ea77ac2f70b421b72416c549105a3f4a5dcc64717713bce245848718e5329665286490c862ef2778c6470caa2eea770c47b07cd3b66332869a994b32ac3278bba91531be44544bb98c9a19545dc4819903240fa5d8cca50c9e192c5d84ca5994a194c5dc4ed7827613d2583c535160d3b3e15b8ede9d87169c36e4ea1962a14d45854e6386a60a941274e4f890e15ca726c5351509391629c8b0e9c871bfc36e4e3f8a722c5271cc539161938ce29c8ad89c5f14f4255806100ba133a716c2b71fe1203632f880c8e8b1d143834e298c8a3b0c4b64e258ca62162711c54302da0d4a70fc21d0bf537766ee843c9c3b20ec3f24e1b83ea3fa270bc5910dca3fa2707c1b90f1d381e38083309c0b1fa48224df38de21cca6f7c05901551eee1d487ba9bbb03546ee4deb8ca219545d84ddd85ae36726e7c0590159367623584770d6d366e25c81690a55365e1d1847308753656008899c9b271c4c2c986451b2340542d94cc98e26164c3228cc89b1b1bec36e4d8b8de617ea6c4c6ff0bf536162a489069aa70b0c6a946278c4e15d26c1c011135525fe008897e934b00444d247098dce1c226b9c64b128935b6259803699cf19146734d698df2166c2fd4d658df217ea6a1c6e51a86240a6b1c1a3020605b26acc1f10b95355e246878e9aa73e0c76f85711f09353e01b82f91a9b12d436e4d478de21d9a6a2d0d90e0d30a66148edb1849214601380cd04a917661e785d8904b209442886289a7f17ec30383e68a37146c7f0497192e216ca654c643195123ae00888ea93cf079c1518254839b066c0e649d99956192c65349d593aa190c32289d893ab275432589e69a6b0c3487243a789d20e9a0c0c06103010b6606d82d88baf11dc2eb47f781ca1fda2a5c1990a9534c6071902e872b196c1ca4cdf81e2337a316c0690c5905760cb815c9a5f119c7ac4d1d853e3c223d3c0e90f4d2276231889c91370a5c44d489980d6226244bc14b112d225601d8894935b01844d64d1b833a04f2481c64312051a1e29f86868483040c12046bb8cb21aea4dac1a713690dde2f18376927b195449e4d1585463faa689c43d087612ac1ce84ce9a1b175439b4d0b88f2138c39d4d09891615ca683c1c712b934160fa865313c1340e14e822299ff077c1104cf18d423aa43864cefa0da020a18dc3830635337623b82a70c661a4a39bc6a70e6d0afe0ec82be998315844e94cb58c9a191c3288ca4995f0d4c13890328aef00ec2bb4cad81261a6a4dac10b1bb926b613885c711ef078410248e1895614aa454c6dd073e22862d38036913f0e6c7a5469d8bce3c0a2ebc633087515de06c8e63010114566cb837289b30b5c32f82de87a707240e782d705be0f362a1869e879700f40718080872b091c14243778da21b5c827829d043d0ae632885b082271b942c889b50e0d01163288fe8802f175478a4011802e004402283f1019e00a400c84971a0a044a022c3f1008a0fc40088017022615041e9411380de34341fa83f71d3d005e00880731a120f341fa83f7072a0ae400b88a10b02145465640178572044c00883cd07ea0fdc68483950e220fc40388f4d002e051c03183cb0a2a3e2c7df8cb50af61ca215cc11300220f341fb8d09072a1c4400b8147007a043c1f882b9237e12a444384cf10660ddc2bb439587e235341f880cf092e005c1e68147113e00441fa8d0902260fc403880630ade15fc1ca80e10a2a3d3c1e584d88a2b005c1e6814700221354685439580e2018c77a8ed70332119426a83950ec23b821e6c011002e14540a28d09022622a408784f700da150426784ab0d3a175c2c088e107e6362426a89ad07e6033c0368029003210e46c284450a2e0f346798d2e91c3160406780cb00da00a40128d9b1b0e13544d684391b2a145c2238d35079a05dc0b6469d87e2) (ReplayFast.packedGroup 6 0x46ec4384231858a272437289cf130a1c14383887d0f96254c89e8885109200444ce80fb0c16271c2c885dd0bb6119c43f87af107222ac038806d00c60c5418982e905ce48ac2da8231045e0e3402082b10582049c8a949e185ca0c524e6c011133a03ec30589c711920b144e486e50e0e21fc332865f13c219fc4e649e18c8a20e442789e1127724ec31249cf8022267407d860b138e1944464865f058a27242c886e500323fa40f8872923e21514056493b83e208d414248c9858a2724008899d01f6182c4e385910dca24ec3298e1a8d9714fc056466d86d2489c4b5462d8dba12fc18442c581f60044302899c841b1c047f640fb8c5a271c10680fb0cca273c2f28011133a181c4e882c512a63fb4199922513090b164e7820d0022267430389d10c5a271c32580fb0cca1ba4383887f110a20e43a3869b11920b143368595855e07c41138f06858b273c07d86650c961ba438388850e8e1a6434d887f109e08344558459058a1a2c4e6844322d50b1615982c50dd21c1c43e87cb10fe20e43258ec70b6207cc0fb82270d96165409383188cdb1e1434589cc8c5b08343008d94841b08344e88011133a18b430689c68c5b272410689d1139e03ec06780cd1e6e254c376913d0d2619942c885db108a212c41c874b1db6341418a81f112760b8c172830312d60ce416f8394841b273c4e480fb0cca1b9438388850e8e08344c282c31be1083607d89c90dca1c1c44288490cca0d8489e85db10fa1f2c316895281f7356410680fb13921b94383887d0f960d844a9913d062a0b941ae896a8c5b1b2c18a45af8cb634a207dc9cf0022267403880730c02271c32586df041a22ac03680631aca0d842c786d90b46254c4e686e906ba1c4c3838fe91c5225ac428887f110a21f40f881f705ca1d1c3e58303062a21cc80783830702089c10582291ac20e4407d8d3b19e21a6c316819101d238c2106c07100e608346b489c7139e00444ce860713a248b49148952841b273c4c280cd05be22ac4e485af0cda274430c86e50e0e22143a3820c8b5f16bc6acc9d10cdb3f044ab45af9392273c06682df00e226141618f3b0cce27344e7898513921b9438388850e8e1ebc008899d019a0b7c16188ab0b5e271c2ce8659041a08bc20d8d58841b0044161807300de01b4031820d245e35bc7448f93084246e420d866d1f223b8c7c380e5032205240209056a45f17546f845af8e0a16bc309522d939e033416f85af0e0a48b44e6861300e601c42d18d64a45b1ba4186864b0e0a01c40368ed1245707c419d8d4aa4531c34444836906c21fa44b589850586489e1aa8378a44b192c38682c31d551fde22c87f6a4430514910520b8cae482a8b5c64522d545ee29f917a8c4b1914312496d8c8a25b277dc40b1df5461629f9184a44703f468d4edd806a3b72093c067024d424e03390929e73063c79c50a98baa3d748548216a44306448f9521f87f2010404147a58f4a1d54040800504250f560a487f707ee408443d801300060f527abc0971ead38963708e249f631b847d842cf859e035a90ec53710e1484e29d9212a3631bc48d8521b8c8244e290cc2f10609485e0f885b8a42b0d941b180d6a427155c2c64cab8c8e1934655405580aa4002908c6391a2a17ea6a6c2f31a9934860a581451a41483e3c58750a413071c24051bd878246f2900c4ab095e1f420cdc19b0fa112ce25983ac9f431c0c7d051df85120a2c1688254a263080c8ef41878316061c08d92089bff1a0c90086b684d708e41354d119bfe34f48988d10905b14d4416520d877212b4267520b8cfa18e2904c09f006d47d605191f4a40f031c16b518582c64612902c29b04a1480e06a82d6a4030a6c1508638a3ff0a6c12651fd834604f28fdc1e104a547e61768304a3ef06943e851f5873a00da8f9c0ef026547c616a828aa3df0a9412a51ed8c4208f21d4c3a9087147ae19881a902793ef64b78d4d1f793d3e1ac8f4ea3d30aa410f51e788f20fa28f2c4d51ead25be175896ea3c714fc25c816323c63d8429751e38a7e461c295843b02c640620afc15f0a5547866ce843ca3bf3fbc8e4811b0609463601e8082a0d70e6c8e44e0f8a72383a6a5d18d1a9641ac78251db8956461a8ecc33123ab041c36e4d4d8e0635328e9c63d0d0609328e5c11b006d472617782f1006d46f61dc91bc85e70bcc8e451978962461a8c6d1972319472617a8036a38f11bc24b51c3802224628dfc2ab043d1d860348760a37b04848d25189a3123c528d7c30b06120bac19d51a5922a0c241778036a32f08b41138d54a3270d5428d519182420c2a8c6cf3520d635aa8c4c1a10309461e29f852899cb33944a05185897214aa74fc2a105bd3a6e39686dc9a4b3a7c69283f71d35460661b8bcd025a29228bfc593127124de0088936a2f70594297457784ce15da8bcc39b07d53aee24a8ebaa2d7164c311516386760c0a8afc6e11ae5156e2ad897ca2ab155c34445d98cce176289cc5430e5144de37187328e131b7c38450e785da439a89ac6ff0dba22862d288a0a2531ba488e512583e2441a890c061078600d4102511d8b26191470d510793b616ca7acc5471eb143ce03084cea1cf0d7487350f18c8a3b425f0c6e70dd22f82873c36902420c14805833aa1cb01848e74d93896616947214745857a1d1268bc1f11fcd)))) (q (q (ReplayFast.packedGroup 6 0xf5a174cf431daa3d1473a8f3f1aaa116c1745273834a0d4a938c9ef150e06e453f5043821205aa7eac3551585390e1ac8a988a4314840eb49d78952390a4b8c53912e125d638b871312e91e3e389878e8af3122c2bc48f59fc2410c7ea41878cba277a011c023013a00bc00d802d0a6642fc0c3853711e9239e32088e713ad270629a910e92d31c5438b8968904714dc29c89c08a3310b432388230a3133263708cc89ebf08e43338f5e9d5f028c0508eae9d5b193c756526f8192031485f850309f615b2936c0c7018a00241b943998142027c1cc5119913244640ae4ec38df23b0a935c7111cbd49a656385351591499e29c8ac880a702840518052a4cb091c931c0ad05112c1e5838b10a4c315848d14fbfa03647e402e8fbea4bf2554004525d81de0664099421583aa08a410a525b90960c4a763c64b1d8d212e3a5884aa4b3446c4e652578e9e020292ac0e5243d41de32290768ad315a43b35253827600c411251d18f9621e21f1cd8907c6186a81bc65b0b4618e27dfc247049608126eac6ed206d299e2d1868b0c71298e0d6856c94bf1c5c1aa8ff09197132418247ff8552414c10e81e9060516e61548dd48a3b0cc40d491d912e604f21fdc3fb1d6227fa278c1f1203509ae1ab826a87ff3e3c12743278dba17ec827832687f70fec27883ff119603ec25784ad095612a436d86d70df212fc31683050a3a1a2c33181fb03fe00da28ec6f90e6606b484391270ad90fee53183ff14ce1be446580fb0a3a0fec53785b9076a0ef48e486dd1152163c89289148b7313c41ff861b07f714741fd805f00c2134a1fdc3ff0a3a141451484f1093e1be41e18033073e13c4536850514a612241d784cb09f6297c175813f07f607c4269c71106150fee1768a3f0e2e0bac51986ef05c60ffc5338a630dc216e441b883f0ffe0fec388830b040a196c53585930e82134c74a4a29803e4742193c2a9064e087228ec727099e04844ff44f189e20ffc53386050762294a278c4f10b4629ac1ff8a6712da20f444286030e1a29ba278c4f10c0629ba278c3ff14ce13c432b8a6b0c0a3efa278c3ff14ce1a1428e8a290c0a285c4ed8a6b0cfa254c4be86f909e20a8c2fd919989c64042278c953054a19f4302851d0d0a25f437c836924220934278901093b707d44ed87848a3b25f41ff8a670cbe180c3028a6f0a3a493c7df8a6a8a3b03ec465865f0c0a25f40d686850a3a43568e386b69f7f294c1d8919894c70ffc3288a668ffb4354828851f85de0c0a1ffc5fd14da1be430085ff14a6285c5378fbf0e1a21fc442881f0e8e0ffc25087290c9a122429986990cca1ccc2a3851f14c61464214842d0a1e29aa1ffc59b0df21b7417185ff14de285c2fe8a6d0c021c3443e87cb110a1d1c3fe8a530c9a12246788fbb0d32292c332836114660d8c3748dd5062a35a411583c507fd3efe52986410cc23efc5144d4d9a9a00da928c68b1be5493e23e84750a1d493628083c2a4970194071828f0ed5492637385492075491e02180db0caa029a922c90f121a1b8458d8fef0611490e02780aea1bb128c86e520b8b46482a66ec6ab19b949062a284ce8cfb19f42874d0d88ce343291fc2a704a948f6376923b841e278291cc46d07d91d363a68fd486bf0d7c68749a78c42269a914c03f245148de01f8082a46b08ac3d2523381ee04ca918cf8f0499477623a91dc83af11d40eb522f8bd2087a837cf8f20790b1e83782c6a45b1c1430d522b8bc61b72914c22d0101489e200889ea44b0e4c22f83d8a3fb00ec04151c1a21e46ee37486e717a146e606984989df311ac77c5197803a465a690c033003a19641e1434585ca0d12687c1ab028126164c28d211a1d465e01983c2a2a705146d6513d81320a3c12c905aa2132c3c50181b915b9418e55a8a87041e2c3a151c1e70546087282bc10323f93ff623983a307dd3f3e175833300ba0c127e0c00f002a42527c9cad7037227ea7c8c41b21813e1e234845d0ae525ae32c896a9e4f019c03483189e0f197c1424ee38a76155c2954e8981fa04fa733c2ab044538c60d48140998314f46604e1b8a92240270cc1212095382e36b852b0a5e0eac7b04e098df61ccc2b082b988ea10e2049c48907621a6404982b89b3b0bac7fe46819b3a1a0431b4dfd8d0218e26f8c333209524ee199859890a7164c41e8853127616ca6cac06123e935be2b091969ac31b848314d598a2e3aca694c651194d13c627884ef1f1d1da603287689a13413c11049d1807a03c4070815b241e020a4e7c0a10546035a4e6c45f07260f5a128c0f1031e056a0f7c251049a07bc31b49c9833247024e3c423133b15fc8e34985829605246fe496b8b3a18e24a9c67f0c71238629e88e0924301bc88489211c3205247044921828e052c73348c985be352a344c6d30e5e1a22253c0ef094e136a455c53f1e4d19b629c8d088bb7033c066865b0cbe1a4a2dac59100890b9e37d807300de12c42b084f4858b3cfc26a8f448463382c04240fb924203ec11889d10022183c4ce4231858a27243728705139e2614383888510fa1ebc3e58231055e0b9c4a9913d1f9e27840f890d912d50b9e372870711121fa4336423184620da407d88c9139e26144e6865f12d61c5c1aa82e70d6d0ba626a83d485cf00444ce80fb0c16271c16289c90dca1c1c3e986df0ca2) (ReplayFast.packedGroup 6 0x1dfc6d3889b02811d8603590fd0eda41943b787fb07ee00042e6886b256e0f6c00a8d9f09a20504186821925411a76310867a866f0a5c8f641358b9a000c6d3829d1a060b7c16d92770cc2184c19b8dac80071754944400186ce000c1f887611b6a43f443d8db10002369c06983f91b5e3dbc39d8d0b0bce13442758db71b72367c34e92bb05323d5c09a40038ec236d4001845b1001000e1b38003012e04d2001c76110f636c40008da701a6000c6dc85e71ede36bc7138295052236a46d58cdd1c8d389e43d8db1000636e42f387611b6a43f471380011b4e063488a822b1b5636b4355840f2181000e3b08db521fa21ec6d880011b4e01a40c680d325760a643fa8753243e020c6d78003073610141f384d11bea47962758d9ea1fb03941b34e278b9a21ec6d887611b6a034c71383e9131a0e6c851ceb91b653b167b78dae9c4f21ec2078db090f721ec9604cef883636ba44fc3f3018521ee43d84d5100121ee3b08db5033e368c22c80e907aa0d9a34ec4650d3a36c23b0c7610f6233ea3b0c0011b4e01a40c6819f035206940d692bb1b46367c6d08e271b6e038404b8cef0ec236c434e90a3204221ec6d684d11d8a227c6d58daf052208ac020908aa14706b46db92bb0352367c0d28e27033e368c0708cef0ec236c434e8da1012e00046d38069031a1d548518da521fa1daa34ec46908c236e434e8db2a1fb00046d380d1052a0a4494a4761834a368404b819f1b4603840d68db70352367c71392bb0002369c0c680d108ca1354098876123ca40846d582950eaa36a485190fd1b4933be1f88417081636bc6d8804119de04c234ec3a30d394a566d48dab21fb09c487e516d86aa1d32815cf8f04a93a2e0718367815233ea03ec0e32451000600083972529000605492b91b3e33ec03e80e1029200046dc92c303be369401f80810e9e1de40c681a52056389c099400199f60524070818d257a4ac47458001000600fc8498da505260a5c6d583671b513a2e95d807d01c24ac48b68135834a368203ec0a919f64aec068807d250e088a03ed2c10bd236e42f78db108ce33ec09a807d100306b46db413599f6034410e82a303be36941168dab1d1633ec6d6822d070236aa03ecdb109aa36e42e6818d061a04d43c187fb256e0f7403e800f0026424c14b8800a587034491752bba5864aec6d152c382924b060d48d9ea57f150426752bb833a4aec6cf52bd88ce11a422e84631b6236dc6da8db30812466295dc1492573067c6d152b789aa0f6a89fc421227d4ac6186929581a24a5410e52a3861a08721b3d05106ce3bda946d00719f540ae2f484d1006a40ac9588db0a05711ec1f74801a51a36a23bfc29d0d92088c9518da48017002c006877e81d71a5c075828d05520a946d38da9101635c46d284a52056200295ac09903b203e47ad8da504564ace0478cfaa5631354957c7311b6d475608291d4a55b0524955c13b1b3d4a5e26884d5252d0f1e0cc81970326367c6d083c71b45494e30e8254884b006c0518db3200210949298db4a5531a5417052a787ee15fc6da52a588163d2a951c229254336b41928da69bb70e7c6ed529f9b5a0c946cf529d87e2400294dc4771b66494e8b08eb8865720440358dab01d608b401f80850e9e1fc483d832b1b4e0a440ea8629042236e4186847d08ee36dc6d98f55139a06640cb84d11b3e35ec6d0432b902236ac075822d007e02143ac88130eae1f243a787f12536173412c8db908fa11dc6db8db3139a13546cf832b24a509666d5822d01d60a4c34b8faf059209646d4529b88aa03ac8858db308ee36e434b825b84b6123a94cc3811b594a5e0a18d9ea52b077c0f48308a527067c1e9485b81ca0212408c3f707e633ec8b08dae9003096411382c88a9b202c6d380eb1002204442d90ab08ce0fdc247825b0b9a21a21cbc3251b59096e1fb846710d6442c1ed825b1b6615341cb8db69d070a5c11e8e830ce94a4614d82d70db64a3e1388308a51b0a8c943c31f1b5942861c9838f1b6236bc203c40700a919ce1a682a504e232bc16e861d0d1a1a543398db88ba302642e850919aa236827b0c061031a064c0c8818f1b6e367c6d0846f0afe139c037809f020615b46bd872f0a4a0ca480992869ae3089c1158da519f621de40590a11b69202e3148807a18633ea314c0eb053208ac272c3f71a19114e1488069212a1db482c81d303b220a412b8da90cea33a481e861d069a398a11fc001001a08fa1cbc45908a6216c85583d9071600541c683971b5d114e149869708b219e21cbc2930d2e11640eb8f610a4e18746d08181032a36946cf83971b4e175411386751ae2084a1cbc32b2515096e00782930d2e03ac22c806b0ede204c3ef848f0cee14e41c9838d072e005400780eb08b201ac65d8cbd0c8e114c403880b109a21dc314825b21220d54272528b831a4a2c6d1914b020605046d0819709ce36da945c18f04823682944c7311b714a1e1cf8036a50b17541c6846707b9429e13d80868bcb17948535283880a1a72940c0d70dc61d9c23786b69cdb1c4c9404dc189d2137c36e4dbb9b76098412c8dc09b7736ec12e8e6c82bf14fc0af52818e2a1c5c60f4e3d9d7238f2723d27f1c8e111c6da527f889a110c6d9527d8bf6185a93dc55d0ecd49e6234883491370c3444d52779f5e1b2414452758026)) (q (ReplayFast.packedGroup 6 0x25c25a9095222a1db40ea83f11052369433983e683bb01a46cf8dad07de33ec1f481370b9a02ec07680331d1608ac0ee847b072e0e0c6d181490f4a408409984d107ce0fc411f9114872f04dc0ee85f10bea11ec05d8e8b07d217341f78cfb045617446d480bd0be60c34019801d004a00ac018800106e635446a78da107ce025c1cb41dd81763a2c1f481370b9a0fbc67d822b0ba236a405e830d1b7217dc22981dd012e0dd484845f79b7200cc34a86971b6a102c952912d093d07767458453059a00340ee87c68be70a7c1528dab1b523a2c11585d0882717bc09b43ef8826007480043e988aa00940158001257a206c6dc431b9c9636a210ac025005637b209bc033026e103c1f44137817a0c340348d9f017603b4019801d08aa11e4239846d1b6e36cc6da8199013643f46d681371bea103c1f59001063633ec0a48da2826f11b46da90fd00d2367c033845508f236dc0cc80bb08e636cc04d88350e9e02f401984d1025a0fac20184111b5e487c67d40bd80d2367c05d80ed006602f422a847908e611b46db8db31b6a066404d90fd217a134440080bd08f236dc0348d9f08aa06642368db521fa03b405d84731b66026c85e84d12126019c3b69065003a17341f0900119f605246d68da30bde1c446d38509057e085c10a8587095e36a41158da5099e26b46d540bd803a103c05e900119f502f605e8dab07de36d4019840f07ce12d426883e900d2367c07684e31b6e066409b90210be6052439c8da28be73a2c2e680691b3e02ec91a8da70be617dc0848db91b4211a47ab43ef8066103c1f383ef10ef138c6db43efa1fa00cc20783e90b9a0f9c25a84d100d2367c05d80ed0332116c85e8097001636846d381090be505760428005042102f614f815c80d302f4034835f855a36e2192c1cf1b45041e115928c80d302f4034829f1b5501a60348da7006204140838dad064a08842f6922a80d30074034822b1ae233ec4458db080d33a2c1af80bd01aa040c6d0809700660fbc6db846900d233ec4028db110ee173420983e890ef20146d88e8b01f23694209808e900b3a2c2ea80f910ee3692034c35f00d2040c6d0809701761fd4855876d20ca00044028db10baa005c8468015061a0f742688140900b0d7c0818da1012e02ec05e80d5020e04140198805104f0fc480f4805a22a1da42e680411d890fbe01983ef08ba119c6da88051b610fbe745836706be040c6d08097017602f406a803300020fbc6d885d5211a0c348cf43ef89e60fbc1f385cd072f0fc488a435f817a03540818da1020e04140198025005600040cb818f1b6e368c2a780a91a3a0aa46dc8cfb1b56369c1cb8db10c5236d4273835f21710e5e2798396900b13cc952473d9022343467d4397a03a0fba1c7c8270ed502f605e815d8056009400080d6817b02f46d380690206368404b8105017603b422a873d02ba0e3c4028db1072e35c46d58dad06a643e2402c38f017a369c39e815d1b52076422a80690206368404b80bb01da11e4239847b1b6e36cc6dc81970a2e18843b79133100a0cf444e90a119f608ac6d690f91b550e3e05e8da70e7a05746d481031b42041c66e8db108f211cc23d8db70a6236cc6dc81970a2e18841c78b6e99bb37046da80bd1b4e1cf40ae8da908aa01a40818da1012e02ec0768cdd072f36e423e84771b6e36cc0cb8517072e1daa66ec1d908aa040c6d080bb003a005c2ea87a90ba21fec0cb8cdd1b6e0e4c713c4751b65370639e815d1b52115405e8da70206368405d802b08da1f742378db11b7236dc2ea81970ba11cf600090fd1b6a1cf467d80e301c236ac6d1838521711cf687e87b11b6905760ae81eb1b59057622a80bd1b4e01a40818da1012e041405d801d0ed61db43fa876f210a419441490ab100a1cf46dc815d08e611ac6d88db50baa337400a80171ae236ac6e0861d0cea1a5494c82de9b8300c4947824e99bb11541ec886b19b905760818da1012e02ec22a80bd1b4e01a43b590850ede201439e8db90fea42ac076801d006236cc1c78255067a05746db847908de36c46da85d50726442c1ec8cdda53a33ea1c7cdb31b72115404b80bb00d21dbc40287f521561db4414861d0d760e3c28b8db708f211bc6d88db50baa0e4c33a848907b10e3e22a8033003a10bc1c9838f1b6236bc20283c28e7b1154076803108f611f423b8db11b6e36cc28b815d07261cf2395c62f0e561b722fcc0250056000487e80d708e236d21cbd08502b502f61cb80bc8be717cc2fc86dc8e7b10bc19e9252817b00c410e40bb81760a34018821d250e02ee000802b051a02ec01280d68177369c14c8db908ee36cc23d8db1072611f46db82951b520a446d580bd01760a3407680310d1a093c12a8271067a0d446d28da103aa05743c6873d007e0d9a44dc7330da218da413c8270aa921ee6f9833a83d70c8494541e990f607a40f58dc090f700d4400c40f07d51dfe3108da88ec30a84371836105bd1a9622c90fd083e05246d68d9f09ce0c846874425855a01b40008381084a1a9416f43db87b6064c6d19299053e00041e943db87ee43f4233806b052e02643b588350ede40843a787fb0ec20f6c2ea8da70d92340c6d2830d007e02143bf8d9f09aa49d44e443db81320a5c233876100d643f43b690650ede1fec1fb80010e7e4adc1ed8d9f09a2) (q (ReplayFast.packedGroup 6 0x2e18e8dac800700cc05e8db1002e3684084810b00061154233846508be36e46db8db30a4e1cac2204003804a00ac000800b1b6e0054001900d1b71000e0058db7002a003c00180171b4202f46d880691b3e0074012912b1b6a02ec6d183d5251902ee07c8015001636dc01280171b4203ac6d5912b1b6a000c09b8da7017602f46d885d5005602a477f8385102233ec23a920305be34bc1148db30d2a1fe46d2882904e21dfc33a40f9802a002c6db8025002e36848958db5017a36c409b8da7001e02ec054873c81d702f46d881371b4e17540058db7002a003c00180691b3e02ec012802b1ae2076c0c88da30152162467d86291b69005600181371b4e02f46d88015055a36e42ea829f054a36ac6d48d7101d612946da87a90ff63d749428db31fea36ba00ac35f002e36840058db70a4e36cc2858003026e369c05e8db10baa200c31082a51b51000e0058db7000643f47458db5042a36aa001c0bd1b6201a46cf84d1026e369c0058db7002e3684012802b000606446d180a90b021cc467d8db9002a16246da86291b563bfc1c28de8802b160406a900906c6058c0e64003826e369c05e8db100060a7c15282ad1b5636a46dc809903b217546b88f5a8007000c1f781611b71000e0348d9f026e369c00a8dad061a02f46d8800b1b6e005c6d08067017600043b790ed0fbe42cc0018219041203e46d58731070236e46a883731b520cf411d867904ae4aa207cc0f90456041a10cc1371b4e005c6d080691b3e019c05d80310ba242546d481d506a233a46a88da51dee095c1ba905b1b5500560058db7002a4a22083c8071b49005608381371b4e002c6db80171b4202f46d880691b3e019c05d80250baa05843fa90ab0f46086400a81d522560f646d28db507ee201a0b0c0bd1b6204dc6d385d50cca002c6db80171b4200cc04c809b04da36a46d984750a4e110431a8d64820f04dc6d3800b1b6e005c6d080bd1b6200cc06a81070132026c6d48db3054e149c2208db90c6a17546b2826c820f05846d581371b4e01a46cf8067017600743fa87a3044a36e41538da9020e4172112c0bd1b6202ec2ea8d71042d058609b8da7017a36c40348d9f00ce02ec150829b1b7236a42ea809920c20afa007c0250056000487e80d708de36d2005c0310016369c15492a30016369c15480691b3e066405e8db109aa005c6d0810b021202ec076803113921e0c3fd8161217a026404d800f1b5236cc1ee83510b9a279c1128635065a1b720b0c031072e173410f400b884a0fa46d580bd1b6205846dc85d5053e01a46cf819909aa02ec0768397001642f2212c3e91b5605842a3830d1b5a0e0443d416187d236ac0348d9f033202f46d884d5002e368405d80ed00020a842fc83ef217a10941868da3070a0dcc0b081c887df005c6d080330062026404d8da907de36ca212c3e91b560a842fc80691b3e066405e8db109aa02ec0768df50292454c2128cfa87d300741f4928c882717546b881da87d33a2c0348d9f033202f46d884d5002e368405d8033006208ac0ed85d51b720fa404c809b1b5236cc15383ef88ee18cc12a816908810fa60348d9f017606646d680bd1b6213540768df5217a05241868da30706459a0edc79d1f820f7200bc1db002e36e4012802b00020a842fc80d7002e36e40348d9f032a025c05e8db100ce02ec22a847708fa11c43b78db31b6e36d43fd83ee83b7005c6dc80691b3e065404b80bd1b62019c05d8dab1d16076c3b787fb07d211dc23e84711b6636dc6da83ef8726135440883d687d336ac74580691b3e065405d809700ce076c3b7882b002e36e43988db7017a36c40348d9f09aa065401985550a16145c21c8db283b7005c6dc80bd1b6211949574017826e369c0348d9f032a025c05e8db101761754233801703b636ac40285f319f5076e14f8017817a36c409b8da70baa01a46cf80ed004a00ac00081db002e43f474580d71b6a36ac237846b1b5a36dc6d98381220a446200bc0bd1b62119c09b8da70baa01a46cf8195012e019c05d876d0ede41943fd83e907de36ac6b88805002e33ec00a800507ba04b484543ef80d2367c09b8da71b5a02f46d88467032a02ec04b80670eda20a42ea83810cf21a5416f43e9817a36c423380691b3e065405d809700ce1dbc3fd876d20ca04dc6d385d501da424c8468219002a07541ec8da507e201fc95941db817a36c423381371b4e175403481551b3e065404b8067017603b465d8cbd061a0bd408684a1072e1db43b79093217a423483287fb09ae35c410c801503aa076c1ec87ab21990e5e05e8db100d2367c07680250056000487e80d71b6a11bc2358db70a9636ca109c46f03bb15fc2b6413780620aa4943821c817b0fbc67d81370b9a02f418680691b3e02ec01980250056104c6d38dad03ba02d40cc8191032a04a46db8da31b4211e41c181090216354468e8da91b560764115821320f61d3c413808883bb01a46cf80bd0826369c6d683ef19f60fa409b85cd061a019c05d8033003a009401580010be607746d58883070236d41b990fd0df20be41cb82291b4a17842f386dd1b72042c6d080970eda20a433d861d195d0e5e019802b004a00740348d9f017a02ec09b85cd07d20fbc67d85f3061a00046d681dd1b560e041b982f9110636d487e80670ba236a46a88da1021a) (ReplayFast.packedGroup 6 0x369c14880a919f608ac74580010c5202ec1fb84591b7202f46d480a1054e035c0378d9f026a228c03288350fea1da48e6874f0f460014044812d042102f600a8da7015233ec005822b0c5236e41e280bb055a02f409a8d9f228a027c6d08197255d04d60cc92ae817b00546d381d9013211640548cfb07ee002c148822b1d1601940018001106a1fd48e6874f0f4613440448211025a042a00ac2a9002900e62058db0802b01c400580a919f6000400a8db5213636cc05e8db1007208b46d290871b5902f600a8db500e2000423680d7005e17bc2058df8807300546da8071001602a467d8001085200e46db846f139e035c6d480eb1b72188405e813507e204dc6d28f771d5e24aa09ac46f015233ec24e92a7123502f607586af0c7624aa01cc0151b6a002c0018001017a0fc40758db900720a4c1c9845f01363a2c0548cfb00ca000c00087f5215604d444c823f07b904d61498e8b015233ec03287810f861d3c00180010b9a3ddc6d292290212368c0f492ac82130a4c2c590b906ea0b3434a849e817b117c04d80151b6a002c74580a919f603ac6dc829304321cfc3b485cd007e3ddc6d24039842a0664955401783d636b200ac00b015233ec00b8db108b200542e685e91b720a4c34b80bd007208b46d2854d0cf100e674580a919f60afc01c8007008200fc4358daf1b4a1fe42e381df0f92081412b82c8817b1a5c22c80a919f60fdc745874f0eb21fc4409825a802b005c6d8800b055e02a467d80011eee369401f822d057e1d5c3e48259043e079c4dd400b9b56002c00a8da7053a005a00ac0bd1b6a36ac00580730002075400a845d08ae36e46d982a10146035a00acdad1b5600546dc8381026900566d581d5001601cc00080151b66028c14f80d6802b36ac00a81091b520a5405e8db521fa02a467d8065053202643b787df0d390a660ea81091b5207646d68dab001601cc00a800101820a7c1c080d7026a0b7c16b80a31b721a5412b8db30c423a0a0eac1091b52076414a80a919f636b405e8db521fa36ac005801500ca035422a847908e611ec6db8db31b7207540f5c1eb0332367a0eac62101321dbc3b687df0f7219d419b869504ae0b6a084c0a919f604246d682291b4a36ac1c0829a821302f46da90fd1b56002c0398015000236b419291170212115423c847308f636946db8db31b72075404d8f1b053241941969094864b36b405e8db521fa36ac0058073002a02a467d8065000236a404c8295094a419414f832501ae115423c876d1b6e0cb60f588611b3d0c966d480a3125236cc2f085e70c7e36e4310892a821302f46da8dab001601cc0009117135a11cc85140bd9b563bec005c00b02121ad405e431d882e1262084c00b1b6202a467d80011b6a0c746d981091b5202848898da725320c943558db91d720a641b389ad04523692084d299046a0c746d98db1015233ec6da83f7001600041968da706ee0a744dd8109222618fc16f8605134e36e2196c015015233ec88587f32166076409a8db9066e0a7c87d431d863a4a64195c29f05bd0c960008311222d0c7600580010146444c6d38db11b5a0e043558db91b6a1ac439480a919f60a641b382291b4a0a6c6d483db1b6e005400085211b5e15ec352832485370a6c824400b9b6200540548cfb01aa0cac393832d253204d487f82df1b7236d434a831d1b4e0ddc93b835f0bda0e5c6d984751b6e0f6c6d4929100161b721cbc443098e36ba18ec25708aa02a467d829906ce08a46d282711b520f6c0ec831c86cf02a467d90fd09c90d7e151905105110cb694c920286570354394929909b10c767418db70c42389a15fc3f710b5005600a8da7253204d46dc85d51b620afc77d8db4857f4a6409a8db9002a369c2ea8db10b9a103c4c68db308c6026c0398299015233ec0328003000243f415f829b222e136416b847904e236dc6d287290452075401f831d0fea422c3d1821107a60c349568da2863b064c6d185871bd10afe87e9299026a36e400a8da70baa36c42e6840f131a36cc231809b053236a40ec927f1b5e0e6c7b783eb23ce480c6db8257066e1ee443091e4826b1aac74f40158b9a0a743648faf002a36d435a82db051219842108614802b17347d78da900020afc6dc829d137600546d880a919f60f6c6db81350d620c7493b9202863b1b2449d8d02857f0a744dd80c91a0601c43b04015853a0052155d04f043d08fe94f929684770a4c3fa422589d636c20edc003000204f20aec45907e646a205dcdb11b4e02ec6d282251b7218a41b340bb852201ac87e8455000600044058db908ee11f46d98db701360e4c40880bb0eda20d43fa90650e9e42ac1eb9297061a057440340bb800600040cc8d9f015202ec67d89cd0ff21fec832875903b60572112c2af01aa000494d832b19f5079e6dc84771b6611f46db88110726026c03590fd08aa000c00081e71b520a3c10c87f521560f5c94b84d5253d08661e3821583324a7a0f4c149253d076e186813a839b08ac1488e8b00ca173411f883508ba179c6dc41618b3a172a09bc03f05263a2c68680851b4e1d3c03890c500020a4c6cc8d0d1b52273c6d3410b827a367a084c2ab0bd226ea083c6a908e244fa07cc39b250503ae3548471017b108424c40bb80060004034c4d10279005e2f7801583d2087a007c1931ea9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16262ab8df28a5b3bbc74c81491b010126024872711350126296852900921b5c1ae83691aa218fa2c3c565111d158e2b1815e8ab31a2c287863f0cb634522aac6fd23d509562d185a704a9153610091ae8a97026486343d387a636ec6df4521841e0c66096831885570cc415482aa89e73b5473a81491aa9139619a859889af130c39441618cb21b6c25684af1fde05842628308894b048454c447b85d63ef222ec65902c1115e38b82e510e511564338453908e3752220c5391c9d1096210849e883306440df441382962742205c4e71a1d0ffe2c886eb0d9d0ff62f48e6687df1be42ae86910e650fa61ee8a9706aa2a521eec35906ae2b020d3c07320d505c60b58171034e14a21edc3fd1b0d0f566e28e9c87a702946dd8e6b04ce39fa1e4ce4907cd0f1e1548f12878b11342238f94874730240dc8bfa872f11ac21c437788163f421b3c2bf08b2452219bc05d00b20622196c23901d50c9643886c30b6104060808d6c863b48ec4258dd48637197c4ac42cd88a20a8610080c0853b03fc0b64299860a3a5414ac2f1027d0a4610081098e4e0424493830884b715640af42599ad63e0c1fc8f7c847f08fc12c8d3b04523b4a12cc22d044e34e211fcecb1a6e08ac764423b8062007410242258cb6091c144421f89161a6210ec6451ac108666af85711ab9085e08f8820842b168c010801f0bf6087415180d50ee508467e7893a83d71c340a68749110d07a6836869a83cf0d5456341db977a122c5d741d5814611d477f41cd8a923dea09bce951c6e051c6be4135834e40ba097d1bf0c7104ae11c83cf1ec504a62d1859d0c21046e32f8498800701c4001410b852a1742084c3b9078213348d240eb8c863ca2073c6670d31030633085ca817b196c31b40bb875e485a01cc01d02363d4a00bc1231c5e208200ac1ff02460c22005c0e70475001614e90511be20b5a001c1df1bb500060018db1000a000423c80171b6d000600280391b6a000c6d88073002a369c00580a919f600040608d9f032a06640c88da11b6e368c725809f0a9e36a46dc86970176042c6988581235502ee0018db1015233ec00580151b4e08ac00280c11b3e00040398e4b1b5202ec05e874f20f641740978a12818302ec0ed40bd817600e46da80031b6202a467d800b002a369c1158e8b00d202246d783f107360f9a05dc005000636c405d8d9f033221da05dc0030449001601c8db5000a000c6d88073001600546d38291015233ec1158e8b000202f46d480bb1b5e01041fc80c10ed102ee05e8da9000a000c6d88073001600546d38291015233ec745806500020e6c05d87f50183026c6d984731c9502ee05e8da9000636c403980011c9602ec01c8db5000a000c6d880a919f6002c00a8da704563a2c23d84731b7236cc34b809b01820fac2e684528183002c00a8da705223a2c0548cfb00ca00140018db108e636cc04d876f0fbe08ac01c8db508f636e434b905904ae035405e8da90cee187426f84e907fd02f601c8db5000a000c6d8800b002a369c14880a919f608ac7458065013217447bc87f50b9a20a43a980691b5e0e6c05d898d1e0636cc6dc86210d2e19da05dc0a919f6002c00a8da7045600e46da875319de01a602083f910b500e60758039000636c423680690b9a48e405d84991fa21abc05e8db703263fdc6d140bd89e6160c8db406980d236cc6dc80031b6211b400080730072392c6d48621002a369c002800b052202a467d822b094a1ea43ef86750d2a126205dc0031b6211b40028073001600546d38291015233ec1158e8b000202ec2e8831a8177002c00a8da705223a2c0348db3013602a467d8065000a36e43c087c3000636c411580390002173420c92391b5e0104275908b1b3e05240848da28073000c01c4069800636c41d1846d000a01cc00580151b4e3a2c0008e4b1b52102c952898d0b9a4ad427591991b3e06646db4005800636c40398001257a36e40028db708b611846da8db3055a426a002d2bd1b72000c6d88d0b09c636bc0028db50812001e2f38efc800b02a467d80410182000c6d8800b002a369c115845707f2216c6d9874f039a3ff2001c0030002001c0608004800f000c0008007061a4aac03480a919f6002c00a8da704560a4405d8db5017a3a2c39b8001033206446db8da31b5a4a9c8be410b861a000c00081292555001e03480bb1b6a02a467d800b1d1600546d38291045602f40758db90e6e0fd46d782170f521f7c003810b215236cc2358ef9063a18743be410b80060004268812b0215001e00a8da7017636d405e80a919f6002c1158291042e41ec3a787a90fbe1fec0348e8b01d636e439b83f51b5e0fc40018001079202046d280071ec20f746d184d1027a367c0cc8db71c6a400a034c003000200160028069026902f62ea80bc826b04dc23281351b6d04de05d8db5001600546d382911d16104c05e4135817636d423780a919f604d41f892a7092d04d605d8db5001600546d38291015233ec1158e8b1a1a02f2002c0bb1b6a001405ec0eb1b71001600285cd015233ec00580151b4e367c05d8db5052208ac74580011a1a119c20980110ba213546d48db708de392a002cd9f001600546d38291015233ec1158e8b00ca02f46dc85d508ce104c1369095211a20d4002812d24ad02f605d80eb1b6902ee1e2800b002a) (ReplayFast.packedGroup 6 0x33416f804500e601c40368d4b040224d432782bb1efe3cd42ea85f28b6b245c106898b008a032c038806f00da3cdc4a6820f0a0e34d40e784f2841b16d42278991008a181c30089931312192c106894d0dd23fa42c98983131d22fe038806d1a9516d62278045019a01c403681f11192245a227c44f131618144bf444f889e011406680cb203616641b9444f92fe182c4c4844f03e21b942da444f917e25fa022c97f089e2644302898b008a22fe3078992808b2b044c0870b10fe20e4227899112fe245c30589890b22341449a844f1322197c4c48ac113021b9c382804503e21ca426491ae81cf190c073444f93ce22fc4c98ac113021b9c38388871066113c33680fa958313e44bf48bf889e25fc2cac50712ad113e4bf844f1326245c2ca860d131116562ca898b0b22151c4bf844f132613fc4c08df30cca0cd44a688bf025a3754107925a8b2b25fc22786071325113e2a3844f1316260c4c78595142719944bc498380e601c4474c5a30d1635922cac44f131625fc3008989122e164c2ca84f913011656325807100de01b43738fe90be608b4113859509aa347a227c97f089e202628080fa889f284c33286e50e0e21fc4048547234626042a489830a7a12ac1a58429089e0ebc267812111d1284e3728707110a1d1c10f80fb13cf14044bf424b8db6112c125835293a70cfc1ad8d7a93a31b9c3748950939f159447049c986ae2aa24ddc061016526b61ab8a98854f18dc31e82a72461201e1528806934f121c2458c1092a7404435d492b841e3552431c8630d3524a633381190d31203e37a880e8f8348ec7ff904c8eeb06b44bc426b8f8209aa291c52308ea0ea23b8cfad1f3e111c6f3475f856e0b0c5de472b9fb2133a28cc38d0a31188e7d08d4c8a3301ac23390ac89731b9c76844b78dba112e25c84b7006d0f566e283d51b92113475342dd870a0b72132c64d04c90f7629b85970cce14621e5c0d308710e2e29c8a8686bf09449078080869f1cac2c641c3812e45ca09dc1a5069e410a09bc6b508e2126208cc44b0886188a088c6e51c5103ae8268d3301d5001618282f1000a412c06ec1a90275001608c80051b9e0c2a002c30b1c6e379c0218e9501de001412b81371f0603740884137838647e4002904b04fa0d7c1c54005838647e409b8f83000a0e2e0cf8385053e0dcc17586fd066104de8fc813703c7078481e41379bce3d9c12e80dd1c6e010c74a80ef0223029c3af87750222430c09b41c39c6e3a54776811923f20c2c18286db0daa070c6e78de6838706440a280ef19d633b402180db022241a43ba83750ebe1e540539247037e095c1ee853912563fc208cc27b0231060e4a98182823304647768e371afa052c18282f1061647e414c81c303c50a660c1818b0a7e47da0f1d1f920960c2c8298f4302323bb471b8d7d029600f418282f11bbe3e0c8a6875120ce044407780f11d2a3af40d18d7b21c246ca08cc27b0231070e6ef81c30711020601e80e10296020208ccd7d03c6412c120811883c738dc6be803d0616412c8fc8e95026e03bc0e181110eee1d548298f43229a39c47c141c3860a0bc482581c30276078c74a427ba1860c2a0f1c30b03c6430c6be41e39c6e03bc185904b007a04443bb8755070a0f2a08cc30505e2412c71b8929209647e47e5806f1c6e3af40788097007a019418282f10616078c0888771023203640718de71f06016413d80051dee00dc7a18f6707163f9208cce37007a3af407881110eee1d548258125060a0c2c0418119134e3e7c1fa8fa709d60a624d3c1e300c2171c10249539e4205ca495c0ef01ba010c08887750ebe029c12e906f1ecd0466182830b03fe412c17881189253052c494411987e238dc8008d7d0232052c09b892982760674776411987e240046be803d0232095c1f890011afa00f43ba87770ebe1d544948de701b2029a494c3f1200235f413d83cb9f060f2c11590531e85249e04c828f0fe9246e2c8893891470f242fd489fa0fe48f244ec6e120ed226e3288ab691331a2c287488b833e46d2441c6d90dae04e4086487b8a722c4a43bc2df050521ae0dc8ac890c3158466086fb109706948da482f8ce62c42415c01121dd209e4fc8ad503722ba240dccdb0a5120464a584e7067e274a405c67f24c1201e36a86db205520163458772900705c42974801891620b234ec18f0d391fe63278f6c8ab3168c2ac4413831e104a3f0c465256d09ae324826a8fbf14dc86e47c78132492a3e1c1a11d7d1a0632b86808e7f00c439f46c988121b223dcc459113d1ea61398f228f4b03648fe47a385aa3c1a3cec65712a51e0632f91f0869714f41a5477f884601422b4c6fb0ad119f632b867c82e7068c0b9477d805e3b7217ac2f523b11dbe32b91d28ecf197c8ef425f8e26097a3b0c6f31a7d1cfe00e91e28e7b193c7c647378c9e3e6a395c53b1c451b3e32b8dfe8d9311b439c45518aa247ca09ac52702691a9602e87e08d3b036c0df467b832a48ca33bd1571f4d0aa615482228ceb0e6c8404673940a06e456f42b5856a19bc34d45798a7215e2319d0bb1f9915ce42c848d105e425c7ac857283d704b40f546298ca6443a308d0d10e1517e62b287668bef1c44776421f8c9a087a2fac2e510e917ce75587068be316446ea45ed8dc216443289015127117462558e2f239d)) (q (ReplayFast.packedGroup 6 0x544280893682a3011408b81b901f60544280820d0e220cec175861b11d608044dc4151829a18140da414d841a1c4408b80450386185c0a8820d0e22070c11f89dd0dc207e40a6833b008a0da44bd869f0e2e0d54299865122ed08fe38688890fd2011411f82af06f908fe0068045019601c403682b5039208fc0f88dcb03861c8447f8e1711f50b9e29e88ac856b053465881f9801a083438881c30c2e0334065807100da006401382d7040a07e449a823e83f3083438881c30c2e174c08b41c3829a0834006871100220114305865d13561c3444487e9038624dc822882b227223aa0e1c20d0e22197488f854c836b20ac1e688ea829b0834388833b019a0b7c7c88613029a070c0da893e838701140a6820d0e22278c38688890fd23d3c006414d801a083438886190c263e4406682df022e0114037806d029a0b0c0e182b503e20c042e285bf130a0df43f187e50fce1ef43e98747209a252442f87f9046a199431c81f8856b033416f820d1f221c443098619029a070c067845d0d2607e60668027049e011400682c3041a1c4419d836903f225244f58f5f12f507e6022800d05861c344c0888912861fa47a741c3841a1c4419d81b58402198422e81c2829b033416f820d0e220cec0a6830108ba06d433081c3850a0da442841b5808a083438889ed0e1a22243f4800d1e9e251a0a6c045041a1c444f6870d11121fa4066800d05be045c037806d029a15344c29045128d05360068045056e0b0c306860b0a9a251a08cc5c50e51045e08c8117119a230400680450c1e181c46a88cf0586053445b8359219234120a6c045001a230408c860f11aa0b0c30388cf019a053426c8117119a01c403685db0cb6234c3338cad1e7608a46ba414d8232230427f88c5029a03ec4ab854912b2231a0a6c8c10a0e0466106800d0676045c46688d7008a0da445d871706aa046446286e70e0e22243f48f4f06f222dc16188d50d3e14cc4bf411989f2230208bc8c1029a13fc08b91830a99045e460814d09fe235c36f811701f60b9c46385350e2a011445b8ead02310536460814d0a0a235a0a6c8c5008a0834460800d0e0a1c2c19d888906d21fa445d835506f20b0c08cc60b11a9045e28088c0801b22d48e18501008a03ec0dc80cb039e003446d8121022e01cc036918b1a81045e08b88db0242247400680cb0a8a3c540e791c3019e1354490856d0a4a106c267411789f2470a006c04500e601c403781171cee05340dc80fb001a119422c8e7d0afe39ea006c07100de01b408b8d1f041a0044022814d036a470c0dc814b1bf60c04734803f010a1d6440987510f3606c448981190dca1c1c4428747084239ec24786950c9a0ad418887691ce6003415e81f8829b244c02281190dca1c1c44487e9110e1d24442874700e201bc03681171a3e01cc73b80110196018c00c8e5b029a073c85c8581007a15bc73d8e7d10b6039422c874f0ea21d643ae8813091e33d432680a7056a36f40e18cf31ca1046608c8924822f046408b89248ba705440224117a386011408b81518372202208bc913008a1b9438388890fd2221c3a488850e8e0044065807300de018c00c814d02a200f408b8e61039e42e42c0856f1d463a94072845b10b61d3c3a887590eba204c2478cf50c9a029c15a8dc7038633cc72a411792261b9438388870e9205340a885d3007a043c489870710fa1b7c46d91c30022032c0378501039e330c210841b1cca490442d84a10ea21d0483380f3022d244e498850523852446477854911e5240636d84ce8233004448c8901041a032c0378913039e046419a8911116a440c9354119823224c2489c1190a0e24c2480c11909fe24c208cc5cd0022244c4c78991125a2474386887f110a20e442787471306275448086650d3213e400889a5133e164c08c896c92030044489891d05ce1c34443883300e601c46c4912d196603ec2a3898b133243bc480498b922613e448e4913841a1c144c5833b116a01141b4891306aa374c404498b802217344c7892d13221c2c442874710fe213c373899f0c96262c34c8983134a164c08c8e289317284c2a384d10e0a1424385887f103e00444c189a50fbe262a4c8c9250c0224624c7c6052385262e2ab899893031b9432186670be5245e38a921c9173108435b45d599964672106c5d50a0208322dac98311a508362ea84f90196073c48b85b511ae0114462870b10fe08343ea88b913021514090818523f2055445d898986aa0d124c0c917115d25fe328910e929b064c0df49178baa032c48b89358a02073a48bc5d5008a26c427c8501024201bc07d81b91cbe245c10688e2922f04b447745d58baa0ebc47588c9824237dc92045d5841a232406581cf118200444a7806f09ee265c0968e8f09961752464c06f00da23242658d77234e2302464c06f00da344446045d5819a032c8fc83728b6b3cdc06685b50c060b7c28280cf0196175427e8957039e12742a388c92385175606685b50c060b7c282804500de230400891c31c0a253c4cb82c3025a3a1a2dac5d50a06255c2a38df30d4616d22eac6f10baa1ccc2a3850312ad17562828615019a033c2ea8692919303ec0228d531c09175632c85030b6b1bc406589570a8e46d4227d11f23f10116022897e841b1bf47f64045841a262c2da89930dca113c3098991122e) (q (ReplayFast.packedGroup 6 0x88c3888cd880931c5c0398bfb06c22efc02485470e2a301c2b08c0518221b140a8866c80931c5c0398bfb06ca269c2b7849f18221c4c6078715180e33e40b58c13019e06cc9308049180a238419f8cc72022135467b41b38cca1a2c606904d1d52087a0b5c71700e62fec1b08bbf18221c4c60786c31be649443328c0d043e219c2298b3e82bf04b466141519062206451c40fb801a1c5438b8c0700e62fec3898c0f01f6304c08bc6f10b0e259490a40fb801a1c5c0398bfb0e26303c38a8c0712ca045c33f865701f61b4431b84352429045e0a881171ff603ee35e87170e0e2214424807317f61c4c60780fb06c22efc36187330cca1a2c6068dd5167d054638b87150a7a301a08bc7170e26279460740fb8e2a1c5c603871b0d7a151c2ab86271811033e35e87070e2e1c4c6078715180e14fc394865918161c6c38c86b90e3a21fc3e988391f620c940f883af09b101ce38b8713181e1c5460386bd00e6304c067853f01f61ca44d1865b18222e2c6a28cf481f71c5c59f81af0e2a1c5c60380cf0a7e01cc60983750e26303c38c8a390746268c9098c1108fe3eea067c717158501ce38b83750e2a301c51c80cf074601cc0e88ccd066a2efc4308c05025a330c2058d7b11c101ce38a8717180e12ac29e8a39019e30241ba8713181e04849208d9d09f625644d18bbf00e6301469089a7093e04b487a8cc6819f1c5c3898c0f0e2a301c29d80cf211e2e2a067c7170e2a301c2c48713181e19fc60886650e3a0af41bc87e70e8e1fe2065c6570d6d01ce378815f236901c634c8c1080db1a2c4bc40458336062a014c55714a5009e1c29292804b003408f91ca8033475409e401187b633f2006c0270a06009c2828011004e003419c80250606255c2a3820d0db603ec01480191232265c45f85491be626647a880450416175c39486cb05110096006802706720044013806d004a13ec4cb406d804e3cdc012800d004e13fc30389b712a21bb42ca85471be60d74332860d123a259c4d9859106390096006835d004e140c07d89570a92151c28280cb004a04842a288c9060a1ca48b888910312476c70a4025804e255c2a380cb004a05ac00888e11331018e2cb85d8804f018c28080630836018c07d806d004e13e445a891d0e16221c41988db024249042a284ab0622386c48f406f83960e22036c0271261018e8e18027804e360c013806300e21ca42a288ea80c705440088027022e253c10c80fb114e033c14c823f05d226a424e8fe1110e20cc4428747002201cc037806d00c619b410f864d091615e42a3846919e206cc0fc800b0456083c8558d2b0fc2363a174c00d00323ac405682010f0108fe10c800d004e08fc86d86170d0a203214cc027061d086601385410e5201c434f91430c3501c63208011004e045c4a786e900e601c449b821913523f8415d88850be62124332823f0cb2269482a8d69134108fe013861a8433004432e8657133e44a44d241519182009e01388a50432054428080fb022e009c11f85450a7a23ca11fc70b10fa20542a484a3207e1514471421982a2134408b80270a0203ec00680cf019601c4037806d11ae2584096853d138a15b42a48d2d1d2e39f411584c91d1a0e1c49041b588fe40ea0a8c0270a8a13e4477414d910e20cc4428747019b19b47ac821e804f009c20d88c9115e14040658027083623240e580cd09f210844d884bf01f6033c0658073005200940a688bf20360c0c36a86d9036a15b4401895908761ac43158150836b01b411f8218819b352401383bb208e033416d8119117d009e14c81b50776140426c802701f6450c174452592020c220dac02709f20a6428080cb083606d40e584d9824226e436d924085d32434484873711bd06d6309800d0e52260c37c80cf019600a401280190cc610ec0da856d06ba1ccc42887d10702177c141862d015a0bf40c241b5801a009425584cf02420d744014027853214040678029004e182c30287290d3e268c35191690b5a13e400c80af001a0ccc17486d5137206d2174c00d019e032c012873306ba0e0c2b684ab0dba200c17e818a85330a6430582e88533106c27c85010602133c08c8301001a0ccc0f88019004e081430984d90532235c46689d121e216d226cc38300190a6606580cf095615b407d800d004a24841ae8e4105322442188c0cb019e12ac2b680fb001a06bc4908911030a0d7490042e98032009c15ac69f0409053600680cd0032009c0a68728847f01cc038806f00da08fc1148ed501c20ba211fcecd1e3e15c478e42199a7a35fc2b88d7c829b0e2413e814d05b50836039806f137d082e06780290cb610ea0fcc07100da07e40a4821883f301c40378e7d0ae239ea0e1c2e504160c520dac90d11be23ec4719129120905461938612829b3524102411786c20032022c00d01960094298918706ba05aa006c045001a08343888151029a360c30289ed058618044ee864b0dc20cec380807300e2045c3f187e710721d1c34d86a10cca17ec2c785b106d225ec2248a5e822f0114006820d0e2205440a68d830c0a27b416180cd05be045c037806d06fa2614090890c82a30834388833b0022011438688890fd205446e5837d06aa06d41b48962836b011400682c3041a1c440a6833b0c0a0da44bb4151801a011438688890fd23d3c08b81b901f6) (ReplayFast.packedGroup 6 0x37cc1b6824b8ada480c339400d801a092a362c00d0e5512de00684b6889700342254623801a188a352c00d0d49058600681608523003414842cd801a0b320eac00d03a9040600681008d87003445046bd801a44d2084c00d02111ae6006909a8d0300346ed467d801a3652339c00d250111460068450859f00341674661801a4852317c00d23e9189e006913088f7003423d45db801a47222ecc00d2379175e0068eba8ba700348d242f3801a0bca2dbc00d11510ede00683b68b6b003449945b1801a1df22d6c00d1c9516560068d1c8b1300343b24587801a1b8a2a7c00d0a9d0b4e00682d28a5300347f74469801a3fca06bc00d01ad00de0068036886b00347ec42478cfe091c21a44538cfe16bc12386d90da241d41a981350e6510d6067873287b700342ab868906da44da1d4c48b0c960b0c350886d106615e21d3d1f906d20cea1cac5a91f710e1e3888e92867f0cec8fc43258a921842188ce4315a90c3e3738f8a85f322642d182e9a02217ea14cc53f13450a26006855711ba341c24a921484d70d5456a42698cfe1ccc36986d10dfa14ac6a8879c84cb1bec408423f801a1bf41b89136809319fc08b80490da61bf43ce8d511dc508661908e30841b00341f792148223155c08b897d0cfe30340888c0e841707843ce41f98db20bbc81e879c83df25f439986fd17b107a63298645174906d62d1921082a305443c2415f9a0a07d415b815184d6210207dc2a503de03ec83740cfa0ea033c3ce41258cae168c33e924f1ff210e401a8e1e81f71b4c1d48523111d01ce7fc832680e30d5c1aa8b94809314ec2ab86d70da214a43178116805301cc0da812500e21c4c0398029009203ec3448aee80e31c4c63f871314b201cc255853d0052133c1d7807100921af438c86c3104207c42db883d110a1c1c644850309f63e141b688ab02a231945ed814103a2057a092c0730a7a27940248073095614f401484cf07860e741a585570ac214243788124836b005c02441b382ce1b7207dc049001a12ac29e84cf217e48341e08ef505f200dc36e81691c1500a60398049002e01cc0148503024213ec024836d0de242fc25582ed0dba047403881d100921c4c09e816714b231940a88cc3025a0da45ed402980e612ac02480fb22aa00a43898aee805301cc29e89a3005103ee07d850882cf003413441518ce631e2092c2ed073d03ee0398049002e003466081670a7a15846cd86fb217e12ac176913512960da4838402980e200a40928c450e2200a40388125188a1bc40248369179a03ec176836d00e60c148388a49036633140968c36824b1c14038802900920da45e680fb05da01cc36386bd169a1c1c43e87cb062a081c1078c3f0df20492014c0fb00920bb403981b502a200a43828618836b00a438286f90c3105ae32c8958805303ec024836b06d201c401486d10df21bc43968223190a2f7c6458b630b5e083c16182e119a900a607d804905da0da403986c70d7a1c740148bdf19162d8c16183790fca1f3c18a8207041e3214092c68b0b461b746b2861b0962254a014c0fb00920bb40398029024a05462d1812989561b72092cb6100920da45ee80fb0d8e1af4641820f062a1f3c3f28f4f02a22e9a014c07301f601241b486c70d7a1c740928a3114220b0c1bc87e50fce1f3c3a3831504ca083c014806d14ad0496039804905da0da438c871d02520b0c1bc87e50fce1f3c3a3816b024a2f5476c8588824b01cc36386bd062a0c5c43a820f024a06cc62f8c630aae49420d9c4b10ac2498427a86dd0d1a0e9a0b5c71d05860de43f3874704c90546039865b12b104a6006807300920e641768129055e0af459483950f7e07fc0fd816922b212da094c04906d22ccc363871d06f21f943f387cf0e8e21d41328b5709fa2d6a07dc04906d201cc03887130d8e1c746208bdb190e03ec9308c6516be0b0c1bc87e50f9e21d452c41178aae1cca07dc713190e01c462086650e261c6438e8b5f058607a2039c7150e2631c40398c730cae3ac457340738e2a01c461c8117025237cc03987150e2631c407d804880e71c5434a807318d601c461c87190e3a0de43f387471de61a82094c695022e1c540398c6b00e230e43898c7100921af463a8707110a1d1c09485af173a3bcc7eb41178e2a01c461c871318e20124332868b0cfe31bc639836902d501ce38a871318e205443788c75022e199433f807318e5045e024836b001a045c38a871318e201240a886d10b5e2e740388c390de231d40d98c7305ae1a020d9c6bd0e3a1d120a8c7150e2631c4024836b02a21574447416b97a62d6438c86c30586218c6ea4151801a045e38a899b00920db406b40fb857a2e7432d82470b5e18ec067c5a9057101ce35e871500e230e438c85f305862d62038c35d0093003438b807317f61c5460380491812155c07d81af242601c41b283630a761ccc369909b0a5101c635e87170e2a301c0248c0901f606bc0678c130e0e22143a3921308fe1c4c607871900e1033e006871700e62fec38a8c070e26045c60740718cca19fc03840498e2e259438a8c070e26303c0398bfb0092033c60981510df230341b08bbf0d8e1af4383887d0f962cfc107831482a3003432b867f0e361af42c3873306ca151c16981b50d6d033e38b807317f601241b08bbf0c062cfc6068363041e)))) (q (q (ReplayFast.packedGroup 6 0x48f432891d0822305346588aea8093044402490e715e507be29e852e822301245798111009207bc57941e995da2abc5778ae513f22a040e6c42d025a083c73c404980920d741358651039a0a240a68029061e07a4374878715862b9c18d89ad221d0736024836103990c3e024814d03d220620e6c14d061e0a240f481cd135a2abc14486e9029a07a401489c115d107360a6804924be0a24188814d0d3e14cc024828903d20c3c1358ae9039a1d943658ae4862305340f48aae861f0a240888ac2851309ac0f78289029a01242a0869f135a13dc1b089a3061e0c4440c82e515de2b9c11c84ab0aae3b8c1a5815508520d243ec8ce6862313dc8dd8b9d16fe12ac77181550e0e21fc3ea8344861f1a7c1b091bb1532206457282e50dbe128c0148aef085a164c11c882485132b0c0f7c14d03de0122135c049029a09ac0f48aea84d7053457581ef8a821a7c14481c702421f8c0c284af23ed01260f7804914b9096e23c83c8847f19440a6864112b2277c32a8647174231fc22986fb048d07be0f7823f029a01242a089a314b213dc52886e70d3e289c88e8a10847f012452a41ef80920732038c071196209aa0e6c14d03d227e2089c42d039903ee8928820809303ec391804902262bcc56a8dd315d1044e024811183d20532024c4f701f614cc0a6869f02222bcc5758ae515321c2c43f87d5109e012455789a315de44a45404049829a14cc34f83690dfa2a645758723029a2b0c0248aef047218946738665022e2b9c289834682230534299869f09ee1c8c09090d3047e439c12d871b03de133c1d78f7502aa0444609878118d1044638f87231fc2044c43f87d5068a303429b86f90222301a0f7c1ef17bd096e869855c83df434c09085330e3e1c6c2678537075e2f4c089825b0aae161c0f7423f89ee1c7c0a68c3d1902318438587bd10fa0f6c2ab87cb181608fc2fa8bd681f703ec0a6802903d22bcc5758ad5104e2ba4188830f155e3f843748eb7110e443c54c88331faa1a7c2ba854712fa2bb470b81f109922082188c65115d50c3e014894506d23f520f4c5450242268c34f90e70fce142425484cf232e47dc7ba40fb88920c3427b8541029a00a434f80fb15e62bac1888a99237618a207dc14d0a821a7c186812113461c6c187924103d23dd40aa90e709ee0c3403880fb0f020e9a07dc029238231a2024c67f0cae012439980cf81f6033a187c14d079a13dc90d830e889305342a0869f09ee00a42248af315d62b941888a990dce18a2224c14d0a821a7c27b90d3134637ac8738071089215762ae823e889300a48e08bde874f00a4609870918090c3e0148c3d190231841878ba0833704b44af414d889205341d3882b061a13ec7188503033627e4572812d15d20ce424f848b1d291d9637786e100521524251903f102e207c42c84571fa626b42c9859108522bbc3b28aec90570e9c0cd881986c22aba0a6c14d0893066c578414d874e0d740cd8af3074e0d8455786e913f21c1c43e87cb1586112457488190df2053240cc19b15e61ba4576923b150111261b08aaf15860b94374870710fa1f2c27b887515c90ea625486bc874f066c56a83a70a06066c40c8af115d2209c1d48a80874f066c57988190e1a221c4198af110560e9c57488270af10e9e579870d110a1d1c57886e1005213dc57286e7074e35cc1b4833b107a2a6480d8fd703e21124763483d8a822bc432587290cb62bbc278c4f11fcd0e9e57984f715ca1b9c2a0870d110a1d1c43f884f0c9623b4188872905da005432d83a715de12fc08e85931c5224a457688318df21b0c36e482b8c36066c40c86e10a0609ac0148af115d2209c32589709033066c575481195d227e43be8ae4901306b478683728f0f14e457445e9899e149425784ad03fe07ec01b42658ac20992135cfd504d62fea2c6c58d237246d22efc5e90bbe14721d1c0d30391066e1d1835d03351dc66e18e6f04c23a020cdc12103350e0e3b8804d809a11142218de2809b3e742268de4802300440268443089a34020cdc61b074615140c484ab095e066c8fb818483370e8c30d8189097a0e0c46441898a8a1ca492081890316016c05c89c2831349048cb85451dca20440c487870336159433047878de237cc3308f490d1a1a4440490410f0d2046394917107060c2a022c045031120261a591f68fcf04842a285091ade498423b8d128fc74824043924087470e8c805861a8fc31c448fc47d3824247e23dec02919022e846308c6d06b21b9c8754741973e2dfc5cd877d144d0e8e30d85450242367427d87290c82140c3a086e10dc6151c8c489b5099e0ebc1d180290f7a310c7848c3a8f7b0554014879b0a723c2448381b914b51e6e6048a5317aa317c3c0c345204e17d21d1c0710cb60e8c1aa8c431876310433690af12d90e8e6088a39181e30241d1896d215e15e2371c6f10dc646d23a0cc0b187a31dc3a08bd718c229543bec1b91e5e17d23b2c65b11311d1629a92488e83302c1aa8c3c8e5708e48b6407180e22fec1ac8b8a8e37048438d47198dae1b6c45146e3834a3c922aed0d30aba155c2af86e306de035a371c1210dc61c6438dc6db21bd1c662a284cf0b02021c24046e38242151419d91af060a390470a818882db05b414e823b10411b2e2b486608d8f19946ea46738de20dac33f89e908a6) (ReplayFast.packedGroup 6 0xcec45388bb119a15340c38a7f118222fc4fb8ad500fe1c1419d83e901f6406c8298add011e24aa466c60b114d232e3898a9f0c930d6432491110a6635222a6c95b04021534463d0470ce719cc18148c58772176a2eecaa31536165c10783cf0bb90a1676682af044e0a141518ed491831c1428448bf9c661c4c32389449177229c45bc5451a9122d638288ad86761cfa453c8a7115a22d4374870711121fa456d8aa11e9e2a2245ac65f13be229c4568adb0e0a0cec44791931596113e32f844e915b1c1419d8cb11153464409089bb1191229e45385011fc221fc41c917f0091229e3898645115a229c454870506761ba487881f120360fa48889267115f3f8444487e910fa1f2c374919313c20de41139270915b22a445386e90e0e21fc41c8785152e07d453f48a9914e1ba4382833b0e0e21fc41c878503e246bc181901b05de453c3b348a78dd21c1419d870710fe20e43c281f1232122961aa8aaa91470d64549487590ea2ab2403cae103722c4a3e0c915059a030436c80148efb0d543be47818dca1f022ecc5d90dc7434c371473fa1a61e0216ec29f05b90d36019873e86530d34403429586520a5218ec6ed0639228636f924484630194118436787ee0d9a10ec71304390ffe37083fe9127196c93240938ca2024a0b0c05302c10a464ad8290859b256c16640638dd6018a313c627023d22464178645111f2b6c50081b9161921d655a81b913e521b67449219027d0f6e5528357159d03ee1f482ed07321c844eb858f0b4a166c2d381e901f60f6a430c35906aa288a404c35515561ba443041eb93ee0d544fa41e786aa2b245558ac513ea3dc443581e7101207aa2ecd0d30bb1218e56f835915492186383887f107245fa415c355159d10ee37f86d91056176a1a4c3310876034c4e5834890bf1b6c09d8ee290a739b44a2430f8df20c3a428c0151fd513161de83b5122a1d942e984c50b6d212e34886609083131436e483d818a073c01140bb81762322187c6c3061d20ae1f285fa904f12ac2ab884b1dc518963128a7c904b2b2c1ab8aa090332064565481b95a20d5c553481986aa2b6a371c12109b2490410186e2902f2af45908aa715c232fc568481188de11c44bc4809821e0b9a248c4910cc11f9e37386e917d11f8e3238c9c8fb31c5c3898b48868f0d1c2b091b48f7b443c385c6e50e150f6e1ed8ada8f372a8c1ab8acc8f0f04ec0d289cb06091e0609088c9060a1d961de83b50bb51d361a384b1230a3b5a08fc3030616047c2ed4025804a176c18247418a722ad238dc53916211c2e37386e917c91c2629b8539192d158e29d85628927124c14245638da2158a371c1fd08691a0629b8b088ce70ee417781e88ca714dc58144b5896a14a2314c7170e2630c2312c35714f117e611c88f48b631b142c3c5410a1112962e084a48aeb1c5c3898b8e8ac71b5c2ab881b022d157602c805d031514be1a08cdb24c10d062b083408a2703fc819450f96f22cb226bc1e9099d04be7d7812e894b12f436e44939b9e0a1a229c82715aa2a648228a80889314a42cf847a87b70d6455043d3806a008410243a7895213d21a4c8e108ea0cc21a3c4b10ac50d1601a824c842324ec1088204866312ac29e8311900603fc297430f886a1b72174c4d70db90b4e25f86dc84d7124c06b424b804216c2123c2eb064243dc09e423f94521a020f4c12303d1044638b811083d3047401b418981fa0cc20aac2f523d50536322885282230d5c712407185d2143a024c07106c201c41ae8189029a01c492f815500921bc419c84fb1c620d943ff81e920be04442fc85d105a60c2c05480b1094a0f4c11a8d4b142204b45ab42359a962cca088c189029a0124038833903d205543ff860309f638c47a6811083d307e446589a28313053403880490d3e0ce4449913a82ab439c03880490672048446484bd031101c60388369029a01c402481550a06439c29e869f0de20bb42e8823f06121e1c2528aeb0dc22b54540802915d21c944fc4155809213ec0aa807100921bc40a682ed06da09ac873816d03d240cc7c484bf104107a632b867282ab012427d815482bf392480f415580e20db402486f1029a01c41b586030446091c7a68cb1028204460f48ae680e3053402486f100e2055425583110222174419a82eb09f61f5c301811d027a0aaa0aac049029a01c413582350222367427d860302aa2b545618a8115322bbc0af8aec82ab1bc433f865713d237cc1b8836f049501c611a811100921bc40a6834509560c4443085d10282180c6848071187e2d345e69181172a083c0fa8e6880e3053402486f104d60d141888111046a21842e8834900e20c3c32883490a7a00a409084d91e2a0ebc0aa879b068e1d0429c81f5202d0d260a08bfb18122efc59f8b8b147230140fa81b9025a073c72c4345809209ac11a8111029a01c41a2834909f601221a4c30f0a8a048440486e2868f2ccc508877d16ad0d16370802917f6302459f8b8b180e194c15b85351fe1033e33f8657019d08d6088814d00e2012461e8c0b17422d7411a8bd71b3a2baa11ac2b706f21d343f2823504721f3c63f923d241631f2135c503009104460a6804904d60442188c567034a2382187cad510222aba144c56d236909ae658869f0a662b0c13584c91f0909ae03886030dc200a45768a81155e)) (q (ReplayFast.packedGroup 6 0x4ac19c854d0c2a0df41b189fb0bba189c324c693204a3f7a313cfab079e280a2fccf6b153608e456243879d22394c74c83cf0d261cc47a489cf08e23a5c1c38e950a2e123464b45f78db20eb22eec667140504ae57e833904f60d84503812b0bba04b455e45dd867214641b0886d06ba348c74a807f07ee24bc74885790bce17bc1b2878703dd04ae19c836110da0d742a6861506fa417c09541ef8de237cc6b2901108f21c640f7856c8af31b642d285a7090b07a4182412b825604b47408e91079e1212095cbc917ea04ac5c2454d9ab63bf46f94485985a2ed2085c12d16d501ee2e68d231d02394c74a8e9700f601fc24283f7032e042c74885ef1ce9152e15d81f502a10c765ab8c0517a20c74631451b94ae28c4508831d147109ee028827a8a33204424e44f1a2a20fcc6bb431d8b2e199c18e42f788a60bda22ac1fb0605114e2828b22889f1cc419343918b8e19ca17bc2f707222c8a215c5c50b8616ec181901b06160bbc12981231b9a1dc21d9c37d0c350e465908aef0a062c442818339091a2a34502807f015210946be437da08e132c08743479d323a5434b8e86862f01fc83c42f785ee316a10fc455043d0bde282850318b2127c6208c51091a20bc0e885f6858314dc54e42918a6e2b1a0f3c68703cd0a1615b8150847b2294556422d8916193410f85790cda1a847c38293032641ca104cf0f1aa9079e37d834683870d34225917b0d1212dc1d580368363483429283c10ba5057685f882282a71be442f86dc826707ec2e9410f8522256c10087c110ae48341e085da81ef0bdc122807986a649cc14e407784020eec3e0406980ee01a455d807700d21c3443f88390e0a0cec0db8bf10ca202ea034c0770dd21c1c44487e900d2293450e80791e9e28aa03cc07700d2293450e87050676281412b88d10dd21c1c44487e910fa1f2c43f881f0faa1f4c522835505ca26248c989e111ea070c18b83791e72082411e80f705821ed43db854b213242143cb813302b606fc2158fd280d31ba438388890fd201dc03c806910c6043c0ae414f80ba23da087c379151a0adc552406980f21ba438388890fd201dc0ae8069151a043c415837905862c82087c07700f20574034865f13be20bc8c98ace80d31c1419d807700f205748fc810f2036080482980fb029e1ba438388890fd2221c3a48705105e074403481531daa08ac1be415d80f201dc56f40fb8cbe447a03cc705067601e40f940bb8176464203bc07702ba08b407d88a3050a06c40f3428581f61c3444487e900ee0574116828514f60e44822818710e90e4603b815d045a2a4a142ca7b1526276c55b40fb81f608b60ae870503ef0cec0f9c1b71151079e38688890fd22ce459382bd06f10576382833b0a9a057403c80770e0a0cec0f38a7b03621c8445284f1156d079e32f815d0e1a22243f4807900ee1c1419d89df03a221d422788a506fe191c53d8ab71a2e0a120d8c70d11121fa44408abc82bb01e407dc077155901e6382833b036e1c1419d8cb10e0a192203bc1f300ee07dc4fb86e90e0e22243f489ef1e9e27c203bc1f300ee03ec116839103ee0b8432186e90e0e22243f488850e8e2124382833b076615040ae82c320aa1a6c0d886650cd601e427b8f4f153625e409681e682bb057408c901a87671c1419d82e10c861ba438388890fd222143a3884910fe1f540e883b30586415434d81b11dbe19ac03c81b90b36180454f88c1197e275c176886a87671ba438388890fd249c467a8a78872308b40f9807703ee0e442808a7f152e2b54244873c87231ba438388890fd222144248a7f20aa0e442298a9715b2123439e43918c022b72116c391045a07cc07d81f70dd21c1c44287af10fe1f54382833b0a022a3c5788aa7102e01fc15b8fa320350e4611681f703e603ec4038fdb0a3509b62cd89d6845b07cc07d8ae083ef01dc382833b0e0a153203cc61904da0fc4213840f083635ac7bf8f7d00f214620d8c1b106f907ce03b8705067606da0f3cd0f1d0d06de46490d30772189a0aeca7d0bf229e203bc07701f6053e38281278a02186a03bc6e90e0e21fc41c87050676177403b89f7024e1e14500412783e2406c0f588af13e901de382833b01f6177403481d1024e053c447861b0c26109c210840f08360fc42e68d3d1dda3ba4773807702ba0e343f987ef0765053e382833b0dd21c1c43f88390f0a07c480d896d075e01a444487e910fa20540a782c3036e22bc435837e836f079c40484f90091053e7ee88af15a1049e07d85dd0dd21c1c4438833024e3154626888f0af1049e382833b01f6177403486e90e0e191443f88390f0a2b840fb81f3109e21544b6859303e21ba4383888710661d24442874710fe1c4c38286df15b246bc181810f05c621cc1c8821f091615e433586690d4206dc093822d029d01a60e892710c36184c21384210836103c2e68d3d1dda3b9c774806922360572324c73f0c35177638280fb116a186a07dc7050676229c45d88cd01f622fc38986490dd21c1c382854d119622144248a990bfa2a8c2ee85970d8e44b2465c7130c9229e245fc8bb03a203ec46687050676229c2a686e90e0e22243f4871308a622fc46588cf0c9227c2467c07f03721ba438388890fd2464c8228d3d152a430c80d48bf8dd21c1c44487e924e23b0453c40fb8e0a) (q (ReplayFast.packedGroup 6 0x23240c58317017244e21d0c01f024214242a282d307421b8c0d885c922710e86026861a868f322c2458c7a809b007c1a383a1067206dc1a3801f0742151419c804d23210e8600f85090a8a04849048d4900b60f0c1cd85451a920e841e69120874315146a481212412016c1e183a11be228a471589b90daa018c4ef438388f225e21a3c01f068e0e0c00f850921a6048426c81c70bd248242ae80ae87070ce446443478a8a007a10cc2190219013634f9120803f01341698339003e0c041a381fd0b8e080c2d84347809a007c17d834705a60ce41c183ed0d3e007c890838287db018430b84c1232e16da1c1c04d003e0c0419c8617068e0e0c26786d30a121ca4351927b210e1c621c8c3db21e220921c1c04d0672161a055c43f0721007e00f804d068e0ce428484cb097a02ac18486d50db245941c1927b0e750e0e35183270c2d08d63548e2b0bf5007e1a38383006a013400f823506720bbc21f83ed0c2d042e510810b167510fe32e85a10b950e0e02683390a12013419c82d3068e0e4430b891507050e4632e85cb0db2167c1c84347809a10fc19c834703fa186a21fc04d06720d1c00f8619006a08d417783ed897e3b0a1dcca5b0916294a1a3c04d068e0b4c19c861b0782171c1dc81e904690e0e2a083830a490e460f48308868f0d1c48a804d05a60ce430d8619196e1c9c0d8838382460bf41874347809a0ce430d82230a11013613d804c82e30c5c051839d09090466243848914d901360268119061605c4108c4c9134505c608c804d061605c430d8053072211720b8c30b02460c0c17786d90daa1b6c80d893b0b72132c264845d211e1ca430a854d090a05c480885e720de18fa0b8c6d90db60eb43158d8a82330464026865713be142402681190cae277c28c860902e20f4c32b895913461c3c25d84c923f20c1436c86cf054e48c46fe843882e319fc4064119823201340b885c70c36185410882db898e423a0b8c04d02e2186c32c85d2841b0a8c1fe896a82e3013408c820d0422185432c87290a82066c1f6849f20a621b4264800504be05c42458ae88423414c2d185ff0a060f4c0cd868b0ec1083608c804d0cb6080430d86150b461bcc829868b00e10466026811905d6186c30c81611ba104661758df10dee132425f86dd2026423c2ce821080c71a8c93e404d80c604642a0872905b60e242c0804d06061b54802404d823224ec031804d0a9a140c106861885b7018c2a087290d620b6a194c43d07050b6e026836305b5061e2dd8d548233013408c80630a82061c6a48328830f0464031804d0a82177417f811d087e15341a3818700910d1e1a384bf0a0615046a4842b0c2e17ac12f431d9a4a0c7428d443f9be2132c08c80630a8235240318119009a37c41d983d306b60d2421f8383068f11541a3454d87320022075c23901d5046603185410232120a1d9d0b5219d018e1d9830b09960ecc031830b0a12132430186091ee6153412f80488a371e8469343b38766142228cc6af0d6a3f0c28c83888767018c301804d0c120f4c1f58063009a18241d980490c120ca412f43b38d6a146c4e1432980c2132c059404d809a0ca42f78503076517be026832900c71424382837500c60bda242c5db09090136026865f2276277c81645dd9bee133a2e9c9df0a110136100922d00920dd402682f68b87482c4b586168a6323dc29845bb9e7e0fdc7a1454ba022179c35d45318c7218ec051816686531e8c19483028a5b17f477e451ba04a125a28ccff7039513c6218853088ab1acc65c442b80ba404c36e86a50b3e0812130cf051bae0984798438787b6214a1a3c58b07110d0e064884b12f211e41934001807a00ec000431d87f20fd4751431780be018418542d386660e641a142238a820462026c063009904de1f783e6809b013430c861b0a1202ac2cd85410e52171429282fd0df218b2055c541231d0136284804d0a821ca430c861b0b8a16ec2c5830307121b6c36a81371df60c9a026c5090a8209ec39486190c36450c2e185c504be0c0c80d830b2022179c17782530246088c055804c859f29dc64a8bbd17f204b43b8425f8cee13c48cd8d7c846b0ccc2e988210685088e7da8fad0c423d9a0cdc0d50469018e28180630a060ce41ae8361009221b41be85ff06c6088c0b882350d26066c18e4235a04a3c020cdc36106ba0ce402485ff10da0d8c11181710a3609ec1be8df303360e14688852d0992199c3948bd9174604b4215419b871240948019009068e256409685c5046905c66418a5b17ba319c7d28b6082570bb403dd1f90af20b4a031c33906ba0d8403183650f0e1ffc03d819b11e2212a03dc33900c617fc28c817104f604ac1b0886d06ba0d8c1b287870ffe066c332873111c2097c03d923f0652115203dc3390a320d8403d812d11ca1a4419c82cf0b120a0c0fd81ff086a179417f84890009097e82f807b025a07bc55b8a930a9629ea0f7cbc316fa49a412f419b9be607bc937857880c705c419c827b02560d84436835d0a9a18541be83630f0e417c0318afb0cce19242fc4063a0be066c3338063079e0e1c4228d79025a213c03f8b27065a2cba0cdc3171572066c5514317978a0c5c5a34171867209ec095835d0bba14641fd848d1afa001425f811d0992132c7cf83f51f4e40442f085e70bde05c41b281ee8bbb) (ReplayFast.packedGroup 6 0x14822dbc84d102a14345e58f7118310e466f58e6d0e160e443de410d8b0e0c1419d8bb9009a140418481f1021a0f0411a83c11cda01340c5845307732c6c2c98332821b0c1419d85871c622ee4026850106120c7429985ef070e2aa459285b7021a0aec548410d83fa080c21a810d077117be1b2816e87730eec0fe8203086a14a42288427081e0eb421e8f17204a0ee21c3ce6d0e1603743858e6d0f7a0e1c3cd86670bdd161e1848305067617742fb8587087d17de2fb8612878338fc1e08e38846b02ac11a45f786120c1419d85dd02c2167474d896a8bdf1c1c44287470be61a642f582bb09162a7a2f5c6250f7a1c5438b8b428bbb0d8c775431d83fa080c36283bb0a11082e21f831d0da2082a2ebc51515c5131685f82e7098a14222eac7150e2e28f22aec9d90c8a32a21ffc74b07fd10ce2198b988a77417c152843886af28241ab84f1100d14ae8d88692887319fc21c41578aae14ec0ab852b0da615722e4c7150e2e2ff22c6c63d0c6e1a3c775433186921eec198455d8a76155c2ae858c8b83365c3a6435786ae45da2ddc40b236916de53b8a7314c229945378a75094615241ee45b1a2ca0b9a1a7c5d7069d16861ea8aff162a36145854433970e10cc5d745878da21e722b2cabf15fe2b4c3be8b148abb1604445455392b61142089cc991922329c0898c9e8a9b1c5c3898c3283b73bc45dd81db0f1e2eba1d0c3d50741146e1738519883614221e5c3cb18ad14561aa8ad289e33ab455443ed986a29dc62e8bf9192a1df465143cb87da327a0d2c1a502dd00d681e82a506e600d41e5422585da20843df8179044913064498057044910e67898732877326147068d3b028e397208cc11907710afe1608944807f00fc15f42a787523c62069c6db0daa0a9c1ce885f0872075c06991b489132514329871b09121c2218ec6570cfe0c7421f86b70da247fc3ce431d887e0e5c18e44b5857210e40698514847f08fc0f444b383722a7a141c2831289122637290f088ab0f1c0364311895614f4090831084cb14f427c826482af272c0ab91b92425113e38a8717158d033e33f86fb1016033a21fc67f019f033c399443b85ca164481c4433972628bc3be8ba887db29c45f98c2b0efa32421eac1b916290a76731829d049f034412792728783385c38443a199ea0af42ea43778eca1492008c3770022051c1ea435786ae0e821d4c3c111890e9e057804486fb34f41be8ee686af0d5c1ac8c0287432e4c1aa8b9887131b6c2fb431d8da20c721a3c489068d0e0622e86590c5e0a9a1bec3f51dd10cce3708d90863b195c3b78636838f19843c3856509e102f62d480350cc2071c34684330179071e1ae8661207a071a11fc4370661071e3468433038d08d6385823f0e0e08d443f871d0e2a1c5c7d88c1c847f08fc06e428b8e2a1c5c61142838e2a1c5c60e423f8e2a1c5c61042358e0e443c43f8839104a3b6c3cd41c78b5218fa08fc3e10b461dca055c64d0ca219545d9406f8f7a206c1ed8d430f35018e141828b0cb640aa026c06f00c6013405581c7036e047a0e3c9550d95047e02684fb0c35009608f81fb03fe0092055c0ab00de018c0db40ab80de018c454406f815601ba0c5c9c915a504ee1c8910e80df013427d81c70c32013403781c705d604ea037c04d09f601ba06ec87b1036443a037c1c70c32018c03787fd038e0374182830b009a186c08782031f8a3d4421d40dd80de01340e380dd05fe04ee136861a81bb018c30d8303024601343fe837d1f8a176c17880dd074101be031806f204a0e22037c1c700c601bc185813b0402186a09dc54d0c32018c18282f10616013430d82030a52414c1d0914b071101be031806f03160bfc17781c7009a07a430c86d90daa12a41f284cb0c3612cc22e843d089e04ec470418b823a048c031804d060608d4100818b00df0314037423580c60c0c08e804d0952153437d842a838f0d840e341a7862e069a0e3c1c7009a0b542a686ca838f018c816838880c708d411f82d3009a071c11f85d900c50a1e32d8eb0847f0ce430d804d05a61b2a11ac063009a12a488041c785f617040e340638702018a0e3cd8d1f7212d2031c04d09ee018a0a2c1450639018e03181c70b7e0bec78c804c828b08d42a981450751071e02683390c2e1bfc03182fb05a6071c8cb823e838f013425480630672186c30b86ff038e0c0417d84cf0e4e275c2f285e10d6e0a1c00e90cb238e0e9a143c4a9099e1c9c30b86ff20260814056828706ba47ba0e3c06305f6013425481c70b3a363211ac147046a0cca1d4c9bd1a310dde7238e3d1c750cce70883f51c2508d60a581491c020fd470141c780c6013417d81b10672185a0d8c5a313ad018e03180ab89ee0132031c0ab05a6018c084c1090361018e19c81c70c360134055833906660c241778e2b098e1ca436c86d500c61a8c2718732838f0ce405583090db6133c393833305e2432c17786d90daa013430b861b046a1adc2f381c6846b0ddc11a43a18daa10ec1f281c78e620e9a0c5c3a90c2d05c634f861a81570ce40918915009a12a417e82d30d7a186430b8d49099a02aa026c01f03160ce40268545024223248c881b70fa612f48cb8a290e1e05c43949171008a0d2c19c8121060a232418b90d3034e1b640db844f0c29062e00f83a10a12071c2a190b10242))))) (q (q (q (ReplayFast.packedGroup 6 0x205454289ef1ee22a0a105c70b0e0e21fc43e88390f96082c17289ff20c60c6457b420b985207c4264830882af196c4ef825702ae2ad40fcc23d15661c5429a889b0f79055e385861d02ae076638581bb0e0e21fc36f81d90e2e0b940fc853504162b5c56e84a32139082e38b835512fd07e63c08b0483b306ec563870b0e0e21f440a81c7958a3dc44fa41bb8e161c1c43e87cb159248f45874157827e29f40a8ca850a6a1c5c383887d11121f2c3f48a7f06aa23d48c989e106f2457c0ec81bb0f8904fe36f8b6d168a2d945b9904d0e2a128c21d40ab803600d432d89df01562ada084c67f01d70d8c1b2826b101902ae386887d102a2c345818af91ee2280201ac0770402007c19d8035060501be0378beb0dd62fda037c6ed0dde324a00dc01b015604fc037815101d5037617e81c7069102ae055810901ba01bc1c840ab803601bc07580ab027e0546004804d05e21b5436d85d10a7a1d942928431100504fe0758009009a01bc00d810d85de1b542e8853d047e0dda055c0ab00de37ac38581090a1a1c1c43e881507b618dc2f540ab8212006c0fc806f01560a4411a828303ea1c3443e88150bd5042631380eb80de03740348b1b15c62a4455484f1056e07d40a88ad281bb006c03781f90c25034e2808048817b0184926406f80de04fc05e80d3009a182c591821f152101be069801b009a002430582f105de0edc03782ff017a04fc5dc82e701d502f6037801b01a6002417880bd0a5101be09f801b05e2034c02682ef00120edc36c85cb0c82082c129860b0db6042474482fd23ae07a42078425075a10a40378a91009a114c167810d0bf101be38580dd0aea01bc43d871b1a86391206ec2690fb2037438d8d43151504fe31380d38036034c0ab813f00d2084432e82f10daa2564305890f1bba14a41d483890a5a356c399413f803607e436c865902ae0bc4177858d0cfa18640298529086e034c10182ff05f60fa436281d1027e109c2998d1114121754170870b128a092432a831082af034c00d820b00d21b640ab821180d22a4410f84f084170bc417786d90daa1b6c0fc845d07020efc30c40d380360bc406982ff042201a448785290337150490640d380361b64069806901ce055e487865d0752172a069c6d90cb2034c22e40e78a02186201ac0530752117200dc0e7006a0c0c026801b00ba066c30583d302ae177410281e50f3a0d24105421f8b0e087a134c6250fb2443a0cdc613006a055c073819b0936006c18185dd023a0ecc02e8009009a07f41dd8435085609a419485c512b103ae0758723070d09a6396896a8493193432a8b2c806b055c01a856482170744938810b1cbd00d600d80e702ae00d41f685f3217e14f4091811d07d201a4385867f0cae09a411f81670f3a142429885470ace092413586b7055e10cc1bf8e33221e1c5c6688b3d180207d45c4437f8e160fa4383887f111220e43f4837f24e2223c8848d05096627c2219c71f08661944626888f0c223122219c3e90e0e22243f4837f0ca2223a1f6c61305c2172403483578a9a32941f6843315c638fc1ab82bd19c1172685f823f03fa11741dd861889e301a45914035806a13c22b2cae30aca2822278c6130036132407389e505a5055e0ab83c18a02185a0abc62702ad0c46383887d0f960c44326910f0c421722188cb91176a48f45c2415781ce006c10881570cba09bc0348ae315222aa46ee8b23056e0f04902831104722b4a188c3111ec90f067c08311885a2c2a0abc2d30a02055a169c2e100d215345718b2515220b0c6708b0b0a6e13c2108c65913bd039e00d80e70c560f0419d82d3042218a41888431869210c433046378e0e21fc41c81f51a0a1e1458e46298cae2562108c62904220e465548b1b152207d41c8450d9bd61432314c70b09921ca44d1864107221c1c43e88150a1a0f6c2fbc1f50bd72a7c4f88a9d1526165e7b88a9a87b739b441283da8a1b1c1c43f884f1cda189453c83db0a1a3934887450d96ea2d142868b6c87b738e44a243c181ce184a11ac0ab078208d2141c0ab104a38e41414291871617aa073c01b06020cec026862b0c160eec22e8bb901ce114c10f8a90821b04345c38bb70bee2eba086c10d185e324c5fb8ca1047204b42458e84843f2c9458f85970cce04345c3821f175d043615d86670d362194433884f108e0cb482a8bca81cf1c2c148881b0f360f6c31287070cce221408688490e8e4154073848b17050a4614880eb062210a4386887f109e15d44a2887b0e36240c72245758e2e1c4c2ba86290e6e309a075ce6d01d50a4638586df0fb203ac18884290e1a21fc427885901ba1c6c4818a8a81d7251434082c105221c6c07587088c570cec313c501009918861618ce28be719744ac4035806a17be0348ae315522a4415b85ee806b195c33f843f0da21e7401a86368bdf2b4c55f872b16450c165858b230fbe2bfa00dc01b060914c611d8530821b0aec2f9401b803617bc08645f994ee28845398a3514de17de3338597043d17be19d804d08360b9a00dc01b018a3f2c13181c9200e0cec68888b284170f4c0f8820b072116de5908fe71631161e32a864d17790436182833b009a0c240f885010b0e043430583919bd60f041c88aa914122c6c58a8a91164616dc41b87848b6f1f2c2db8bed1936308c64682e50dda) (ReplayFast.packedGroup 6 0x33454840d380e6166c00d80ab8df61a2c22a86bb015617ea066c07300361bec03485a30d1611542fd83e30d7602ae1f2868b1c1101ce00d803589f2186200fc4f70037006c01a801f12fa1a140d6807106e6497c05540718cbe0b441528492803f034c03980cd006a006c00f8071021214542eb80dd03e20bdc58d8ad315fe2afc5048785106e1f2c2fa4109819a00d400f801b00e215742a680d300e604241ba80dd03e238fc1dc82f6821303340398e3f00361be401a80cd00e6034c0388109217e14f42558b231f9222740f883af122a0b9c401812308520cec28486c319920c0c33285db07be0c9a084c01f0795034e03980cd006a006c03880d30a2a0422069c0cd003600d4038807301a5042617b8b25161610b458a880115fd034e00f8b1b0dc215741458ea110f220745858b1515fe15241824073803601cc255856302a501ce06680730c4e175a039c0cd006a042400d8073003e32ac0698b1a821314dc58540d3803600d4039801f0a9a1b84438883b1646164c49c80d281d71a2c084820d1ad101ce37c85a30cb61a2c036889904de148c03940cd806a006c00f80eb00e201a406680dd00e203340f890bf0a7a12ac65a85b703e201c437c8111022e2aec25c8ab0822f07c43748fe91d8e163c1d786dd05fe17a2088cacb156e2be450082e5025a403a06ed0bf09561be426280dd066103360388069196a03ac36f80cd0a661d0471c8b0724d21ba47f085931c5221fc7f48457075e07c4250815d122a013437c85e902461b0c31685db07be0eb41a1843c819b03343f3870710fa205410f8b13140e2c247b88afc819b044437c8117043e3f8408f8885110e1d1c41980cd15ed047e3738707110e20cc43e88150f9622143a3806906ea047c0e382e51e4e17d4116411f8dce1c1c43e88150f9622143a383fb160204b425184db0a8e25e4332869b0bea0c4c613822721e1045e5868b0304222be2088ca8715062a3c1088a8480e31be42d1865b0d1618e4151811100e103ae4ef865b01d5044620785fa821f1a2c2d181168213152c30d407787d2113c4a24035803600d403b8605009901de0848035003617f44be81ad0df20f1c1b980d5053e01dc2b685d10676343c0858d4b0a3618140284077806a006c37c897d0a8206b41b9829f01aa0f1c93685fd0d0a042419d85010e3202445488d4b07a608ec80986a521e600da01ac109006a15340c5801b194a01dc0878375009a180408f8b1b1d422a4455482f70b2607d4199410f80ee00d408482e106760d5a086c49f068e339203bc627024e006c37c882707de00d42cd807712f20f1c30085fb07ce0f240cd82fd05a501de332810915222c945718aa90ff23f1c7a7403580361be403b80348213006c0868069009a181400d8109021a01a402686010df2043c08f813f0cca1ccc1b2856d07c20534094870710fa205408841298dce2ac2088c129022204ea0a6c6e900d204fc332812917620024383887f10fa20e43e5881502760b9418a82070bf6163c36c85a70b4a16cc0f490d6827704a45d892691cda17dc09d413f825204fc0a681110dce2f8c3f38be117022f9c85b853504720872088c70710fe0444549911d160d04460888a92829b2f240f78bc6827f1ba4094870710fe21f440a813f0dd205340a88535160e447454e4151822227c42cb8a9c829b213c37486df029a2c1c2c9911d22d6115c2888baa829b044454f413fa4d21ba47368bb1027607d45628a23153e3dc45c6412997620f6a08fc66312b1043e53d801b02120434034804d0c022ec431287d907164442086c01b02121be401ac5a30d163abc01a810f009a1ccc1b2810d0ada045e1f084750ab23592086c10d0251043e00d86f9021e14ec905410f80361a2c37c85a308aa17ec01a840f0c35042603b80eb8c4e01a203bc6f90d1601b42af80350c4e0dcc03b8605054a170a03bc06d0abe1be434581170b4611541b9861b0bf60a941ef811e806b196435d81b50c02404200dc01b00ee1a7c29e8035003e08d458d406f844233fc28f40358036007c01a80690e16098c31382a900ee197c18d82d523c238c4055866501d60424037810f1576053435f410f8e0e2214424814d0be22c72037c70b156e0b94383887d0f9601ba084ca890e0e22140a68a8c81d72b2c53e8aab01d63f84442887d029a205460f8c171ee22912075cc1b184e28fc61281cd182901de00d8613003f256c08780770402007c19d88c6815703ac026406f962e2be42908a00806b006c0378035009a098c084861280df01bc177801b0cb602ac85f823f0b6102ae03782e3003600d4055828b15a62c6c1058abe8157006c01a865b13be187412b80ab027e06ec0a881d903f10546385815114f506ee0fc81d914f904fe09f81bb156904fe385813f166901be00d865b12b201ba0abc015060607ec242406f803600d432d89df02ae0a2c0378b1b15a62c5455f86e116160b9457f8b1f1412128c2c887ed1ee108d65698abf05160b94105cb0b15222bfc58f84a307fe48f20abc01b006a196c4ef80ab02ae0dd402682630e520424105821f956a2acc55e8ab10423122c3a2420b8a661c2c4ef820b04221c1c442887d110e1d1c3e588151066071c1728f27043e08b47b8923d15f508b650388b10459087e17289fd160a148457a41c7838e2b1a108c70710fa)) (q (ReplayFast.packedGroup 6 0x37c40894077927a057403b890e8217002408582eb10ae01e425d850102e1042e034800906e2042c1e986fd00f21b5c00c801707de07c40398df105d612ac25e8501100a023c1e480490c3625f42c081dd028a27bc4fa89f1140a280414289f68217088c034401780f2002417584bb002e215c088401780f2042c25d84ab00d200246f88113002e04061f48100802f00246f8807900d2042c25584bb002e044e1f4831d12d224f40ae80ea8217042c034410d80a6006a085c5010446185a066cbb105c207440858e3f163628245718b250dc20e84066410b976201dc1c5871b1c72276c16041019bd6040458d8a090dc238fc73685a115c504067368deb057e39b46f58489128a0e2c0fa8e3881ff39b441e80eb928a243a066cb9907aa076a05ec31f209501e605e80090dfa0bac034901302020b9c26785332096042c00a80791bb217944bc80eb06e240642b6407980121bf40f88df100f20bac36e858f00e6184c1b7810d01fe39b408b80cd0666223c08941179cda25144488dcb0ca21f8c6258325189104362d4867f096a41d2085c0090202133c29982e70dfa01a40f8807905d61b742c78df10216168c7368deb07d201dc1998b1a8217002437e83d305d6005c06e4101817a146207fc7210bae441c40c40bd80f2002437e82eb257e0e7c05e806880f3002417586fd0dba16fc184407380120da400482eb061207848f7800905d601cc18481e103fe028421a807300120bac18486fd0dba090c12a863104ee09c442b807881d7069410c40798c2622e430b407380120da40f18069801237c48d7401780121bf421f86128013002409080728013005c37d800905da01e4258856106ba01a41a9816905da0e6419d8241203647e427a8e490d4901e600482ed00d20d74075406980e601e407d800900e601e4122835d0676406c100806880e700248fc801700e60cea07bc4ef1ac901e600b86fb00120bb41cc80f706ba0d4c19d901b23f201e407f84ab085503de00b86fb001203dc1ae833a81ef0bb41cc901b23f201740f0810111ee1b74215859d0a2503ae03c833e802f00241ae800905da0e64075801722c6059429f868906a640d419b84b7089645ec31a81c2802f005c075853d0d3e04940fd810d00120cec8fc80698252184a00bc00901d60db408681250476050c1e9905301ee01a417680170ba20cec47b86f906d61cbc4ac834b0cc645a490183a3200e0d3c0858a0909e62b8c1ea8ecf024d03de09d8657001203ac086812520a60bb425580f70c25043600482ed073203ac0928201021a40cc0b485291af601a408b813b0cba04ca09dc95901d504ce10082e10a7a48341808a0915c60744085875f07aa3b7a08bc12501d61714137410d82d603aa07bc5a30d1640746b240eb81d6048408b40eb8012045c075810d01ee04a61768399002a04741874117867e0022075c10d00120bb408b807901d6053c092d0d9001103ae00485fd01d6436208bc10d0df2002441081290bfa25f4342836b022e04948184129801203ac08b81e111ee04a4099861a82530bb40948e6282671be4345840f042903ae00486f905da166c0fe86dd0266180407541339cc6093c7f14129849e05b2093cbb7041e2e1a08fc65d0d6e16fc74d411785da0d4c939816c821b002419d91f9021a03ec00482ed0676406c8fc807900ba23dc32e860b0ba50436004833b203604341008612821f058436e410d80120cec80d82ed23f201e40f0805d11ee0a7432c911e81bb404c7954071866e3d4a01cc53f02c600e200dc68f0d1a035a004c01b01ba14fc004810d069a01c402690d3021d044634f8612821f04842f483bd076a04cc01b410d8036037432d8fb2821308042ec400981ba006c08480090ac201b408840098212002406e801b03e618ac37c81210ba21312084c01b01ba042414c8111021a048428d41098c26002600d810f0012043408441118df635bc2b085c0821b037400d8557021e0434026410f83ee006a086c90b0922341a06ec071009a044430280dd003601c40868111009a048427c90d30a8a3ac40878663083617a2087c06d021e298a088c10d00e2006c09085451d62184c32f8365022201143e88f531eea016426c411184762452086c01b021a1be4069410d80e2006c13180dd0213013409085d90a8a13e418e40dd8c4e01c2069c5d9036e1b8c17d84a4819b191c694407180360cec03880ab996207ca038c01b06761cfc0db861a803f07cc16d88c88037007c00d80ab00e215844be826481570314063925f06e501c600f801b0df612a427b807112fa1a142b585b900e60cec1b984f9053e435425487270af2275c6c482ef034e0f9426b4071803601cc00d833b003e01c403485d70bde02ac58d86e10ca22b4c5858a91163e2afc91e87cf122d03067c791ee8157411c2de82a680e31bec21f80710871007e00f801b00e713e4026401f803e01cc00d80ab01820332055c01f00e6006c05580cd80d22c92055c59b0155007e0668ae3003601cc066801f09ee030406986e11635034e2eb854d0c9a2a441618e3f10b2219435084f9068d03062d1868b08aa0f8a00fc01f019a03044ca80d300e6166c00d82a705422d5408482bb1731030606e80cd01a601cc2cd801b003e043410080c112b60a9a086c2c302130b8471f8cab0a9a175c300810c81bb) (q (ReplayFast.packedGroup 6 0x346a0d3c12d1559069620e80508337064414a8e7483170054510418988263aca0aac1551ce905d68b08d5502ab051c0aa4171a2c235520b7c44d1e8505b634e84451d6647747a0415f881e13a426f815e807f35546a5803f1e0905ae2228dd682d311147a041679e86061c79f83f300aa3cf20b2c8f71e61058e2658f3c82c3111c7a0415d86a23cc20aac4cb1c41054e7898df282a3002432d925114ce1a2c92787750b59053e70e8d04829b181c0264145900e281a086c10d0d2504be282804c81ef13fc02640c78de21ccc06787ff0c2a168c09788e901ee031c1e48fbf03da40f20a1c0e1235904fe29382b8813302647cc413b8c9e3ea2099c133001104e66ce80cf0fa504ce57886f101a60122039c00900e604a619a80ce80e70124004804d186e2d5c0948c630c12319c161807317a20aa4107832b1e6901ce024812900e60022097c65b206e0a8c17c41298012049e2ff804880030fdc0004125991e0b0c5b240018002020a044c0e10111048e035809b08be1fd2088c6f10221047e28280ce823b0d64716411789a60022065c3350fad017600488b711ee045c02e804d03c20a6c3f0824d23f61a0c065411791ee01740268059022e12040e290b8822f01740f087e11f2e0932089d09f050215f2088c1a90b75042e3bc87f109aa119493a813080e3390403841018202289416182b71459040615d82b7149d03fe0968bee81f709f417040eb87fa03aa07bc8fd202223a2075c3c71be5035606a82de81cf0c6c2e840d181a20b7a06ecde90939033e0269166819b2cc40968b4e8193356c77e873280db1b4c03640c788fa449a062cf3f08ca3d12011d04b00ba07f4011847a8183287c50582bd141d01ce37b82eb209601cc0fe8598817b0bac37b904b023a01dc2cc40798a5637ca011c6d70b3e1c0c1798023006d00c637b8031025e0bd2031c50f0c9e190c595402d8e02018a015c503217e13ec01682eb0192031c062802b0dee47ac2b6922f1be501de43491ea80e747a40c491ea80db1b5c36d815480d30ec4319891a80c7381c07e91ea806b06a401a40458e02177a01ac2471c61009e14f8026801b0bb410b8165001a06ca011c1390555006629c8940802b1c14004401183321542004c00906d200448698019002a07fc100800900221bf417581210a8a17a41cf81748033002400886fd05d600644dc80d30ba1006600482eb0dfa004409085451372034c11d804500b20e9a00ac01100120bac4dc401180120da4036806301f6002400880190046018c01a90890029018e01180bd0011008e008800905d6006400a806912fa008c18084e71c0d008e00a80730402004400c80690d0a1814024808f12fa0024011856106c2156c0ff81fb05d6364c37e904b00c60c840e891c710a217840a288b280d3004400a8073040201a2039c0150022002417580191b261bf41b083e900da0dbc2ad897d0d0a3bac2b08023241639b436b859b239e08ec02e80610dae133c6f58533114225145548a9114122c543928ae280db0064008800905d609b4034c4f90c35008e07b896e802b002449d801900220bac4b981b10b4e008c00a8915061e02743b3806c8047002449d801109ee074400c82eb12e6169c0d880731b2601a40f4802312ea0fa46f580ea80e700640088009006b0bac1364019802200241758019006a01cc4b980fb03ca01742df820480e701e401a80190022002437e84a902460304039865f24c501ce0088073001224ec1f4801109ee074403c82651cda0064091811d05d625cc228893d00ed01e60048011006a0064175839513d20bac4b985ab03d100d601a801080c700dc03186228033004400482eb0032215c039c4f90c2d018e441837102dd006600884a904ca002417589730dfa00641b8816f110601a403183d3019e0372031c56909ee12a400482eb1be213e42249207092e047a00cc0690c26004400482eb0b7e25ca008c00906d2004200bc21b03d10046008800900c6005c180805d06de1bf4175811d23d601cc7bb81df06e20cc44be824b203215b42a085fd0569005e00482eb21060024031801706e217f417580110dfa01cc1988e6d0246047449d80190d8601e40e483e91bd601de48780231289005e00486fd0022018c175807300f201dc198893b002e040203cc1230d3e197c93184c30181005e00482eb0dfa01cc1988123023a24ec6a484c3099a1b743e0845107d2005a03bc06313be19741e04073824604744f4865702ce0ba2036c0a1013a031c43b406380e600440368123023a002437e82eb097e1b74418809d018e0d8416f80630602178c2aa4073802201b43098123023a002437e82eb0aa62104166405380a614a422e406d80120d840088123023a1bf417584bf0dba01b403985a31d86374418790bf019901ce309800906c201b417586fd002212fc36e8123023a114485f807680db00241758011097e14040738dd10c350046004836900210066342897d1aca181412d4017927a03fa008c0790dae00246f886fd05d601a400b810b0a1212b425584bb097a12bc302806d10ae07fc0fd85e92032027405180c512d2239c24d900700320574039894500222362039c01103d501b600b810b0a12181403c810b095601cc00b806d022200246f880cd87d20332036c06d0a4623f2088c079021612ec25580690012) (ReplayFast.packedGroup 6 0xfc710803d00ea11ac013808101060fc44468499073a060435a8d4a80173cfc0d7803f1c42009c75980f1031e01746aa803d01c2002c3ca87930ea61e2c041815b012a2232005c1af1e7e01746aa80e1007e388401e8eb3031e11ac23f8429004e06fc2b7849707e2105404184131e7a1d3c3a9882d0fe21de4005867b018639d40d580c480bb3acc235803f0846271c24b8f450b0a01746eb804f030a02b2005c6b900160a7c79a400b807e3884078818f0f1a056c28586b9055a3d1c0058ff91e7d002e0c7809700d6119c00540958a163fd2044c56f0112162c76a4089812a1194035803f1c42009c0c980db235a06fc14687950d7242640d18e7509aa47ca02ec03f1c42010c04a846500d615bc01380f1032e162c76a80db0d3a0b648d6879304ae0a343c5815b22b6142c19e8237072e0d14798405780ae0e6c202813722f1016601381ab034239d420c8ed480af3cf47a184431e8201062079010807f058c01f8dd700820582003c0570d52179c00384fd0c31015e2bf912d12f248e2020c0590082015c05a403f807e453a020c0411e8601740b1404182c601642c58ed50afe3d148868d5501c2031479f802707ea0104041874f0fe2042c0618e7509a203f474483710279015e02c8507001100fe02c856f004e00fc6eb805702f605e476a8eb3031e022479e80b11e8603a40df87950ea649548038d548163022479e803f1bae05ec76a81791d66063c02c85430ade009c3bf8d55008203840df87950ea602c40414089807e375c0bd8ed502f23acc0c7805700b2022408380b9020b02346aa40b98ade009c07081bf0f2a1e5c3a981051e0a01f479a80b91971041604390a704ea044c79a8f31018a1f1a044c03f1bae05ec76a81791d66063c04b80590ade009c7a180e9037e1e543cc87531026041479f806b08b246b40d28d55030e022491b848f05663c146ef8f34820b04142038d54820b00fc6eb817b1daa05e4759818f00b215bc0138f4301d206fc3ca87530a86041491b87b31e09041603a803f1bae05ec0828058814f036401387a5014e1d547a28797129900fe01f8162828f3cc48ca8f34820f150c200846d0cea352424c410592ba342c0c340bf89d6061a05ac4f7202102ce0ca80270ef21e2441a907d02b20a348b740479e8e0a4c79a403f807e03648868d54807f01640598e75007e1dfc0b7403f808e0ebc2b780271aaa11347a1858b1daa064420c82d90f2a1d4c3d283f1111a11b48148efb007e3cd2059c3af00b2150c2b7802701fa43d47a2885d1aaa11347a1858b1daa064c0df87950ea61e94058c88d08da3dcc81440a7804e1e943aa879702d901c6005854f1e8d01b620d8f3c80b3132c79e80591e8601762268dd70242453a02cc421093e125c8e384710ad200ee6f98508806b14140044027804e3d0c210814b1daa009c7a1858b0166052c76a80271e86162c02c849f00b200d46eb81c31aaa00ec06c8065012a009c7a1814b1daa1a5408386b51e8e3cd4149803f014e1d6c3b187c905960dd485c87c3031a49e47a2403f84ae09741338f3100ba3c1201ac03f02963b5401a817f004e3d0c02c805f9ee6127a02cc02708423d0a01fc14b1daa009c2c58f42806b009c7a1814b1daa00d42c581ca806b448c6aa814b1daa067401a8e74804f00fc013814b1daa0164785403f804e017c058802702963b5402c81c900e202d405f837500be3ad40368f3f04ae1ca4720827f1e6a352c163803e80b3017c891814b00b23b52038c02700be02c402f80271d6a3554072837500da3cfc22c806b1c821ca4782827904fe01c202cc19d1cea017c6aa8035828e0412013c06d1e7e1164035805f02963b540bd817702fe388475981551aaa051c73a819d004e073c0ba80851e7a0e340bf803d0e520c8c01a84d109da13841b38d4b00b2171472091ce82eb052c76a819d039e065c7a28361081502161ba8d5501ca1ca402d91711e0a021c05c827900e33cd46a5913d1e61009e02f814b1daa05546aa80e502ee3acc0bf806d1e7e116403585811e8a1ca40cb80271e7a016c8b880b9015e00fc79a82790ea6249c798402780be052c76a81771d6605ec71081551aaa16047a281970ade051c73a819d007a01b423f818701e2025c79f808502963b5402f817f02aa05ec0bb8071004e352a042c38d01ca1164042876904621d6414684430d4e204c2c48f41091e11dc3378f4682ab448c02f406d80be448c02f814b1daa01b4082d0a51c4102ce02681d080db35540598f3d02963b540a38e75033a13ac0828d1b0066103c0a0806d07f20fac6e880488167017c0a58ed5214a38840a38e75033a13ac0828403028201b480e917880bf052c76a8027228e3cf48b0847f02963b540ba8e75033a017c1f881870736041427583eb028201b480e405f9bae451c79e91611aaa00ec79a805f1e0a352c89790e310b5017e02f8155228e3cf40b58f4101460e7403085c7004a02ca02fc1751cea375c8a38f3d02963b5491180fd22ba017c27684e10b32404c317816882eb451c0ba8f3c82ab451c79e91611aaa055420d814b1daa067402681c8838f346c73a414b829607166aa81c3a2c23cf404884231e8611340ddd1231bad06d62218f42829701d40d784f3035201d40d7814b1c4213cc07e813d036713ec00441b1889a3cf2082c10509d6)))) (q (q (ReplayFast.packedGroup 6 0x64c04d838e80b3040c0d1809f007e0a3406b84711e8e0a4c14b8f351e621ad41a88f2d0f52060a02ac4eb244d01066aa80e1007e388403280071e82002c23081930136009c28b835f04a242143c4876b0f220a340de803786ea0ac487f8f348037489c79f400f806e3acc04f801b034604140038f41001611840c9803f1c42009c032803d01c2020c3a787550fe21fac0078797051a06fc06b847108da3d1c79f8393139a48942a48671085d006e005803f1c42009c73a808d1aaa00f407080830e9e1de4085801a806f002c0038f41007e388428b84130209006e9108f3f09a2489a009c4471bad002e7a2800b003a004c0b38f45003a2672009cf45003a2674013803f1c423d140208d55007a0384041874f0ea6004c0058f3f0002375c02d801b1cea06440d6805480373d1400980011bae016c04e801d003601cc0058f3f000e3d0422f8393004e00fc71080411aaa00f407080830e9e1fc41ec86eb0ea601ac04d8cd719b206ac02a818f03363acc0818d7b0a9e0cbc7a3839f0b9e00dc0e9873501e603d43f684a680ab02740038f4108be01ac04d8835051a01c406b8f3508fa3d1c04c8f331e6101068b080128067036c07082091bad004e009846f003a00cc24b401b80163cfc0038f41007e006c710401d8836007200dc4d109ce273400d8e7480673cf40038f410afe06d200ec42100273cf400381b51e81002e207800b09c6015c271847907ce00846b3800b1e86342c79e801d0bfe004a00ec4e30a11004e8008d5507f20122005c4790afe102424b40078016375c00380008017007476a8027000e3d0c074800b08ea0102005c0071e86007476a80131e7a00fc71080550016134427184e71e7e39d422c83f30186006e8119220801701540038f43003a3b5401f8e210016006c79f8ff92022187c28584111d66104c6aa401b80aa007401f801b1aaa3ad492180330af6061484785271f6d00ce00d8d551d6a015400e803f026a061429f8a628037001c7a1800b00aa007476a803f1c42006c2b78135112e3aca00dc027000e3d0c0098f3d24aa1d543cb845900d6015400e8ed501d2028c02c80d7051a01f47598527027e10f401980210756006c8fb85af015d01f604b818f0285015600e8ed5000e3d0c074802700833d140c98571037e009c0098f3d0f2a1d4c92a81c48017004c79e83f107e6404479f4007803a3b540058409000e3f4200ec0b11e86025400e80411e7d007601380131e7a02246aa92550ea60394032809500fa375c0528e751a3601540ce8141003a3acc04b80a7032e3d141b781d4814f116405187f5051a035c23b8f4701320a4c7988f331e69029622c8095014a009c0098f3d0112355492a874f0ef21d4c072806502623d142c0813503aa3acc1468097032a1fd2052c03f1c4203b407781c6812b004c79e8027012a1d3c92a80891aa9025626880131e7a1fc43bc87b91e7e138c0628f44811306ec03ec0130169009609884d50f061fec0614013804a375c009800080ab040c68d4013804a375c00980fd08d6105402a4061807e38840ce81a303123b52021d259010500466aa80111e0a009c34a86b50d523cd46a58f4701c60a4c03e87570f921e7c1648dd704ae021a008c41700221254357817c8023171c20b84828003004479a80951aaa02240218061007e388400080f11d6603bc73a80270b8e029444a825704ba0592052c0bf20ad004604a803f1c4200040778e75011200440528257014e0fc40c380bf07363c5c1f340a7812a029412b8d55011200fc710800101e23acc0088f43088a3d041ce813f1e8a029c16e8ed48087025400880b9008602966aa803f1c4200040778e7501e23acc076808900220294013889507e2061c05f839b07ce35ec68d80d506b6060c4e9404384ae029405c8f2304c100067a18169012a35540448f4301be00fc7108043014a009c00980fd1e7e43a40004095a2c202260d88f4280233d0c0d891610d2a3d0c06f803f1c42009c6aa844d1e7a00443d2874f0eb211143c488131e82028c00980fd1e7e1164247856f01123d1409a81d71d66142c12880951da9022606f8459091e009c3d3810b1daa39d468d8103011103f6201901080233d0c0c3801102d1031601f8e21004e1344275925d1ce902e66aa8f05004e3cd46a58576804b1b34051839d004a021a009c41b09a200fc7108027002600448cc84eb1e8a39d40cc91f320421d543d281708027004c7a1846b00ab002c39c8ed48027004c02a8d5480273cfc01f8e2109a2009c3fb87770026337c75940a78ae2029a009c4d1073a3cfc05c80df004e00fc7108043010611643a787f107ae004c0628e7509c2090437a85bd0091031601387f7204219ec0988eb3027e3d1205cc47f22c2061a008c0b91e8a0fc423990111ff2142c0088f4309ee125a008c4d1007e3884013845b09d639d4243801081730fc48cc4095807e3884078874f0ea21e243ae809502b502d679e844d1e8602c623584210e7102560cb8f4508ea16d42ca81468113113479e80df007e388475980f10086009c24391610d82355202ecfd1238e0b12027c03f1c4203bc021802722ea4882005cf3f08d6002c02e8d550846271c24c84971e8a02246eb804f015e0f3475a405d81c201743aa879708d602542108496812b009c2b7857f037e064c7a2405d81c2) (ReplayFast.packedGroup 6 0xaa4669811c8043012c5188043000e00840998039144e002409d8867108e4154006c00d0091012e025804380860122025c0090092003401c8a27000e0084099813b10de1fa4432884f065a28e41ad8f4f149100e602680388087008409980090cce003201cc049004204cc0038a490586190c00485ff14ae199c34d8867108e4154518802784021392010c049003f1824004400d8bfe295a003c009009600240238043004e286402780150c961b840068007143a1c4c29c8871107602ec4f7400d801227bc02683390e7d001e0048059000e015c2838128800f013c02c802100121bc400a8a0f004e286432589ef0dc2285c29c801f14be28340038715142a00e445583010019001e29c802714321b840034059850e27ba00fc01f13dd015e0f989ee809f00242818a1700ae14e402786031435015e4f787150e26285414c8a1c80ab183c026404f804e286402185ed0a0a00ba025c503142d011e01a8128808700d40268a0f06aa27bc50681390011009e0c58505004e27ba020c1d109960df201fc60300770cd405e4015951e010401f8b5300762ce400a8b7b00222ddc27d813916d22d2c3be8a1e808300542828b7a807f00540978b7a807b183402640238046166c23d403b951e00546ce8b7a806f183c012400d87320032017c02f009100ce65880cf03e500be5408009004f04a40db40258c12012200cc48b0031008608080c0801f01bc007401b8012141400d401d8e2235aa00dc009003a2d14026801a803b01345ff8b4518120cd470c8a3f03a221ac03f8d3d011e0144065401b8012047c51f8bc109f6141460a8c09025a01fc08880911a45004e28288ac8023140c004400f841e0002005c821044a1302003ca0b141e3ab450f4001803a001c7a1800100161b2476a4007800e3d0447c80010736003c26883e71dc245e41c18000801f00fc71081c31aaa0194000800b1daa001c7a0802701f23d1c231800f1e8603940088d0b09d63d1473a80c501de066484c8e5701320a341498f311e6a0e1416b827302d50046008800101f20e6c1f3847900750046007800100ae03e4896400f838600042368fd100221262000c00b1daa006c000858b00e21092000c00f0036002c76a80011bae05fc0bb83f1030e1d0c800400f8002375c7a1800f002603940104013800e3d040098f3f139a1fec3ac80011bae003c01f8e21004e4634010c08b1aa9006e010801b1e8500860058ed50b16002c76a800f033a072a00dc0071e82110c79e84450d9a375a009c4d100163b54007803f2282346a007c03f1c4239d407780071e823cfc22f800b1daa009c0078f4300263cf42238dd7238a22340128f4508420082009ce75001e3d0c79f80130036375a010c583238d006e0b880d9007e388407780071e82117c0058ed50136009c20a858b093e471c02e8f450332006c6fa40139cea003c7a1800b1daa1b340bf84150b16017a007c0071e82002c76a84450886375c79e805b0d9a021c679817f1d66003c0728170801f065401f8e2101de3cfc0058ed5000e3d04007877b21321e2c091815b051a145c7a281a10b1211f47a38293052e3cd41398f30801f065423f803f1c4203bc0038f411e7e117c035800b1daa026c01381311e8a06848b08d55030e00f4041808501661d3a005c0270016064c0078f4301d215c40df8795005e003c0008dd700263cf4366805b015e00841cd8109078500be010800f0002375c0178f0f030d00be3a9800f1e8603a401f8e21004e070c8c68d54804301b4009c0071e8206d4007c00b0326001c7a0803f1c42009c0078f3d009600bc00983f1084610246aa8f3f01c2020c3a981228027003c79e80071e82004c00780211e7e00cc8e2888c804300bc0038f41001611840c9809b004213ac0628e752042019c01b876a806700bc01f8e21001e3cf4025800b0326001c7a080270066048c3a98083038900867a5802108da01047e891390159010608d80ae806f0384104402f838a108403a800f005e2234236801b205100be007802f09a200fc79e800b006e3cfc2368f4b074a4afc24b4037804e00fc710804b016e020c3a7828d000e3d04230841f0216173473a80411e6a00dc02184710d5a043402440439e8e19bc00d8132806f001c7a081a31ab20182017c0b7007e38840078f3d0096001c7a08027006e39d40548d55008e00bc79f888d008500be146846d09d63d2c0179144808f00fc710800f1e7a012c0038f410016118401383f101061d3c3f880c308123cfa020c28f05263cc47a380a10fb900de0078f3d007e38840059221006e35540278dd71e1e00fc71080ef000e3d04230802707e210340128f3e806f40843aa90990f2a02dc146803f1c42003c79e804b0016064c01380750106020444683f108da006c24e856f006e070200dc6b50d52011a007c00b007e3884013800f1cea03bc00d92210ef6419c04681151aa9006e26884d50035003e00783f1000e3d0400584610326026c013808d1aaa01940208eb3034601542858d6302e601640a1856f093e01c62a28f7280b3027c14680d708e23d1c14b815c80ab003c0468d5500823acc070806507e2001c7a0800b08c2064c0d7809b004e015479f8071079e01640a1876d0ade20a424f86950d5219e47a34071811a010475981af00b2001c7a0808d1aaa0384032800b08c2)) (q (ReplayFast.packedGroup 6 0x560d781b91a2204840d38f92800f0034004800b0bfe181c024801f002a12340038003029a009437884fb0046005c0dc801b003a04b45b380191681007600486f10006002c01185ff166e0064597401b9d2a03749354019803e005432586e1001a001c0048003001605342ff8607004a012424680170e2e0d54707401789f603342128e9480270074004400f8012181c048400b806a002437880d30036007c004800305521834007827b001a009400980170402074417f8d110202002c17085c7084a37bc08c825f004237844c683c4802f352c170904709960c2a009c27b05da074400a8007005e49c42468d1105fe132c823845d07d2018c3ec84250716333c6ab400f8012183400d80030552007c378800f05c206cc0648013060e014426584251a96097c0174013803e002437885c703fa080c2df86dd095a12bc21a901900a649bc03c400f84020c0a001c009066a004c004801f00520bac19a84fb0056005c00482eb066a1bc400f8029008a0dc4015802d1be613ec303800f00920f4c11d85d107a21554001821304bd003e86180510fad003600f8009001a003c00c812f066a314c4c38c4d14962d440148607009201fc01682e1172e3da40fa8d6b21863c42016c2eb0496055a014c9af00750066004812f001200a4154800d003100a60048047001a00a4004814d16a2007c303802d022e01441958d4a805b0034004814d16a20fec0078607009201fc5e780252186348c09684fb188d00a6004814d0066007607590532035006e01e800880332d445e78c4f041e1c44000400f801217fc00d80090e220034004860d009a2d445e7800f189d003600f837506560064004800d00370cd4009c59900120cd42ff82eb0de207f42df91e90a390036016800900360aa41ba802902220064009801f01521c446a581f104020034018801d1d0e052476f402d80120dd400c86f101a6074200dc0090bfe006600480470031005e3eb824b002e00b200cc01b2322004c01a83fb0012181c024807f06ea045c02884cb003235dc1d8888e8037004c01a83fb0012181c024807f0052006c1aa8375003e07c486184fb006e044469180271ad60b0c07f8124804f007c00480d501a203ec4ac8026806f00241ba801f1b3a074469e8145058622043d68232806b002400f87da8053007c0048029006647e480d87db0b8a447a019c047001100c616182b7175900a600486f106d2008e1cc82ed0a0a033c03d401380462cd40098b73003e005449180090de213ec2828b65019e17fc5b8864b005204ac00d4029800e0dd41aa85f50f9a1f3c41c87e5017649c41bd402380262dcc1ba801f002a00241b4801b0bfe1c5c1aa8b710dc2192c6ce9271071645da009c923003e00242e68013166a0cd401d89af00461662009c30d0b9a0dd400f80090de22a1c00980d30c29009e3788288803f0024282801f0252002200fc0090c1e09ec055801e804b002408891a123f100860138258803f002430181b3007e0aa428180090de2183c304801f0042015401284c7097a132c08881d10d3e344400390e51a95007e00f847f001200dc12f80090c06183c37884fb01910096355829f02a5007e00f80090d5237cc30186f1004a0bac01d84dd09ce0aaa013c001045635da012c0090c060aa400f87b10d6a00940038d4b00121aa46f981ad0c121bc427d80e70425009600486a91be6102c30182a90f621bc402a81ad217215fc3078d670d6a182401b8d11006613ec10980e71a9649c4020401f8012180c3078037003e00946b380290009009600f80090c06183c01b8d47004a0bac00280270053014412f40258012351c00f86030c1e00dc01282ed004e09ec12f402780121bc40af80c8804b002437880550c1e180c6f986ab055246d40cf81a901223e0c74a80011afa3bb41158149000d008617683171fd5007e265800480330134090805103a234f2008c0190022006a00cc9f5001200643048a410c1e002c0108a4300d2009200cc021004e00245238029003e288c018801901ee28da00cc64f06ea218415e80190baa14fc1a0852f096215840f3898d101d00c601484ff0011007e00f8287148900a651d803500160084521801f148a01a452086591d610086004801f148a14142a2868b0bfe268c6ce84fb018d007e010801f1485009e00486f10dc2009a012c4fb1475008600480210bfe2902010c021148e164c00485050016024c49c8665107e37cc4198547088100863018008803f00240d98a3b003e290403485050015007e0108a3d036628ec2a484a3003e0f7452340218b9a187400488bd0a7e009451d83410ac23d2403c869f14461b2c3048007146e0084520402580121bc4012802781a62902012c069006a002a010c14f1e9d003651986090c1a17fc5368a69000e1bb4107804d14960b0c11787ab0f96210c4f09055003629ac37882ed0b3a043a005c00900160094099400b801201340068a27001628c401380488017008452c802914720124100800a8053292400382c3004229641aa889f02a2295a006ca49000e0b0c1ac8029147200c4518889f001900c634a802114b2230c37b833505d6049c30a859d0cb21b7401882eb066a1bdc272846900ed00a60148369146100a634a825705c229240108a59005214cc4f280488053049c186864f000e0b0c0148a57041e) (q (ReplayFast.packedGroup 2 0x240238015000e000c004800b001e17fc3038049029a003400f86f109f6008c0088717000a07440f58001028a223c32586e10a7215ca000c013000234f4114822b1d9a009c76f40058242109408c8004802b001c00180090016003c2ff860700920534012800d00fe348c27d80151a7a067c85c84871af9) (ReplayFast.packedGroup 0 0x90a06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35592 : (runProg 6 (evenMask 217) (s35592,get4 s35592 0) p35592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h72 h76 h84 h90 h94 h95 h106 h108 h116 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35592 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z908 90),(R (R Z4745 u14 14) u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1845,Z5515,Z1845,Z1845⟩,⟨(R u116 Z2695 116),Z7045,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z162,Z3860,Z162,Z162⟩,⟨Z1121,(R (R Z4909 u14 14) u84 84),Z1121,Z1121⟩,⟨(R u38 Z2031 38),Z5696,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2854,(R Z7228 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z422 65),(R Z4103 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1328 90),(R Z5029 u14 14),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6725,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u121 Z3059 121),Z7489,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z696,Z4434,Z696,Z696⟩,⟨(R u95 Z1637 95),Z5213,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u108 Z2487 108),(R Z6847 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3428,(R Z7691 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R (R Z4766 u76 76) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5563,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2735,(R Z7097 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3899 u14 14),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R Z4931 u14 14),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z5845,Z2083,Z2083⟩,⟨(R (R Z2904 u52 52) u64 64),Z7269,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u106 (R u90 Z485 90) 106),(R Z4162 u84 84),(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,⟨(R u95 Z1373 95),(R Z5051 u14 14),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2323,Z6753,Z2323,Z2323⟩,⟨(R u62 Z3192 62),(R Z7530 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z740 71),Z4494,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),Z5252,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z6885,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3500,(R Z7745 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1049,(R Z4820 u76 76),Z1049,Z1049⟩,⟨Z1923,Z5594,Z1923,Z1923⟩,⟨Z2772,Z7152,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z315 7),(R Z4002 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1199,(R Z4966 u14 14),Z1199,Z1199⟩,⟨(R u106 Z2167 106),Z6151,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2941 57),Z7377,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z544 u76 76),Z4235,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1464,(R Z5106 u84 84),Z1464,Z1464⟩,⟨(R u126 (R u106 Z2386 106) 126),Z6786,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3325,(R Z7591 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z783,Z4624,Z783,Z783⟩,⟨(R u106 Z1758 106),Z5424,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2596,Z6906,Z2596,Z2596⟩,⟨Z3534,Z7811,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R Z4874 u76 76),Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z5674,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2816 126),Z7195,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4056 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z4988 u14 14),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u108 Z2219 108),(R Z6493 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7436,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z631,Z4362,Z631,Z631⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5135 u84 84),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u127 Z2439 127),Z6818,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3376,(R Z7644 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z843 65),Z4699,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,Z5473,Z1797,Z1797⟩,⟨(R u116 Z2642 116),Z6987,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3672,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z919,(R (R Z4749 u14 14) u76 76),Z919,Z919⟩,⟨(R u108 Z1849 108),Z5525,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2703 116),Z7050,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z166,Z3864,Z166,Z166⟩,⟨(R Z1127 u94 94),(R (R Z4915 u14 14) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u38 Z2042 38),Z5703,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z2860 127),Z7241,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4110 u14 14),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5033 u14 14),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6733,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7495,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4446,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5222,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2495,Z6860,Z2495,Z2495⟩,⟨Z3441,Z7706,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,(R Z4777 u76 76),Z973,Z973⟩,⟨Z1871,Z5569,Z1871,Z1871⟩,⟨Z2744,Z7102,Z2744,Z2744⟩⟩,⟨⟨Z290,Z3939,Z290,Z290⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z4935 u14 14),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5860,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u116 Z2910 116),Z7280,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z499,(R Z4172 u84 84),Z499,Z499⟩,⟨(R u95 Z1379 95),(R Z5061 u84 84),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R Z2342 u125 125),Z6758,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7547,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4502,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1703 65),Z5283,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),Z6889,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3506,(R Z7751 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1062,(R Z4826 u76 76),Z1062,Z1062⟩,⟨(R u38 Z1935 38),Z5619,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u62 Z2781 62),Z7160,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4022 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1205,(R Z4972 u14 14),Z1205,Z1205⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6255 u28 28),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u57 Z2945 57),Z7398,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z551,Z4246,Z551,Z551⟩,⟨Z1472,(R Z5111 u84 84),Z1472,Z1472⟩,⟨Z2402,Z6794,Z2402,Z2402⟩,⟨Z3337,Z7605,Z3337,Z3337⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),Z4654,(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1768,Z5428,Z1768,Z1768⟩,⟨Z2605,Z6911,Z2605,Z2605⟩,⟨Z3550,Z7826,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1092,(R Z4884 u76 76),Z1092,Z1092⟩,⟨(R u7 Z1997 7),Z5678,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2828,Z7202,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z343 7),(R Z4070 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1251 57),(R Z4995 u14 14),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2223 108),(R Z6547 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u57 Z3022 57),(R Z7446 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z644,Z4392,Z644,Z644⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5162 u84 84),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u127 Z2444 127),Z6824,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3385,(R Z7649 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z851 65),Z4712,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,Z5478,Z1814,Z1814⟩,⟨(R u116 Z2646 116),(R Z6998 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R (R Z4756 u76 76) u84 84),Z938,Z938⟩,⟨(R u108 Z1853 108),Z5529,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2713 116),Z7074,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3874,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z4919 u14 14) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2061,Z5805,Z2061,Z2061⟩,⟨(R u127 Z2868 127),(R Z7250 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4130 u84 84),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1361,(R Z5038 u14 14),Z1361,Z1361⟩,⟨Z2300,(R Z6738 u28 28),Z2300,Z2300⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7512 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u7 Z710 7),Z4458,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1668 1),Z5232,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2509 57),Z6866,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3469,Z7713,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4801 u76 76),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1908,Z5581,Z1908,Z1908⟩,⟨Z2758,Z7122,Z2758,Z2758⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z3975 u14 14) u76 76),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1187,(R Z4957 u14 14),Z1187,Z1187⟩,⟨(R u121 Z2121 121),Z6001,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u116 Z2917 116),Z7314,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z514,(R Z4182 u84 84),Z514,Z514⟩,⟨Z1391,(R Z5089 u84 84),Z1391,Z1391⟩,⟨(R Z2347 u125 125),Z6772,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u127 (R u95 Z3257 95) 127),(R Z7568 u28 28),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨Z764,Z4594,Z764,Z764⟩,⟨(R u38 Z1724 38),Z5299,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2581 u52 52),Z6894,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3517,(R Z7758 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1073,(R Z4840 u76 76),Z1073,Z1073⟩,⟨(R u38 Z1948 38),Z5634,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7175,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4033 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1212,(R Z4976 u14 14),Z1212,Z1212⟩,⟨Z2189,(R Z6363 u28 28),Z2189,Z2189⟩,⟨(R u121 Z2955 121),Z7405,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4334,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u95 Z1487 95),(R Z5120 u84 84),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2423,Z6800,Z2423,Z2423⟩,⟨Z3352,Z7612,Z3352,Z3352⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z4666,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1776,Z5445,Z1776,Z1776⟩,⟨Z2626,Z6940,Z2626,Z2626⟩,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z4892 u76 76),Z1103,Z1103⟩,⟨(R u71 Z2013 71),Z5683,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2838,Z7209,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z392 1),(R Z4088 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4999 u14 14),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2232,Z6611,Z2232,Z2232⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7461,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z650,Z4403,Z650,Z650⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5172 u84 84),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2463,Z6833,Z2463,Z2463⟩,⟨Z3412,Z7662,Z3412,Z3412⟩⟩,⟨⟨Z864,(R (R Z4734 u14 14) u76 76),Z864,Z864⟩,⟨Z1818,Z5495,Z1818,Z1818⟩,⟨Z2651,Z7016,Z2651,Z2651⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R (R Z4762 u76 76) u84 84),Z943,Z943⟩,⟨Z1857,Z5557,Z1857,Z1857⟩,⟨(R u116 (R Z2717 u84 84) 116),Z7079,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R Z4925 u14 14),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2079 u72 72) u102 102),Z5826,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7256 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z4142 u84 84),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R Z1365 u28 28),(R Z5044 u14 14),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2316,Z6743,Z2316,Z2316⟩,⟨(R u62 Z3181 62),(R Z7524 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4482,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1680,Z5245,Z1680,Z1680⟩,⟨(R u57 Z2521 57),Z6873,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3475,Z7722,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z35,Z3776,Z35,Z35⟩,⟨Z1032,(R Z4814 u76 76),Z1032,Z1032⟩,⟨(R Z1919 u102 102),Z5590,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2767 u125 125),Z7145,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3990 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1194,(R Z4961 u14 14),Z1194,Z1194⟩,⟨(R u121 Z2128 121),Z6027,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2934 57),Z7347,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨Z535,Z4220,Z535,Z535⟩,⟨(R u90 Z1433 90),(R Z5099 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6780,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3319,Z7582,Z3319,Z3319⟩⟩,⟨⟨Z777,Z4603,Z777,Z777⟩,⟨(R u106 Z1746 106),Z5307,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2586 u52 52),Z6900,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3524,Z7798,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R Z4845 u76 76),Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z5647,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2803 126),Z7188,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4044 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1230 u84 84),(R Z4984 u14 14),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2210 u44 44),(R Z6411 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z2962 121),Z7416,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4351,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u62 Z1515 62),(R Z5130 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2431,Z6811,Z2431,Z2431⟩,⟨Z3359,Z7622,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z823 1),Z4682,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,Z5449,Z1788,Z1788⟩,⟨(R Z2634 u52 52),Z6965,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3594⟩⟩,⟨⟨⟨Z158,Z3841,Z158,Z158⟩,⟨Z1112,(R (R Z4904 u14 14) u84 84),Z1112,Z1112⟩,⟨(R u71 Z2021 71),Z5689,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2850 u63 63),Z7221,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4096 u14 14),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1280 121),(R Z5023 u14 14),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6679,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7469,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z683,Z4412,Z683,Z683⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5187 u84 84),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6841 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3422,Z7675,Z3422,Z3422⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4739 u14 14) u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1831,Z5506,Z1831,Z1831⟩,⟨Z2659,Z7026,Z2659,Z2659⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z910 90),(R (R Z4746 u14 14) u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u108 Z1846 108),Z5519,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2697 116),Z7046,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z163,Z3861,Z163,Z163⟩,⟨(R Z1123 u94 94),(R (R Z4912 u14 14) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u38 Z2032 38),Z5699,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2855,Z7232,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z424 65),(R Z4104 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5030 u14 14),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6726,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u121 Z3060 121),Z7490,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z699 u94 94),Z4438,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u95 Z1638 95),Z5215,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2489,Z6856,Z2489,Z2489⟩,⟨Z3430,(R Z7692 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z968 u84 84),(R Z4770 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z1862 108),Z5564,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2740,Z7099,Z2740,Z2740⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R Z4932 u14 14),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z5850,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z2905 116),Z7273,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R Z4164 u84 84),(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨(R u95 Z1374 95),(R Z5052 u14 14),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2332,(R Z6754 u28 28),Z2332,Z2332⟩,⟨(R u62 Z3193 62),Z7539,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z742 71),Z4495,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z5253,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),Z6886,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3501,(R Z7747 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1053,(R Z4821 u76 76),Z1053,Z1053⟩,⟨(R u38 Z1925 38),Z5595,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u62 Z2774 62),Z7153,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4004 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1200,(R Z4967 u14 14),Z1200,Z1200⟩,⟨(R u106 Z2169 106),Z6175,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2942 57),Z7383,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z545,Z4238,Z545,Z545⟩,⟨(R Z1469 u31 31),(R Z5107 u84 84),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u126 Z2390 126),Z6787,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3326,(R Z7592 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z787,Z4631,Z787,Z787⟩,⟨(R Z1761 u102 102),Z5425,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2598 116),(R Z6907 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3545,Z7818,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z88,Z3826,Z88,Z88⟩,⟨Z1084,(R Z4876 u76 76),Z1084,Z1084⟩,⟨(R u7 Z1993 7),Z5675,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2821 u102 102),Z7196,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4062 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z4989 u14 14),Z1235,Z1235⟩,⟨(R u108 Z2220 108),(R Z6495 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3018,Z7437,Z3018,Z3018⟩⟩,⟨⟨Z632,Z4374,Z632,Z632⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5136 u84 84),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2440,Z6821,Z2440,Z2440⟩,⟨Z3378,(R Z7645 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z845 65),Z4702,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1799,Z5474,Z1799,Z1799⟩,⟨(R u116 Z2643 116),(R Z6993 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,(R (R Z4751 u76 76) u84 84),Z922,Z922⟩,⟨(R u116 Z1850 116),Z5526,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2704 116),Z7062,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3866,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R Z1128 u94 94),(R (R Z4916 u14 14) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u38 Z2044 38),Z5705,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z2862 127),Z7242,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4112 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5034 u14 14),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2295,Z6734,Z2295,Z2295⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7501,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z704 u94 94),Z4450,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1659,Z5223,Z1659,Z1659⟩,⟨(R u108 Z2498 108),Z6862,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3443,Z7707,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3757,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z976,(R Z4780 u76 76),Z976,Z976⟩,⟨(R u38 Z1873 38),Z5575,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2748,Z7112,Z2748,Z2748⟩⟩,⟨⟨(R Z294 u72 72),Z3947,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u71 Z1174 71),(R Z4952 u14 14),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5869,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u116 Z2911 116),Z7282,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z500,(R Z4176 u84 84),Z500,Z500⟩,⟨(R u95 Z1384 95),(R Z5069 u84 84),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R Z2344 u125 125),Z6759,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u127 Z3254 127),Z7552,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 Z749 71),Z4506,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),Z5285,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z6890,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3508,(R Z7753 u28 28),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3792,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1067,(R Z4831 u76 76),Z1067,Z1067⟩,⟨(R u38 Z1936 38),Z5626,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u62 Z2783 62),Z7162,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4024 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1206,(R Z4973 u14 14),Z1206,Z1206⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6307,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u57 Z2946 57),Z7400,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z557,Z4316,Z557,Z557⟩,⟨(R Z1473 u31 31),(R Z5112 u84 84),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2403,(R Z6796 u28 28),Z2403,Z2403⟩,⟨Z3339,Z7606,Z3339,Z3339⟩⟩,⟨⟨(R (R Z806 u72 72) u76 76),Z4655,(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨Z1770,Z5429,Z1770,Z1770⟩,⟨(R Z2611 u122 122),Z6912,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3572,Z7834,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1098,(R Z4885 u76 76),Z1098,Z1098⟩,⟨(R u71 Z2007 71),Z5680,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2829,Z7203,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z344 7),(R Z4074 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4996 u14 14),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 Z2224 108),(R Z6549 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u57 Z3032 57),(R Z7447 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z646,Z4394,Z646,Z646⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5163 u84 84),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u127 Z2446 127),(R Z6829 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3386,(R Z7651 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z853 65),Z4714,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1815,Z5479,Z1815,Z1815⟩,⟨(R u116 Z2647 116),Z7009,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R (R Z4759 u76 76) u84 84),Z940,Z940⟩,⟨(R u116 Z1854 116),Z5530,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7075,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R u7 Z1139 7),(R Z4922 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2062,Z5809,Z2062,Z2062⟩,⟨Z2874,(R Z7251 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4134 u84 84),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5039 u14 14),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2304,Z6740,Z2304,Z2304⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7516,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),Z4462,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),Z5233,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6868,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3470,Z7717,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4806 u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1909,Z5582,Z1909,Z1909⟩,⟨Z2761,(R Z7130 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z3976 u14 14) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1189,(R Z4958 u14 14),Z1189,Z1189⟩,⟨(R u121 Z2123 121),Z6003,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2920,(R Z7322 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z515,Z4200,Z515,Z515⟩,⟨(R u90 Z1421 90),(R Z5090 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2348,Z6773,Z2348,Z2348⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7572,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z765,Z4598,Z765,Z765⟩,⟨(R Z1736 u42 42),Z5300,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2582 u52 52),Z6895,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3519,(R Z7760 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3806,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1074,(R Z4842 u76 76),Z1074,Z1074⟩,⟨(R u38 Z1949 38),Z5635,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u62 Z2790 62),(R Z7178 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4034 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1217,(R Z4977 u14 14),Z1217,Z1217⟩,⟨Z2204,Z6405,Z2204,Z2204⟩,⟨(R u121 Z2956 121),Z7412,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4342,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5124 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2426 u63 63),Z6801,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3353,Z7613,Z3353,Z3353⟩⟩,⟨⟨Z811,Z4675,Z811,Z811⟩,⟨Z1777,Z5446,Z1777,Z1777⟩,⟨Z2629,(R Z6949 u28 28),Z2629,Z2629⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3835,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R Z4896 u76 76),Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z5684,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2847 u63 63),Z7216,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4090 u14 14),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1276 121),(R Z5000 u14 14),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2233,Z6617,Z2233,Z2233⟩,⟨(R u121 Z3046 121),Z7463,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z651,Z4404,Z651,Z651⟩,⟨(R u95 Z1600 95),(R Z5173 u84 84),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6834,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3413,Z7667,Z3413,Z3413⟩⟩,⟨⟨Z868,(R (R Z4736 u14 14) u76 76),Z868,Z868⟩,⟨Z1819,Z5497,Z1819,Z1819⟩,⟨Z2655,Z7017,Z2655,Z2655⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,(R (R Z4763 u76 76) u84 84),Z958,Z958⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5559,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 (R Z2718 u84 84) 116),Z7088,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R Z4928 u14 14),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2080 u72 72) u102 102),Z5830,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7265,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4144 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5045 u14 14),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2320,Z6745,Z2320,Z2320⟩,⟨(R u62 Z3182 62),(R Z7525 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z733 71),Z4484,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),Z5249,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z6875,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3489,(R Z7741 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,(R Z4817 u76 76),Z1044,Z1044⟩,⟨(R Z1920 u102 102),Z5591,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2769 u125 125),Z7146,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R Z3994 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1195,(R Z4962 u14 14),Z1195,Z1195⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6029,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u57 Z2935 57),(R Z7356 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4226,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5100 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2377 126),Z6782,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3320,Z7587,Z3320,Z3320⟩⟩,⟨⟨Z778,Z4604,Z778,Z778⟩,⟨(R u106 Z1752 106),Z5308,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u116 Z2587 116),Z6903,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3525,Z7800,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1078,(R Z4846 u76 76),Z1078,Z1078⟩,⟨(R u7 Z1986 7),Z5648,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2807 126),Z7189,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4050 u14 14) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z4985 u14 14),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R Z2212 u44 44),(R Z6455 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z2963 121),Z7417,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4352,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u95 Z1580 95),(R Z5131 u84 84),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u127 Z2433 127),Z6812,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3372,(R Z7633 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z825 1),Z4684,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1790,Z5450,Z1790,Z1790⟩,⟨(R Z2635 u52 52),Z6976,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3595⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,⟨Z1114,(R (R Z4906 u14 14) u84 84),Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z5691,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2851 u63 63),Z7222,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4098 u14 14),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u90 Z1316 90),(R Z5024 u14 14),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6713,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7474,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z689,Z4414,Z689,Z689⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5190 u84 84),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u108 Z2481 108),(R Z6842 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3424,Z7677,Z3424,Z3424⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z4742 u14 14) u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5509,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2665,Z7040,Z2665,Z2665⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R (R Z4747 u14 14) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1847 116),Z5523,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2698 116),Z7047,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z164,Z3862,Z164,Z164⟩,⟨(R Z1124 u94 94),(R (R Z4913 u14 14) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2036,Z5700,Z2036,Z2036⟩,⟨(R u127 Z2856 127),Z7233,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4106 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5031 u14 14),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6731,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3071,(R Z7491 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z701 u94 94),Z4442,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u95 Z1640 95),Z5219,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u108 Z2491 108),Z6857,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3434,(R Z7694 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R Z4771 u76 76),Z969,Z969⟩,⟨(R u116 Z1863 116),Z5567,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2741,Z7100,Z2741,Z2741⟩⟩,⟨⟨Z247,Z3918,Z247,Z247⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z4933 u14 14),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u57 Z2097 57),Z5857,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2907,Z7275,Z2907,Z2907⟩⟩,⟨⟨Z493,(R Z4170 u84 84),Z493,Z493⟩,⟨Z1375,(R Z5054 u14 14),Z1375,Z1375⟩,⟨Z2334,Z6756,Z2334,Z2334⟩,⟨(R (R u62 Z3194 62) u64 64),Z7541,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4498,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1700 65),Z5254,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z6887,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3503,(R Z7748 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,(R Z4822 u76 76),Z1054,Z1054⟩,⟨(R u38 Z1928 38),Z5596,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u62 Z2777 62),Z7155,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4014 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1201,(R Z4970 u14 14),Z1201,Z1201⟩,⟨(R u106 Z2171 106),(R Z6195 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2943 57),Z7385,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z547,Z4240,Z547,Z547⟩,⟨(R Z1470 u31 31),(R Z5108 u84 84),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u126 (R u106 Z2393 106) 126),Z6788,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3333,(R Z7594 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z788,Z4642,Z788,Z788⟩,⟨Z1765,Z5426,Z1765,Z1765⟩,⟨(R u116 Z2599 116),Z6909,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3546,Z7820,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3827,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1087,(R Z4881 u76 76),Z1087,Z1087⟩,⟨(R u7 Z1995 7),Z5676,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,Z7197,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z341 7),(R Z4064 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),(R Z4993 u14 14),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2221 108),Z6513,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u57 Z3020 57),Z7438,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z635,Z4376,Z635,Z635⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5158 u84 84),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u127 Z2441 127),Z6822,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3382,(R Z7646 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z847 65),Z4703,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,Z5476,Z1805,Z1805⟩,⟨(R u116 Z2644 116),(R Z6995 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z924,(R (R Z4754 u76 76) u84 84),Z924,Z924⟩,⟨Z1851,Z5527,Z1851,Z1851⟩,⟨(R u116 Z2706 116),Z7071,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3868,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1129,(R (R Z4917 u14 14) u84 84),Z1129,Z1129⟩,⟨Z2047,Z5794,Z2047,Z2047⟩,⟨(R u127 Z2865 127),Z7245,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z436,(R Z4114 u14 14),Z436,Z436⟩,⟨Z1341,(R Z5036 u14 14),Z1341,Z1341⟩,⟨Z2297,Z6735,Z2297,Z2297⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7506,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z705,Z4451,Z705,Z705⟩,⟨(R u1 Z1663 1),Z5227,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2504 u128 128),Z6863,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3445,Z7709,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z982,(R Z4781 u76 76),Z982,Z982⟩,⟨(R u38 Z1879 38),Z5578,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2755,Z7120,Z2755,Z2755⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3955,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z4953 u14 14),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5957,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2914,Z7301,Z2914,Z2914⟩⟩,⟨⟨Z503,(R Z4178 u84 84),Z503,Z503⟩,⟨(R u95 Z1385 95),(R Z5070 u84 84),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R Z2345 u125 125),Z6761,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u127 (R u95 Z3255 95) 127),Z7556,(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4590,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1706,Z5295,Z1706,Z1706⟩,⟨Z2556,(R Z6891 u28 28),Z2556,Z2556⟩,⟨Z3510,(R Z7754 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1070,(R Z4834 u76 76),Z1070,Z1070⟩,⟨(R u38 Z1937 38),Z5632,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u62 (R u38 Z2786 38) 62),Z7164,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4026 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1207,(R Z4974 u14 14),Z1207,Z1207⟩,⟨(R u106 Z2180 106),(R Z6311 u28 28),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2947 57),(R Z7401 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4318,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u95 Z1484 95),(R Z5115 u84 84),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2408,Z6798,Z2408,Z2408⟩,⟨Z3341,Z7607,Z3341,Z3341⟩⟩,⟨⟨(R Z808 u72 72),Z4658,(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1771,Z5431,Z1771,Z1771⟩,⟨Z2613,Z6926,Z2613,Z2613⟩,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3831,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1100,(R Z4886 u76 76),Z1100,Z1100⟩,⟨(R u71 Z2010 71),Z5681,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2831,Z7204,Z2831,Z2831⟩⟩,⟨⟨Z387,(R Z4076 u14 14),Z387,Z387⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4997 u14 14),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u108 Z2225 108),(R Z6551 u28 28),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u57 Z3033 57),(R Z7448 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z647,Z4396,Z647,Z647⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5165 u84 84),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2449,Z6831,Z2449,Z2449⟩,⟨Z3388,Z7660,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z854 65),Z4722,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1816,Z5486,Z1816,Z1816⟩,⟨(R u116 Z2648 116),Z7010,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3623⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3716,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z941,(R (R Z4760 u76 76) u84 84),Z941,Z941⟩,⟨(R u108 Z1855 108),Z5552,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 (R Z2715 u84 84) 116),Z7076,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3876,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z4923 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2064,Z5814,Z2064,Z2064⟩,⟨Z2878,(R Z7252 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4136 u84 84),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5040 u14 14),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2306,Z6741,Z2306,Z2306⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7517,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),Z4464,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1674 1),Z5235,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2515 57),Z6869,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3471,Z7718,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z4811 u76 76),Z1023,Z1023⟩,⟨Z1911,Z5584,Z1911,Z1911⟩,⟨Z2764,(R Z7131 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3978 u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1191,(R Z4959 u14 14),Z1191,Z1191⟩,⟨(R u121 Z2125 121),Z6009,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 Z2923 116),Z7326,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z518,Z4202,Z518,Z518⟩,⟨(R u90 Z1424 90),(R Z5095 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2351 62),Z6774,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3317,(R Z7578 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z775,Z4600,Z775,Z775⟩,⟨(R u106 Z1740 106),Z5304,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2584 u52 52),Z6896,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3521,(R Z7762 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3808,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1075,(R Z4843 u76 76),Z1075,Z1075⟩,⟨Z1977,Z5640,Z1977,Z1977⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7181,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4038 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1223,(R Z4979 u14 14),Z1223,Z1223⟩,⟨Z2207,Z6407,Z2207,Z2207⟩,⟨(R u121 Z2957 121),(R Z7413 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z599,Z4348,Z599,Z599⟩,⟨(R u62 Z1504 62),(R Z5125 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2427 u63 63),(R Z6808 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3355,Z7618,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z814 1),Z4678,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1779,Z5447,Z1779,Z1779⟩,⟨Z2632,Z6953,Z2632,Z2632⟩,Z3591⟩⟩,⟨⟨⟨Z141,Z3837,Z141,Z141⟩,⟨Z1108,(R Z4899 u76 76),Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z5685,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2848,(R Z7217 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u1 Z396 1),(R Z4092 u14 14),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1277 121),(R Z5021 u14 14),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2241,Z6619,Z2241,Z2241⟩,⟨(R u121 Z3047 121),Z7465,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z679,Z4408,Z679,Z679⟩,⟨Z1606,(R Z5174 u84 84),Z1606,Z1606⟩,⟨(R (R Z2477 u44 44) u64 64),Z6838,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3415,Z7668,Z3415,Z3415⟩⟩,⟨⟨Z877,(R (R Z4737 u14 14) u76 76),Z877,Z877⟩,⟨Z1822,Z5500,Z1822,Z1822⟩,⟨Z2656,Z7022,Z2656,Z2656⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R (R Z4764 u76 76) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z1859 108),Z5560,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2719,Z7089,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R Z4929 u14 14),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2081 u72 72),Z5839,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R Z2901 u52 52),Z7266,(R Z2901 u52 52),(R Z2901 u52 52)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4154 u84 84),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1369,(R Z5047 u14 14),Z1369,Z1369⟩,⟨Z2321,Z6747,Z2321,Z2321⟩,⟨(R u62 Z3183 62),(R Z7526 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z736 71),Z4486,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),Z5250,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),Z6877,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3491,(R Z7742 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,(R Z4818 u76 76),Z1046,Z1046⟩,⟨(R Z1921 u102 102),Z5592,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2770 u125 125),Z7147,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z312 7),(R Z3996 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1197,(R Z4963 u14 14),Z1197,Z1197⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6031,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u57 Z2938 57),(R Z7357 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z541 u76 76),Z4232,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1447,(R Z5102 u84 84),Z1447,Z1447⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z6783 u28 28),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3321,(R Z7589 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z779 u14 14),Z4610,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u106 Z1753 106),Z5310,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u116 Z2589 116),Z6904,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3528,Z7802,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R Z4847 u76 76),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z5650,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2809 126),Z7191,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4052 u14 14) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1232 u72 72),(R Z4986 u14 14),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R u108 Z2216 108),Z6469,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7428,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z625,Z4356,Z625,Z625⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5132 u84 84),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u127 Z2435 127),Z6813,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3373,Z7637,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z827 1),Z4686,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1791,Z5451,Z1791,Z1791⟩,⟨(R Z2637 u52 52),(R Z6982 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3596⟩⟩,⟨⟨⟨Z160,Z3858,Z160,Z160⟩,⟨Z1115,(R (R Z4907 u14 14) u84 84),Z1115,Z1115⟩,⟨(R u71 Z2023 71),Z5693,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2852,Z7224,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z415 65),(R Z4100 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1317 90),(R Z5026 u14 14),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2274 108),Z6723,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7476,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z691,Z4416,Z691,Z691⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5208,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2482,(R Z6843 u28 28),Z2482,Z2482⟩,⟨Z3425,(R Z7689 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4743 u14 14) u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5513,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u116 Z2693 116),Z7042,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3671,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R (R Z4748 u14 14) u76 76),Z917,Z917⟩,⟨Z1848,Z5524,Z1848,Z1848⟩,⟨(R u116 Z2700 116),Z7048,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z165,Z3863,Z165,Z165⟩,⟨(R Z1126 u94 94),(R (R Z4914 u14 14) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u38 Z2041 38),Z5702,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z2859 127),(R Z7238 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4108 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5032 u14 14),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 Z2285 108),Z6732,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7494,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4444,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1649,Z5220,Z1649,Z1649⟩,⟨(R u108 Z2493 108),Z6858,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3437,Z7705,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R Z4772 u76 76),Z971,Z971⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5568,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2743,Z7101,Z2743,Z2743⟩⟩,⟨⟨(R Z268 u14 14),Z3927,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1171 71),(R Z4934 u14 14),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),Z5858,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2908,Z7278,Z2908,Z2908⟩⟩,⟨⟨Z496,(R Z4171 u84 84),Z496,Z496⟩,⟨(R u95 Z1378 95),(R Z5058 u84 84),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2336,Z6757,Z2336,Z2336⟩,⟨(R u126 Z3207 126),Z7546,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4500,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),Z5255,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z6888,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3505,(R Z7749 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,(R Z4823 u76 76),Z1058,Z1058⟩,⟨(R u38 Z1931 38),Z5618,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z7158,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4018 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1203,(R Z4971 u14 14),Z1203,Z1203⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6215,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u57 Z2944 57),Z7387,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z548,Z4242,Z548,Z548⟩,⟨(R Z1471 u31 31),(R Z5110 u84 84),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2401,Z6790,Z2401,Z2401⟩,⟨Z3335,(R Z7596 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z800,Z4650,Z800,Z800⟩,⟨Z1766,Z5427,Z1766,Z1766⟩,⟨(R u116 Z2602 116),Z6910,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3547,Z7824,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3828,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z4883 u76 76),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z5677,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2826,Z7199,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z342 7),(R Z4068 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1250 57),(R Z4994 u14 14),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2222 108),(R Z6545 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u57 Z3021 57),(R Z7445 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z641,Z4386,Z641,Z641⟩,⟨(R u95 Z1591 95),(R Z5159 u84 84),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u127 Z2443 127),Z6823,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3384,(R Z7647 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z849 65),Z4710,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,Z5477,Z1813,Z1813⟩,⟨(R u116 Z2645 116),(R Z6996 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3679,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z926,(R (R Z4755 u76 76) u84 84),Z926,Z926⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5528,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2709 116),(R Z7072 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3873,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z4918 u14 14) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2055,Z5799,Z2055,Z2055⟩,⟨(R u127 Z2866 127),(R Z7249 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z440,(R Z4116 u14 14),Z440,Z440⟩,⟨Z1355,(R Z5037 u14 14),Z1355,Z1355⟩,⟨Z2299,Z6737,Z2299,Z2299⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7511,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u7 Z707 7),Z4454,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z5231,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6864,Z2507,Z2507⟩,⟨Z3446,Z7712,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4782 u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1897,Z5579,Z1897,Z1897⟩,⟨Z2757,Z7121,Z2757,Z2757⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z3974 u14 14) u76 76),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1182,(R Z4954 u14 14),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5959,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u116 Z2916 116),(R Z7310 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z512,(R Z4180 u84 84),Z512,Z512⟩,⟨(R u95 Z1386 95),(R Z5088 u84 84),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R Z2346 u125 125),Z6771,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u127 (R u95 Z3256 95) 127),Z7567,(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨Z758,Z4592,Z758,Z758⟩,⟨Z1712,Z5296,Z1712,Z1712⟩,⟨Z2560,Z6893,Z2560,Z2560⟩,⟨Z3512,(R Z7756 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1072,(R Z4835 u76 76),Z1072,Z1072⟩,⟨(R u38 Z1945 38),Z5633,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u62 Z2787 62),Z7166,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4030 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,(R Z4975 u14 14),Z1210,Z1210⟩,⟨(R (R u106 Z2187 106) u122 122),Z6329,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z2948 57),Z7404,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4322,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u95 Z1485 95),(R Z5118 u84 84),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2412,Z6799,Z2412,Z2412⟩,⟨Z3351,Z7609,Z3351,Z3351⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),Z4662,(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨Z1773,Z5436,Z1773,Z1773⟩,⟨Z2625,Z6939,Z2625,Z2625⟩,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3832,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1101,(R Z4887 u76 76),Z1101,Z1101⟩,⟨(R u71 Z2012 71),Z5682,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2832,(R Z7205 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u1 Z389 1),(R Z4086 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4998 u14 14),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2226,Z6609,Z2226,Z2226⟩,⟨(R u57 Z3034 57),(R Z7452 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z649,Z4400,Z649,Z649⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5168 u84 84),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2454,Z6832,Z2454,Z2454⟩,⟨Z3390,Z7661,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1817,Z5491,Z1817,Z1817⟩,⟨(R u116 Z2649 116),Z7011,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,(R (R Z4761 u76 76) u84 84),Z942,Z942⟩,⟨(R u116 Z1856 116),Z5555,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7077,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3877,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z4924 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2078 u72 72) u102 102),Z5818,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z2888,(R Z7254 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R Z4138 u84 84),(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5042 u14 14),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2310,Z6742,Z2310,Z2310⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7523 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4478,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1675 1),Z5240,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2518 57),Z6871,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3472,Z7720,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,(R Z4813 u76 76),Z1025,Z1025⟩,⟨Z1914,Z5589,Z1914,Z1914⟩,⟨(R Z2766 u125 125),(R Z7132 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3982 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1193,(R Z4960 u14 14),Z1193,Z1193⟩,⟨(R u121 Z2126 121),Z6011,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2928 u128 128),Z7337,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z519,Z4206,Z519,Z519⟩,⟨Z1427,(R Z5096 u84 84),Z1427,Z1427⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6779,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3318,Z7581,Z3318,Z3318⟩⟩,⟨⟨Z776,Z4602,Z776,Z776⟩,⟨Z1741,Z5305,Z1741,Z1741⟩,⟨Z2585,Z6898,Z2585,Z2585⟩,⟨Z3522,Z7797,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3809,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z4844 u76 76),Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z5641,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2800 126),Z7182,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4042 u76 76),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z4982 u14 14),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2209,(R Z6409 u28 28),Z2209,Z2209⟩,⟨(R u121 Z2961 121),Z7415,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z611,Z4350,Z611,Z611⟩,⟨(R u62 Z1509 62),(R Z5129 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u127 Z2430 127),Z6810,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3357,Z7620,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z817 1),Z4680,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,Z5448,Z1787,Z1787⟩,⟨Z2633,(R Z6961 u28 28),Z2633,Z2633⟩,Z3593⟩⟩,⟨⟨⟨Z155,Z3840,Z155,Z155⟩,⟨Z1109,(R Z4901 u76 76),Z1109,Z1109⟩,⟨(R u71 Z2019 71),Z5687,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2849 u63 63),Z7220,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4094 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R Z5022 u14 14),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6635,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u121 Z3048 121),Z7468,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z680,Z4410,Z680,Z680⟩,⟨Z1620,(R Z5175 u84 84),Z1620,Z1620⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6840 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3417,Z7673,Z3417,Z3417⟩⟩,⟨⟨Z880,(R (R Z4738 u14 14) u76 76),Z880,Z880⟩,⟨Z1825,Z5501,Z1825,Z1825⟩,⟨Z2658,Z7024,Z2658,Z2658⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R (R Z4765 u76 76) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1860 116),Z5562,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2731,Z7090,Z2731,Z2731⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3895 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z4930 u14 14),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R (R Z2082 u72 72) u102 102),Z5841,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7267,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4158 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u95 Z1372 95),(R Z5049 u14 14),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2322,Z6751,Z2322,Z2322⟩,⟨(R u62 Z3191 62),(R Z7528 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4490,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u65 Z1694 65),Z5251,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z6884,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3498,(R Z7743 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3782,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1047,(R Z4819 u76 76),Z1047,Z1047⟩,⟨(R Z1922 u102 102),Z5593,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2771 u125 125),Z7149,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3998 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1198,(R Z4964 u14 14),Z1198,Z1198⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6149,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u57 Z2939 57),Z7371,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z543 u76 76),Z4234,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1455,(R Z5103 u84 84),Z1455,Z1455⟩,⟨(R u126 Z2384 126),Z6785,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3322,(R Z7590 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z780 u14 14),Z4614,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1754,Z5419,Z1754,Z1754⟩,⟨(R u116 Z2590 116),Z6905,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3531,Z7809,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1081,(R Z4869 u76 76),Z1081,Z1081⟩,⟨(R u7 Z1990 7),Z5673,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2813 126),(R Z7192 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4054 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1233 u72 72) u84 84),(R Z4987 u14 14),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R u108 Z2217 108),Z6471,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7434 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z629,Z4358,Z629,Z629⟩,⟨(R u95 Z1584 95),(R Z5134 u84 84),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u127 Z2437 127),Z6815,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3375,Z7642,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z840 65),Z4695,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,Z5452,Z1794,Z1794⟩,⟨(R u116 Z2640 116),Z6986,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3613⟩⟩,⟨⟨⟨Z161,Z3859,Z161,Z161⟩,⟨Z1118,(R (R Z4908 u14 14) u84 84),Z1118,Z1118⟩,⟨Z2030,Z5694,Z2030,Z2030⟩,⟨(R u127 Z2853 127),Z7227,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4102 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1322 90),(R Z5027 u14 14),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2276 108),Z6724,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u121 Z3058 121),Z7478,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z693,Z4422,Z693,Z693⟩,⟨(R (R Z1632 u28 28) u64 64),Z5210,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u108 Z2485 108),(R Z6845 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3427,(R Z7690 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z4744 u14 14) u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5514,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2694 116),(R Z7043 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3658⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35592 ok35592)
