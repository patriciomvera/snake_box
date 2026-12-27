import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s18396 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8265006121918684200988) (lf 155653) (lf 155653)) (node (lf 2751766537) (lf 8634085142770878251080) (lf 2751766537) (lf 2751766537)) (node (lf 12396644405983100600336) (lf 972881985465417790) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 3359031)) (node (node (lf 42334217805837) (lf 1117002666804314152) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995960976) (lf 9150639029324633423974) (lf 105564995960976) (lf 105564995960976)) (lf 141302345490593) (lf 1026906486276390940)) (node (node (lf 10256777044238822162438) (lf 1008911876090232884) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35738356244511) (lf 855780695350951944) (lf 35738356244511) (lf 35738356244511)) (lf 130307900137643) (lf 128652189450292)) (node (node (lf 12819095707) (lf 8486403096093294919738) (lf 12819095707) (lf 12819095707)) (node (lf 127007486189767) (lf 6272631657866327261206) (lf 127007486189767) (lf 127007486189767)) (lf 17249001711) (lf 119852807913483))) (node (node (node (lf 1204363) (lf 1035913683047972892) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 8486484170782192386124) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1777753) (lf 3227975)) (node (node (lf 1187975) (lf 1008926169741606952) (lf 1187975) (lf 1187975)) (node (lf 169328347742228) (lf 1103472078994309146) (lf 169328347742228) (lf 169328347742228)) (lf 8634112179769926238370) (lf 9060384808)) (node (node (lf 14563942537) (lf 136347495612468) (lf 14563942537) (lf 14563942537)) (node (lf 1581121) (lf 7305577262904345001996) (lf 1581121) (lf 1581121)) (lf 131407411994831) (lf 102263641767994)) (node (node (lf 106113677893777) (lf 8634085135074296856634) (lf 106113677893777) (lf 106113677893777)) (node (lf 598025) (lf 7969714100451206758426) (lf 598025) (lf 598025)) (lf 2105537) (lf 136348502523990))) (node (node (node (lf 11074117765) (lf 1008900880973791272) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059277) (lf 1117012562409111636) (lf 103915460059277) (lf 103915460059277)) (lf 1794139) (lf 3539307)) (node (node (lf 139277) (lf 837764094328520748) (lf 139277) (lf 139277)) (node (lf 9076653868811560468630) (lf 134703731834954) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 127008828350631) (lf 819749693805658123)) (node (node (lf 120409073885339) (lf 7527172402059630149686) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445602264933595480224) (lf 792723703766220812) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1859795) (lf 1026926274868150283)) (node (node (lf 12013854883) (lf 1035933474257272896) (lf 12013854883) (lf 12013854883)) (node (lf 129206375243971) (lf 792727003911766052) (lf 129206375243971) (lf 129206375243971)) (lf 3162383) (lf 1035953267949748324))) (node (node (node (lf 79791760605864921497911300) (lf 900822184887795752) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702699) (lf 1117018059967332438) (lf 11879702699) (lf 11879702699)) (lf 696397) (lf 85771235426332)) (node (node (lf 12013707411) (lf 1035922479140995116) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 6125057697579801018376) (lf 102816351084699) (lf 102816351084699)) (lf 8121016361) (lf 100059182432267)) (node (node (lf 103914654638221) (lf 1008906378532274230) (lf 103914654638221) (lf 103914654638221)) (node (lf 125907840311491) (lf 6125039689778361270292) (lf 125907840311491) (lf 125907840311491)) (lf 2023655) (lf 1117002667811340360)) (node (node (lf 125355399856260) (lf 8412634141893413404744) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062962225558880396) (lf 855780697632653354) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3244321) (lf 1116978477548240924)))) (node (node (node (node (lf 286739) (lf 900805693153017884) (lf 286739) (lf 286739)) (node (lf 58827831894059) (lf 9150620998433449492552) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698569923) (lf 972888582535184458) (lf 14698569923) (lf 14698569923)) (lf 3440955)) (node (node (lf 95118293082253) (lf 1035940071326973992) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959857203) (lf 1103490769484300296) (lf 3959857203) (lf 3959857203)) (lf 140752589668512) (lf 94567328481320)) (node (node (lf 819742003734659206) (lf 1008916274136809524) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575611) (lf 891813890416492552) (lf 12953575611) (lf 12953575611)) (lf 1071986469458690218) (lf 900819990092513334)) (node (node (lf 1318945) (lf 981886979388637242) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 7453250300183650320406) (lf 4899528773) (lf 4899528773)) (lf 17248805055) (lf 125351037141003))) (node (node (node (lf 1597587) (lf 8265123215508996046876) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 8634085144969901506636) (lf 1417261) (lf 1417261)) (lf 53332287348809) (lf 3244369)) (node (node (lf 1302667) (lf 1026943867054456872) (lf 1302667) (lf 1302667)) (node (lf 101717107957927) (lf 134701986906148) (lf 101717107957927) (lf 101717107957927)) (lf 130307497681093) (lf 123154362794024)) (node (node (lf 972865490509791368) (lf 1117012562409111604) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 21475368992) (lf 6125012663782550487052) (lf 21475368992) (lf 21475368992)) (lf 16040911055) (lf 1026922976333217803)) (node (node (lf 15100813457) (lf 7527172407557188288576) (lf 15100813457) (lf 15100813457)) (node (lf 118760746303684) (lf 792727003240677402) (lf 118760746303684) (lf 118760746303684)) (lf 3195139) (lf 1035947767908483083))) (node (node (node (lf 13221798021) (lf 5637570600) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 1117015860944044116) (lf 130304007577741) (lf 130304007577741)) (lf 122610245001371) (lf 3391859)) (node (node (lf 9731940489) (lf 7527172396562072010796) (lf 9731940489) (lf 9731940489)) (node (lf 16711688377) (lf 6124949611188743929864) (lf 16711688377) (lf 16711688377)) (lf 1108016365720846502) (lf 900814492534374444)) (node (node (lf 8043492070650799079562) (lf 9150485880549023481910) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 7010528436916257636364) (lf 13356277955) (lf 13356277955)) (lf 2040053) (lf 1116998270033264704)) (node (node (lf 8338730055520019054755) (lf 8265123235300205346880) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 891809494249029668) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3326223) (lf 1053968763756265483))) (node (node (node (lf 13490069641) (lf 1035930175722176552) (lf 13490069641) (lf 13490069641)) (node (lf 11745452199) (lf 9150593986731289870426) (lf 11745452199) (lf 11745452199)) (lf 12913148743045081579550) (lf 819740903416971292)) (node (node (lf 12013756563) (lf 9150566939844758159404) (lf 12013756563) (lf 12013756563)) (node (lf 846779546229620890) (lf 6272640657369000624136) (lf 846779546229620890) (lf 846779546229620890)) (lf 827433) (lf 109960491499572)) (node (node (lf 846763051944411276) (lf 9150566945342316298294) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026932878649893058) (lf 7969714097152671875092) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 206716307161176) (lf 112159514869836)) (node (node (lf 88858040197222780681601030) (lf 1008916274136907848) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214727) (lf 130853696258090) (lf 5302214727) (lf 5302214727)) (lf 3211559) (lf 900805692213329948)))) (node (node (node (node (lf 1138821) (lf 9150485866255372320796) (lf 1138821) (lf 1138821)) (node (lf 129204361732267) (lf 1026932871938080844) (lf 129204361732267) (lf 129204361732267)) (lf 5973385237) (lf 3350935)) (node (node (lf 112711552966797) (lf 123151745450024) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 134701986709516) (lf 12282388627) (lf 12282388627)) (lf 7181492323) (lf 100059182333963)) (node (node (lf 14564139159) (lf 1117004865827602484) (lf 14564139159) (lf 14564139159)) (node (lf 12953575599) (lf 7305793433487435923464) (lf 12953575599) (lf 12953575599)) (lf 15906726117) (lf 1008906381418037302)) (node (node (lf 10805829789) (lf 1053944574500307002) (lf 10805829789) (lf 10805829789)) (node (lf 598087) (lf 891813891356016662) (lf 598087) (lf 598087)) (lf 16040845503) (lf 136348502523988))) (node (node (node (lf 2483101701) (lf 8486511165991677591580) (lf 2483101701) (lf 2483101701)) (node (lf 164929764409356) (lf 119852807929940) (lf 164929764409356) (lf 164929764409356)) (lf 66526963769429) (lf 3244383)) (node (node (lf 1433735) (lf 1035953265466703912) (lf 1433735) (lf 1433735)) (node (lf 105015642841255) (lf 1103500666968145956) (lf 105015642841255) (lf 105015642841255)) (lf 1099008066820260004) (lf 125353654517800)) (node (node (lf 1269787) (lf 1035953265466703924) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 7305604284502109274124) (lf 106115691323553) (lf 106115691323553)) (lf 1666396739890462770) (lf 1116994971229945914)) (node (node (lf 2617548835) (lf 8265042170506912530496) (lf 2617548835) (lf 2617548835)) (node (lf 118760746303624) (lf 7969741125347505913888) (lf 118760746303624) (lf 118760746303624)) (lf 3178761) (lf 1026943869403299936))) (node (node (node (lf 581639) (lf 126450682724392) (lf 581639) (lf 581639)) (node (lf 8707655931444491223180) (lf 1117019159478976596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 120410617757850) (lf 3424633)) (node (node (lf 11879456905) (lf 918828887621337132) (lf 11879456905) (lf 11879456905)) (node (lf 1414164371814629418) (lf 6124994647185017716744) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 9076870067985174806694) (lf 94567328809004)) (node (node (lf 18143888236565) (lf 8486421108292781178934) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 5682272796012252938260) (lf 13624729795) (lf 13624729795)) (lf 8121147479) (lf 109960223178824)) (node (node (lf 55528894308389) (lf 8486511185782886891584) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 828755801064947750) (lf 1679437) (lf 1679437)) (lf 3227927) (lf 1117021359777448042))) (node (node (node (lf 221195) (lf 1035933474257109032) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 9150639022727563657306) (lf 16040452263) (lf 16040452263)) (lf 15101321375) (lf 900805696709787676)) (node (node (lf 46732801187861) (lf 9150593961442522431532) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107357) (lf 7305658325498614562824) (lf 12685107357) (lf 12685107357)) (lf 991273) (lf 5637570571)) (node (node (lf 4228128799) (lf 9150593966940080570422) (lf 4228128799) (lf 4228128799)) (node (lf 1026932878448541828) (lf 1071965572898013204) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1121531563521802424) (lf 1026932871938015243)) (node (node (lf 819750800901554310) (lf 1117002666804412488) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972615) (lf 118759605272664) (lf 14966972615) (lf 14966972615)) (lf 3391789) (lf 7379517370382741323804)))) (node (node (node (node (lf 1138823) (lf 8412634117704157593628) (lf 1138823) (lf 1138823)) (node (lf 102816082649251) (lf 1008918473160179788) (lf 102816082649251) (lf 102816082649251)) (lf 52232775720983) (lf 3522881)) (node (node (lf 7527046286980775231620) (lf 136347495596072) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1387137825643986964) (lf 1103500665894404116) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15369789603) (lf 109960223064104)) (node (node (lf 12416360585) (lf 125351037141044) (lf 12416360585) (lf 12416360585)) (node (lf 12819325087) (lf 1071965572092706824) (lf 12819325087) (lf 12819325087)) (lf 15906676909) (lf 864793387331960843)) (node (node (lf 15100813471) (lf 8412697184591615311930) (lf 15100813471) (lf 15100813471)) (node (lf 598085) (lf 6125039693076896153626) (lf 598085) (lf 598085)) (lf 140753462083774) (lf 123154631229526))) (node (node (node (lf 10000343173) (lf 9150620974244193681436) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 1008926169741606996) (lf 97318390292621) (lf 97318390292621)) (lf 15101272265) (lf 3359083)) (node (node (lf 1695919) (lf 1008900880973856812) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925158) (lf 134701986955306) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1892455) (lf 136348502523944)) (node (node (lf 102815008792731) (lf 8264979114614571089974) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197695665) (lf 7010483400919983849484) (lf 141300197695665) (lf 141300197695665)) (lf 2007219) (lf 105562176651328)) (node (node (lf 11476967587) (lf 8265060184905422045248) (lf 11476967587) (lf 11476967587)) (node (lf 113813212455107) (lf 891813892027105312) (lf 113813212455107) (lf 113813212455107)) (lf 3293449) (lf 1035951068926492768))) (node (node (node (lf 1630343) (lf 100061195714600) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 1117012562409111638) (lf 1433647) (lf 1433647)) (lf 745501) (lf 3219847)) (node (node (lf 1543675923) (lf 9150503889449974857772) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559963) (lf 792718205939564552) (lf 105016045559963) (lf 105016045559963)) (lf 6913040425) (lf 1026915279751708683)) (node (node (lf 18143888187405) (lf 1026920777310175286) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 6272586620770541846548) (lf 15235375299) (lf 15235375299)) (lf 7986667575) (lf 1026930675263766600)) (node (node (lf 125905692565637) (lf 918844280784126024) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886871693) (lf 891813892429758502) (lf 130305886871693) (lf 130305886871693)) (lf 3195163) (lf 981870486713860124))) (node (node (node (lf 1269899) (lf 1008916274136809512) (lf 1269899) (lf 1269899)) (node (lf 864788446912544912) (lf 8634112177562782056544) (lf 864788446912544912) (lf 864788446912544912)) (lf 1843297) (lf 85771235786780)) (node (node (lf 85771907383428) (lf 1008906378532012084) (lf 85771907383428) (lf 85771907383428)) (node (lf 864795044787617948) (lf 1071947979906400264) (lf 864795044787617948) (lf 864795044787617948)) (lf 199018786078762) (lf 123154631229492)) (node (node (lf 10805829787) (lf 7527172404258653405242) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 7305604289999667413014) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007277) (lf 1117004866834595916)) (node (node (lf 8486322024707295297670) (lf 8265123239698251857992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 647241) (lf 972886382975057990) (lf 647241) (lf 647241)) (lf 3391797) (lf 837755298235498524))))) (node (node (node (node (node (lf 286725) (lf 8486367050803601473564) (lf 286725) (lf 286725)) (node (lf 1333088032240467976) (lf 9150593976835685220424) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5839167571) (lf 891820490707484740) (lf 5839167571) (lf 5839167571)) (lf 3408183)) (node (node (lf 80999653353768227677749252) (lf 112155823800360) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105564995944592) (lf 1103472077786349576) (lf 105564995944592) (lf 105564995944592)) (lf 140752589668568) (lf 1035913685531148316)) (node (node (lf 10256777044239291965446) (lf 918844280247222324) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11732412989545260630046) (lf 891809492369981448) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 131407411962027) (lf 136348502523956)) (node (node (lf 14966579355) (lf 9150485882748046737466) (lf 14966579355) (lf 14966579355)) (node (lf 927851487757353094) (lf 828753600967917590) (lf 927851487757353094) (lf 927851487757353094)) (lf 17249001695) (lf 119856096297044))) (node (node (node (lf 1335435) (lf 1053928081825890332) (lf 1335435) (lf 1335435)) (node (lf 8633913991695816810634) (lf 9150566957436944203852) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 53332287348821) (lf 3260743)) (node (node (lf 1302673) (lf 1026940568519524392) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 1103472079396962336) (lf 1499191) (lf 1499191)) (lf 1876069) (lf 5637472267)) (node (node (lf 14564139169) (lf 1008926169741606964) (lf 14564139169) (lf 14564139169)) (node (lf 21475369022) (lf 7969660049559096819724) (lf 21475369022) (lf 21475369022)) (lf 131407411994799) (lf 102260219002891)) (node (node (lf 123705863938193) (lf 9150593969139103825978) (lf 123705863938193) (lf 123705863938193)) (node (lf 119310502125765) (lf 792723704705744922) (lf 119310502125765) (lf 119310502125765)) (lf 17249018081) (lf 1008926172627337306))) (node (node (node (lf 13221601413) (lf 1116987273641295912) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 1026943867054456916) (lf 130303739125901) (lf 130303739125901)) (lf 52232909840411) (lf 3285391)) (node (node (lf 2214731785) (lf 8264979109117012951084) (lf 2214731785) (lf 2214731785)) (node (lf 12953526455) (lf 134704671359064) (lf 12953526455) (lf 12953526455)) (lf 131407143297191) (lf 819749699509993516)) (node (node (lf 120409073901723) (lf 900819986669961270) (lf 120409073901723) (lf 120409073901723)) (node (lf 9445602263833815416992) (lf 6272640659568023879692) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1859763) (lf 1026926277485690944)) (node (node (lf 15235080355) (lf 1053947873035190336) (lf 15235080355) (lf 15235080355)) (node (lf 129207314784459) (lf 7010528450110397169700) (lf 129207314784459) (lf 129207314784459)) (lf 3211535) (lf 1053967664244621323))) (node (node (node (lf 9740205152082650513412) (lf 918836583665713192) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879702695) (lf 8412724223781565628506) (lf 11879702695) (lf 11879702695)) (lf 696349) (lf 774704900767711243)) (node (node (lf 14161191059) (lf 1116987273641623596) (lf 14161191059) (lf 14161191059)) (node (lf 855787295844221098) (lf 6272631650169745866760) (lf 855787295844221098) (lf 855787295844221098)) (lf 6912811049) (lf 102263909990452)) (node (node (lf 720662262378037388) (lf 8265123229802647207990) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840344261) (lf 6272613642368306118676) (lf 125907840344261) (lf 125907840344261)) (lf 2023607) (lf 1117002668079775816)) (node (node (lf 125355869642884) (lf 9150503904843137646664) (lf 125355869642884) (lf 125355869642884)) (node (lf 129756131000460) (lf 891809494651682858) (lf 129756131000460) (lf 129756131000460)) (lf 3277089) (lf 7379472334386467536924)))) (node (node (node (node (lf 548883) (lf 8043681221830785957916) (lf 548883) (lf 548883)) (node (lf 58827831861283) (lf 112155958083660) (lf 58827831861283) (lf 58827831861283)) (node (lf 14698569875) (lf 7969903271426765963326) (lf 14698569875) (lf 14698569875)) (lf 3522875)) (node (node (lf 112710479126669) (lf 1117004865827602472) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959873587) (lf 1103500665089097736) (lf 3959873587) (lf 3959873587)) (lf 140752589619360) (lf 9060122664)) (node (node (lf 12416376981) (lf 1117002666804314164) (lf 12416376981) (lf 12416376981)) (node (lf 106115691372719) (lf 972878683709308936) (lf 106115691372719) (lf 106115691372719)) (lf 1071986469458493610) (lf 100064618512438)) (node (node (lf 53330676293661) (lf 1008908577555513402) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964805) (lf 101166882144278) (lf 48933166964805) (lf 48933166964805)) (lf 16577847519) (lf 126450682986507))) (node (node (node (lf 1597603) (lf 8412697168098940895260) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 9150593979034708475980) (lf 24741897609229) (lf 24741897609229)) (lf 66526963769431) (lf 3539285)) (node (node (lf 1433739) (lf 1035951066443415592) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 134702523777060) (lf 105015777091751) (lf 105015777091751)) (lf 125909316706469) (lf 123151745089547)) (node (node (lf 972878685320429716) (lf 1026943867054456884) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691421881) (lf 6272586616372495335436) (lf 106115691421881) (lf 106115691421881)) (lf 16040911023) (lf 1026922978950807610)) (node (node (lf 15101075617) (lf 900825484228100160) (lf 15101075617) (lf 15101075617)) (node (lf 972888033719779464) (lf 7969903251635556663322) (lf 972888033719779464) (lf 972888033719779464)) (lf 3285391) (lf 1053962168901124186))) (node (node (node (lf 73735) (lf 119852807651368) (lf 73735) (lf 73735)) (node (lf 103915460010125) (lf 1035953265466703956) (lf 103915460010125) (lf 103915460010125)) (lf 122060489244874) (lf 3424627)) (node (node (lf 10805715085) (lf 900814489111822380) (lf 10805715085) (lf 10805715085)) (node (lf 136352328261814) (lf 792710509358055432) (lf 136352328261814) (lf 136352328261814)) (lf 1071983720075411622) (lf 900814492802809900)) (node (node (lf 8043618172539944263818) (lf 918834385179476022) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13624713411) (lf 101166882062348) (lf 13624713411) (lf 13624713411)) (lf 2007269) (lf 918844284206678088)) (node (node (lf 1351717) (lf 8412697187890150195264) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 972874287541846052) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3195157) (lf 1117019160485757030))) (node (node (node (lf 900799099506311300) (lf 900825483422728232) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226795) (lf 8486529214475047567450) (lf 12819226795) (lf 12819226795)) (lf 123710025195727) (lf 837755301926486044)) (node (node (lf 14161240211) (lf 8412724198492798189612) (lf 14161240211) (lf 14161240211)) (node (lf 855786745484361882) (lf 792724803009429512) (lf 855786745484361882) (lf 855786745484361882)) (lf 8120999977) (lf 112155286732811)) (node (node (lf 846764701413179532) (lf 8412724203990356328502) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 918844288368394372) (lf 6272640663966070390804) (lf 918844288368394372) (lf 918844288368394372)) (lf 1153058410315284696) (lf 981896874993221643)) (node (node (lf 88859811084653856798556166) (lf 1026930672914825288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 972878685991010346) (lf 13893198023) (lf 13893198023)) (lf 3309863) (lf 85767544537116)))) (node (node (node (node (lf 1204357) (lf 918820091528314908) (lf 1204357) (lf 1204357)) (node (lf 102815948431523) (lf 1035940071327039564) (lf 102815948431523) (lf 102815948431523)) (lf 48933972254741) (lf 3375425)) (node (node (lf 6346382602072256233604) (lf 125351037141032) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824099) (lf 1103466581033435156) (lf 12550824099) (lf 12550824099)) (lf 15504023779) (lf 102263641554984)) (node (node (lf 10805747849) (lf 5772050484) (lf 10805747849) (lf 10805747849)) (node (lf 12953575583) (lf 7453376393276635529224) (lf 12953575583) (lf 12953575583)) (lf 15906726093) (lf 1026920777309929483)) (node (node (lf 106113677910173) (lf 1116994970223018042) (lf 106113677910173) (lf 106113677910173)) (node (lf 4899528713) (lf 972878684648833046) (lf 4899528713) (lf 4899528713)) (lf 140753999085790) (lf 136347495596043))) (node (node (node (lf 1409392645) (lf 8634085118581622439964) (lf 1409392645) (lf 1409392645)) (node (lf 1351104630041640972) (lf 123151745466452) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 66526426865737) (lf 3318163)) (node (node (lf 1695879) (lf 1117018059967332392) (lf 1695879) (lf 1695879)) (node (lf 100617327796375) (lf 134701986922534) (lf 100617327796375) (lf 100617327796375)) (lf 1099004218327990436) (lf 126452897726504)) (node (node (lf 50031738724379) (lf 1117018059967332404) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557171377) (lf 7969687071156861091852) (lf 106115557171377) (lf 106115557171377)) (lf 2023669) (lf 1116994971498381370)) (node (node (lf 2885984291) (lf 8412616123096857378880) (lf 2885984291) (lf 2885984291)) (node (lf 118760746287240) (lf 792727003643330592) (lf 118760746287240) (lf 118760746287240)) (lf 3211529) (lf 1026943867054456843))) (node (node (node (lf 1122439) (lf 136347495333928) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486540) (lf 1117021358502264916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 794715) (lf 3449251)) (node (node (lf 11879587985) (lf 8043699245025388494892) (lf 11879587985) (lf 11879587985)) (node (lf 1414164371814629402) (lf 7305586267904576503816) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 843877) (lf 94567328825388)) (node (node (lf 18143888236557) (lf 9150503894947532996662) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 7305586274501646270484) (lf 14161600707) (lf 14161600707)) (lf 8121147447) (lf 109960491614280)) (node (node (lf 55528894341157) (lf 8634085138372831739968) (lf 55528894341157) (lf 55528894341157)) (node (lf 5167996941) (lf 101166882275366) (lf 5167996941) (lf 5167996941)) (lf 3277079) (lf 900805692213231644))) (node (node (node (lf 352267) (lf 109956800512040) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 8486529217773582450784) (lf 16040583343) (lf 16040583343)) (lf 14967070927) (lf 918820095219302428)) (node (node (lf 10182981046450943836164) (lf 9150611975841031946284) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953559213) (lf 7453232278088559411208) (lf 12953559213) (lf 12953559213)) (lf 598057) (lf 9328820276)) (node (node (lf 2080595991) (lf 9150620988537844842550) (lf 2080595991) (lf 2080595991)) (node (lf 1026932878649892996) (lf 7969903248337021779988) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 2105589) (lf 1035940071326973963)) (node (node (lf 1035923583015338118) (lf 981894675970048072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714439) (lf 15973417136) (lf 16040714439) (lf 16040714439)) (lf 3440941) (lf 819740899725983772)))) (node (node (node (node (lf 1204359) (lf 981870486714220572) (lf 1204359) (lf 1204359)) (node (lf 129205167055019) (lf 1117004865827684428) (lf 129205167055019) (lf 129205167055019)) (lf 48934106488855) (lf 3547567)) (node (node (lf 647215) (lf 123151745466408) (lf 647215) (lf 647215)) (node (lf 169328347856932) (lf 1103472078725873686) (lf 169328347856932) (lf 169328347856932)) (lf 15772475619) (lf 109960491499560)) (node (node (lf 14563844233) (lf 128649974677556) (lf 14563844233) (lf 14563844233)) (node (lf 12819292335) (lf 6124985642184786214924) (lf 12819292335) (lf 12819292335)) (lf 15906480301) (lf 900822189115768890)) (node (node (lf 10805813393) (lf 9150566947541339553850) (lf 10805813393) (lf 10805813393)) (node (lf 4899512329) (lf 6272613645666841002010) (lf 4899512329) (lf 4899512329)) (lf 135255903944894) (lf 125351037157387))) (node (node (node (lf 11074084997) (lf 900814488306286632) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577771) (lf 1026940568519524436) (lf 130304007577771) (lf 130304007577771)) (lf 16711950553) (lf 3391851)) (node (node (lf 7600842271574581133446) (lf 1116987273641361452) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651925142) (lf 16443179184) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6913024071) (lf 136348770959400)) (node (node (lf 120407194837147) (lf 8412553067204515938358) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197695649) (lf 7305631306099873546252) (lf 141300197695649) (lf 141300197695649)) (lf 2023651) (lf 981890280943468608)) (node (node (lf 12013838499) (lf 981890277923520576) (lf 12013838499) (lf 12013838499)) (node (lf 120410416455883) (lf 6272640672762163413028) (lf 120410416455883) (lf 120410416455883)) (lf 3178765) (lf 1053965467436007520))) (node (node (node (lf 1122313) (lf 1008906378532012072) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 1026943867054456918) (lf 3154468903) (lf 3154468903)) (lf 794709) (lf 3416479)) (node (node (lf 1812111379) (lf 981879282807242796) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276715) (lf 7305604282303086018568) (lf 105015911276715) (lf 105015911276715)) (lf 991335) (lf 1035922481624170540)) (node (node (lf 88521223397517) (lf 1035927976699134006) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 7010456383720266088468) (lf 1613893) (lf 1613893)) (lf 2040055) (lf 1026930675532202056)) (node (node (lf 94569074278532) (lf 918844280918343752) (lf 94569074278532) (lf 94569074278532)) (node (lf 129756131049668) (lf 909828290939273254) (lf 129756131049668) (lf 129756131049668)) (lf 3277083) (lf 1008892084880736284))) (node (node (node (lf 1400971) (lf 1026930672914726952) (lf 1400971) (lf 1400971)) (node (lf 105564995961004) (lf 9150621011627589025888) (lf 105564995961004) (lf 105564995961004)) (lf 794657) (lf 981870486713761803)) (node (node (lf 1237015) (lf 102260219002932) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 792727002032717832) (lf 1564735) (lf 1564735)) (lf 199018785882154) (lf 125351036878859)) (node (node (lf 12819112095) (lf 900822185693216826) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768226848774) (lf 7453178242589612261398) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2007229) (lf 1117004867103031372)) (node (node (lf 22542605918217) (lf 8412697192288196706376) (lf 22542605918217) (lf 22542605918217)) (node (lf 630857) (lf 130855172702278) (lf 630857) (lf 630857)) (lf 3424565) (lf 8264979100320919928860))))) (node (node (node (node (node (lf 155659) (lf 7527172387765978988572) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 8486529204579442917448) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 972886383511928902) (lf 6107603027) (lf 6107603027)) (lf 3359035)) (node (node (lf 81000833945388945089052676) (lf 112155958018088) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 134701986676744) (lf 1466419) (lf 1466419)) (lf 123709958062240) (lf 1053928084040663068)) (node (node (lf 12282159251) (lf 109956800512052) (lf 12282159251) (lf 12282159251)) (node (lf 106115691405495) (lf 972874285662797832) (lf 106115691405495) (lf 106115691405495)) (lf 131407411765419) (lf 136348770959412)) (node (node (lf 14966579351) (lf 918836584202731578) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 7969741119849947774998) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 17249001663) (lf 123154362794068))) (node (node (node (lf 1597579) (lf 1116978477548601372) (lf 1597579) (lf 1597579)) (node (lf 8633913990596238000266) (lf 8412724216084984234060) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 48934106603593) (lf 3342663)) (node (node (lf 1433745) (lf 1035947767908483112) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 134701986873376) (lf 34638307581975) (lf 34638307581975)) (lf 6778560549) (lf 9328820264)) (node (node (lf 14564139145) (lf 1035947767908483124) (lf 14564139145) (lf 14564139145)) (node (lf 175926223028256) (lf 5682272791614206427148) (lf 175926223028256) (lf 175926223028256)) (lf 16040943823) (lf 102263910203450)) (node (node (lf 123708011454621) (lf 8486529196882861523002) (lf 123708011454621) (lf 123708011454621)) (node (lf 110514274869385) (lf 6272640667264605274138) (lf 110514274869385) (lf 110514274869385)) (lf 17249018049) (lf 1026940568519524363))) (node (node (node (lf 11074183301) (lf 109955995041832) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511141) (lf 1035951066443415636) (lf 103915728511141) (lf 103915728511141)) (lf 122610245066955) (lf 3482023)) (node (node (lf 139273) (lf 864785692092792876) (lf 139273) (lf 139273)) (node (lf 136902151184567) (lf 16443621552) (lf 136902151184567) (lf 136902151184567)) (lf 135805189808295) (lf 837764092583575563)) (node (node (lf 120409073868947) (lf 8043681236124437119030) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 828753600296828940) (lf 4765294659) (lf 4765294659)) (lf 1728691) (lf 1035933474257109003)) (node (node (lf 12013887651) (lf 1116998268757901376) (lf 12013887651) (lf 12013887651)) (node (lf 129206509461699) (lf 101166882258980) (lf 129206509461699) (lf 129206509461699)) (lf 3244303) (lf 1117018060974129252))) (node (node (node (lf 9740205152083120300038) (lf 102260219002920) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12819243183) (lf 8486511200076538052698) (lf 12819243183) (lf 12819243183)) (lf 630813) (lf 774704907143184412)) (node (node (lf 10403111059) (lf 1008900880974135340) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844221082) (lf 792723703497785352) (lf 855787295844221082) (lf 855787295844221082)) (lf 991333) (lf 105557411659787)) (node (node (lf 846764701413228692) (lf 8412697182392592056374) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 125907571875973) (lf 7010483405318030360596) (lf 125907571875973) (lf 125907571875973)) (lf 16577781943) (lf 112155823800331)) (node (node (lf 1368103) (lf 109956934828104) (lf 1368103) (lf 1368103)) (node (lf 647243) (lf 909823893161197610) (lf 647243) (lf 647243)) (lf 3309861) (lf 774704903452196892)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265042150715703230492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 981896874993287244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119860928987282) (lf 1071967775276744774) (lf 119860928987282) (lf 119860928987282)) (lf 3211583)) (node (node (lf 112711552868493) (lf 5772050472) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550856883) (lf 1103466580496564236) (lf 12550856883) (lf 12550856883)) (lf 1859683) (lf 3489988619)) (node (node (lf 12416458903) (lf 112155823800372) (lf 12416458903) (lf 12416458903)) (node (lf 106115691372703) (lf 7305766411889671651336) (lf 106115691372703) (lf 106115691372703)) (lf 1062978719843958954) (lf 100064886947894)) (node (node (lf 10625612834976808796176) (lf 1026922976333430842) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4899528773) (lf 972874286602321942) (lf 4899528773) (lf 4899528773)) (lf 16577847487) (lf 128652189450324))) (node (node (node (lf 7158066364012550996100) (lf 9150566931048665137180) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351104630041640972) (lf 9150611993433217990732) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 66526426882121) (lf 3359063)) (node (node (lf 1695883) (lf 1053965465221333032) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 1103490771363348516) (lf 105015777091735) (lf 105015777091735)) (lf 130307497435301) (lf 125353386082344)) (node (node (lf 972878684649324680) (lf 1053965465221333044) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691389105) (lf 792718206208000012) (lf 106115691389105) (lf 106115691389105)) (lf 1076488969238724782) (lf 1035930175722176523)) (node (node (lf 123708011454609) (lf 900825484362317888) (lf 123708011454609) (lf 123708011454609)) (node (lf 110514207752328) (lf 6272631663363885400096) (lf 110514207752328) (lf 110514207752328)) (lf 3350935) (lf 1117012562409111563))) (node (node (node (lf 188423) (lf 123151745187880) (lf 188423) (lf 188423)) (node (lf 6936768500368374268044) (lf 1053967664244621396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 122060489244826) (lf 3252619)) (node (node (lf 11879456909) (lf 8043681230626878980140) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 7305541231908302716936) (lf 1531963) (lf 1531963)) (lf 1108012517094375590) (lf 918828887084204043)) (node (node (lf 8043618172539877081226) (lf 8043699250522946633782) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161584323) (lf 130853696012300) (lf 14161584323) (lf 14161584323)) (lf 2023543) (lf 109960223162440)) (node (node (lf 29140078370853) (lf 9150566950839874437184) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478226456714) (lf 7969849213937586257956) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3162391) (lf 1117019159478976523))) (node (node (node (lf 1138699) (lf 105558753935400) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 9150612001129799385178) (lf 16040452267) (lf 16040452267)) (lf 15101321435) (lf 864776899690758172)) (node (node (lf 7748434236364146507923) (lf 8486511174787770613804) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559227) (lf 7010510420318724866056) (lf 12953559227) (lf 12953559227)) (lf 6778593321) (lf 112159514787892)) (node (node (lf 2214846491) (lf 8486511180285328752694) (lf 2214846491) (lf 2214846491)) (node (lf 8412634141899923931268) (lf 891813891221798932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1153058410315284664) (lf 981896878281670732)) (node (node (lf 127005875298467) (lf 1035937872303784008) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966972619) (lf 7969903260431649685546) (lf 14966972619) (lf 14966972619)) (lf 3457321) (lf 1008892084880834588)))) (node (node (node (node (lf 1335429) (lf 8043699236229295472668) (lf 1335429) (lf 1335429)) (node (lf 129204227498147) (lf 1053954470104957004) (lf 129204227498147) (lf 129204227498147)) (lf 5704818709) (lf 3408193)) (node (node (lf 7526974222789667537028) (lf 126450682986536) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824083) (lf 1103472078591655956) (lf 12550824083) (lf 12550824083)) (lf 15772459235) (lf 102258474024971)) (node (node (lf 12416458901) (lf 119852807913524) (lf 12416458901) (lf 12416458901)) (node (lf 12819325111) (lf 7969885227341442498568) (lf 12819325111) (lf 12819325111)) (lf 15906726061) (lf 1053942377691824182)) (node (node (lf 123705863954589) (lf 1008908577555529786) (lf 123705863954589) (lf 123705863954589)) (node (lf 4899528713) (lf 7305766419586253045782) (lf 4899528713) (lf 4899528713)) (lf 140753999085758) (lf 136348770959444))) (node (node (node (lf 4630683653) (lf 9150593952646429409308) (lf 4630683653) (lf 4630683653)) (node (lf 164929764360204) (lf 125351037157460) (lf 164929764360204) (lf 164929764360204)) (lf 66526963769417) (lf 3391845)) (node (node (lf 1433759) (lf 1117019159478976552) (lf 1433759) (lf 1433759)) (node (lf 105015642742935) (lf 134702523793446) (lf 105015642742935) (lf 105015642742935)) (lf 9003074083391570215076) (lf 126453166161960)) (node (node (lf 85231410240267290920763402) (lf 1117019159478976564) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557171361) (lf 6125039685380314759180) (lf 106115557171361) (lf 106115557171361)) (lf 2007267) (lf 900825487650652224)) (node (node (lf 2886000675) (lf 9150485886046581620800) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 891809493980594208) (lf 1663051) (lf 1663051)) (lf 3227913) (lf 1035951068658057312))) (node (node (node (lf 1237127) (lf 900819985864507432) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 1008926169741606998) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 745557) (lf 3539321)) (node (node (lf 792721505079361672) (lf 8265060173910305767468) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1414164371814563866) (lf 6051225685288554807304) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8121016421) (lf 981879282806915083)) (node (node (lf 15944730714125) (lf 981884780365381686) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 7453160227091591118868) (lf 15235342531) (lf 15235342531)) (lf 7986798679) (lf 981894678989979720)) (node (node (lf 88255274378863047984037892) (lf 9150593972437638709312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5167947789) (lf 891809494383247398) (lf 5167947789) (lf 5167947789)) (lf 3293463) (lf 918820090991149084))) (node (node (node (lf 614411) (lf 109956934729768) (lf 614411) (lf 614411)) (node (lf 106114751783085) (lf 8634103170363527299168) (lf 106114751783085) (lf 106114751783085)) (lf 14967070879) (lf 85770967351324)) (node (node (lf 10537312403) (lf 9150620983040286703660) (lf 10537312403) (lf 10537312403)) (node (lf 12953559197) (lf 7969741112153366380552) (lf 12953559197) (lf 12953559197)) (lf 1925227) (lf 119852807651339)) (node (node (lf 4228112411) (lf 864793388674187322) (lf 4228112411) (lf 4228112411)) (node (lf 56630687899719) (lf 5903651740395191353366) (lf 56630687899719) (lf 56630687899719)) (lf 2105581) (lf 1035940073810214988)) (node (node (lf 1035927981061849222) (lf 1008916274136924232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040845519) (lf 130854635831358) (lf 16040845519) (lf 16040845519)) (lf 3457325) (lf 8264961085922410414108)))) (node (node (node (node (lf 1335431) (lf 1008892084881096732) (lf 1335431) (lf 1335431)) (node (lf 129205167022243) (lf 8265123241897275113548) (lf 129205167022243) (lf 129205167022243)) (lf 52232641372183) (lf 3195205)) (node (node (lf 81605370723245044590002182) (lf 125351037157416) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328347856916) (lf 134701986791446) (lf 169328347856916) (lf 169328347856916)) (lf 15504007331) (lf 112159246352424)) (node (node (lf 14564139157) (lf 136347495596084) (lf 14564139157) (lf 14564139157)) (node (lf 12819292319) (lf 6272559594774731063308) (lf 12819292319) (lf 12819292319)) (lf 1067481769849749676) (lf 918836583665713163)) (node (node (lf 12953329821) (lf 8412724206189379584058) (lf 12953329821) (lf 12953329821)) (node (lf 729161) (lf 7010483408616565243930) (lf 729161) (lf 729161)) (lf 2105593) (lf 125353654517846))) (node (node (node (lf 13221568645) (lf 918828887084204072) (lf 13221568645) (lf 13221568645)) (node (lf 103915460059301) (lf 1035947767908483156) (lf 103915460059301) (lf 103915460059301)) (lf 16711885001) (lf 3441003)) (node (node (lf 1140957193) (lf 819749695819005996) (lf 1140957193) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 134703329181764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6912794663) (lf 94561490010123)) (node (node (lf 102814874558611) (lf 8486340043499488362550) (lf 102814874558611) (lf 102814874558611)) (node (lf 9445602264933595545776) (lf 7969714092754625363980) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2023635) (lf 981890277923356683)) (node (node (lf 15235063971) (lf 1008911876090396736) (lf 15235063971) (lf 15235063971)) (node (lf 129206509478091) (lf 792724804888477732) (lf 129206509478091) (lf 129206509478091)) (lf 3195149) (lf 1117015861950873696))) (node (node (node (lf 9740061023700435124228) (lf 1026920777309929512) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228243499) (lf 1053965465221333078) (lf 4228243499) (lf 4228243499)) (lf 794701) (lf 3383707)) (node (node (lf 1812127763) (lf 1008900880974118956) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276699) (lf 6125039683181291503624) (lf 105015911276699) (lf 105015911276699)) (lf 843849) (lf 1053936877918584843)) (node (node (lf 103914654638235) (lf 1053942375477051446) (lf 103914654638235) (lf 103914654638235)) (node (lf 97926681115943860034904068) (lf 7305604288900155785236) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 16712130791) (lf 1035937874518523976)) (node (node (lf 125355869642914) (lf 8043699260418551283784) (lf 125355869642914) (lf 125355869642914)) (node (lf 112713499443340) (lf 130854233096230) (lf 112713499443340) (lf 112713499443340)) (lf 3293467) (lf 1026906483658653724))) (node (node (node (lf 1663115) (lf 1035937872303685672) (lf 1663115) (lf 1663115)) (node (lf 97318457409680) (lf 9150639026026098540640) (lf 97318457409680) (lf 97318457409680)) (lf 6510288929) (lf 981870490002604060)) (node (node (lf 10256632915856606773254) (lf 1008908577555300404) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356244535) (lf 7305676339897124077576) (lf 35738356244535) (lf 35738356244535)) (lf 1630361895557480490) (lf 125353654517812)) (node (node (lf 14966595743) (lf 8043681238323460374586) (lf 14966595743) (lf 14966595743)) (node (lf 113812943986883) (lf 792721505414021142) (lf 113812943986883) (lf 113812943986883)) (lf 1941693) (lf 9060401236)) (node (node (lf 2751782949) (lf 9150566955237920948296) (lf 2751782949) (lf 2751782949)) (node (lf 794701) (lf 130856380661848) (lf 794701) (lf 794701)) (lf 3473717) (lf 7379562406379015110684))))) (node (node (node (node (node (lf 548875) (lf 900805693018800156) (lf 548875) (lf 548875)) (node (lf 58827831877675) (lf 9150611991234194735176) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 130855172767814) (lf 6107619411) (lf 6107619411)) (lf 3391803)) (node (node (lf 81000834017446539126980612) (lf 1008918473160097832) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 134702523547656) (lf 3691421747) (lf 3691421747)) (lf 1153045214564909216) (lf 1116978478823964700)) (node (node (lf 12282224791) (lf 981894675969933364) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405471) (lf 882806691161735176) (lf 106115691405471) (lf 106115691405471)) (lf 1071986469458690250) (lf 864791188308672523)) (node (node (lf 14966841503) (lf 8265060181606887161914) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 7305676347593705472022) (lf 1646665) (lf 1646665)) (lf 17248936159) (lf 123154631229524))) (node (node (node (lf 1335443) (lf 1116978477548617756) (lf 1335443) (lf 1335443)) (node (lf 8633913991695749628042) (lf 8486511192379956658252) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 66526426882133) (lf 3195211)) (node (node (lf 1695889) (lf 1117012562409111592) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578662) (lf 1103475378200330276) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1603336999258325028) (lf 119856096297000)) (node (node (lf 828750302433935496) (lf 1053962166686400564) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 175926223028256) (lf 6272568601973985820684) (lf 175926223028256) (lf 175926223028256)) (lf 16040943791) (lf 981886979388424203)) (node (node (lf 12953329809) (lf 9150620990736868098106) (lf 12953329809) (lf 12953329809)) (node (lf 119310502109321) (lf 828753601236353050) (lf 119310502109321) (lf 119310502109321)) (lf 17248821441) (lf 1026940571136852058))) (node (node (node (lf 13221666949) (lf 112155286732840) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 1053965465221333076) (lf 97318390243469) (lf 97318390243469)) (lf 122610245066907) (lf 3359091)) (node (node (lf 270353) (lf 8265006130714777223212) (lf 270353) (lf 270353)) (node (lf 16711622839) (lf 134706148081752) (lf 16711622839) (lf 16711622839)) (lf 1108016365720846534) (lf 864785690750451723)) (node (node (lf 6862900449933387776138) (lf 8265042165009354391606) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 792727002301153292) (lf 5033746499) (lf 5033746499)) (lf 1108019663920054450) (lf 1035933476740448320)) (node (node (lf 15235113123) (lf 1008911876090413120) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 855780697230000164) (lf 129207314768067) (lf 129207314768067)) (lf 3260687) (lf 1117018061242564708))) (node (node (node (lf 13490004101) (lf 1008908577555300392) (lf 13490004101) (lf 13490004101)) (node (lf 16040468655) (lf 8634085152666482901082) (lf 16040468655) (lf 16040468655)) (lf 1826911) (lf 85771235524636)) (node (node (lf 14161207443) (lf 8265123224305089069100) (lf 14161207443) (lf 14161207443)) (node (lf 855787295844155546) (lf 7305649318299359805448) (lf 855787295844155546) (lf 855787295844155546)) (lf 827465) (lf 109960223064116)) (node (node (lf 846764701413228684) (lf 8486484158687564480566) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 125907840311429) (lf 7305631310497920057364) (lf 125907840311429) (lf 125907840311429)) (lf 2039929) (lf 112159514853452)) (node (node (lf 56628540153895) (lf 981894675970031688) (lf 56628540153895) (lf 56628540153895)) (node (lf 647239) (lf 972874287944499242) (lf 647239) (lf 647239)) (lf 3162407) (lf 8264916049926136627228)))) (node (node (node (node (lf 1106053) (lf 8412616103305648078876) (lf 1106053) (lf 1106053)) (node (lf 102816082665643) (lf 1008918473160163404) (lf 102816082665643) (lf 102816082665643)) (lf 5973385285) (lf 3309887)) (node (node (lf 112710479093893) (lf 119852807913512) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388643) (lf 1103472078054785036) (lf 12282388643) (lf 12282388643)) (lf 7181475939) (lf 9328558120)) (node (node (lf 12416376969) (lf 1008918473160097844) (lf 12416376969) (lf 12416376969)) (node (lf 12953575607) (lf 7969849198544423469064) (lf 12953575607) (lf 12953575607)) (lf 1071985919098699946) (lf 100061329932299)) (node (node (lf 10625756950164884652048) (lf 1035930175722389562) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5973286983) (lf 130853696094230) (lf 5973286983) (lf 5973286983)) (lf 16577716415) (lf 136347495596039))) (node (node (node (lf 872488965) (lf 8412724189696705167388) (lf 872488965) (lf 872488965)) (node (lf 164929764409380) (lf 9150621000632472748108) (lf 164929764409380) (lf 164929764409380)) (lf 53332287332425) (lf 3211615)) (node (node (lf 1302663) (lf 1117015860944044072) (lf 1302663) (lf 1302663)) (node (lf 135802102669479) (lf 1103492970386636836) (lf 135802102669479) (lf 135802102669479)) (lf 1099008066820260036) (lf 125351036780555)) (node (node (lf 972878685320429704) (lf 1117015860944044084) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691389089) (lf 7010456379322219577356) (lf 106115691389089) (lf 106115691389089)) (lf 974899) (lf 1035930178205564986)) (node (node (lf 8265006124671624773776) (lf 8043681241621995257920) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 972888033719779464) (lf 6272640670563140157472) (lf 972888033719779464) (lf 972888033719779464)) (lf 3383707) (lf 1117012563684425818))) (node (node (node (lf 319495) (lf 125351036878888) (lf 319495) (lf 319495)) (node (lf 8707709976289488486564) (lf 1117018059967332436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 122060489179290) (lf 3408249)) (node (node (lf 10805715081) (lf 8265042159511796252716) (lf 10805715081) (lf 10805715081)) (node (lf 34638576050203) (lf 7305577260705321746440) (lf 34638576050203) (lf 34638576050203)) (lf 1108016365720617126) (lf 94563637493771)) (node (node (lf 1286173) (lf 8265060179407863906358) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 891813890684928012) (lf 15235326147) (lf 15235326147)) (lf 8121147495) (lf 109960491597896)) (node (node (lf 55528357437477) (lf 8412724209487914467392) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058124478159274122) (lf 792727004045983782) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3211543) (lf 1117019160754192486))) (node (node (node (lf 106507) (lf 1008911876090232872) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 9150621008329054142554) (lf 12819226791) (lf 12819226791)) (lf 15101321423) (lf 900805696441352220)) (node (node (lf 1220629) (lf 8634085127377715462188) (lf 1220629) (lf 1220629)) (node (lf 12685107373) (lf 7231871349203642138632) (lf 12685107373) (lf 12685107373)) (lf 991305) (lf 9060384820)) (node (node (lf 2214846487) (lf 8634085132875273601078) (lf 2214846487) (lf 2214846487)) (node (lf 1026930679425286276) (lf 1071961174851436564) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9445854497302812229816) (lf 1008918476045942860)) (node (node (lf 127005875364007) (lf 1053952271081701448) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040714443) (lf 104465954111550) (lf 16040714443) (lf 16040714443)) (lf 3195179) (lf 1053928081825628188)))) (node (node (node (node (lf 1597573) (lf 8265060165114212745244) (lf 1597573) (lf 1597573)) (node (lf 129205167038635) (lf 1117004865827668044) (lf 129205167038635) (lf 129205167038635)) (lf 12544182333624451366932) (lf 3440961)) (node (node (lf 7527046280383705464964) (lf 128649974677544) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 837769598262853778) (lf 134701986775060) (lf 837769598262853778) (lf 837769598262853778)) (lf 15369789635) (lf 102263909990440)) (node (node (lf 14563942549) (lf 123151745450036) (lf 14563942549) (lf 14563942549)) (node (lf 12819325103) (lf 8191246156226359771144) (lf 12819325103) (lf 12819325103)) (lf 15906676941) (lf 1116992772475125814)) (node (node (lf 12953329823) (lf 8265123232001670463546) (lf 12953329823) (lf 12953329823)) (node (lf 5973286981) (lf 7453340372176197894166) (lf 5973286981) (lf 5973286981)) (lf 140753998954686) (lf 123154362794070))) (node (node (node (lf 9463472261) (lf 9150611967044938924060) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 136347495612500) (lf 97318390292645) (lf 97318390292645)) (lf 136904298930377) (lf 3457381)) (node (node (lf 1695903) (lf 94563637559340) (lf 1695903) (lf 1695903)) (node (lf 7010591510958326464662) (lf 1103500667102363686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1099008066820014244) (lf 128652189450280)) (node (node (lf 85232590957989897410068490) (lf 837769591886659638) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288670369) (lf 6272613637970259607564) (lf 106115288670369) (lf 106115288670369)) (lf 2007251) (lf 918839882200645643)) (node (node (lf 11208532131) (lf 918839882737614912) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 130853696176160) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3260681) (lf 1035951066443415563))) (node (node (node (lf 1368199) (lf 918834384642424872) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 1026940568519524438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 745549) (lf 3187075)) (node (node (lf 1204243) (lf 8486421102795223040044) (lf 1204243) (lf 1204243)) (node (lf 1414162721943142426) (lf 6125012661583527231496) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 6913040457) (lf 1008900883859898412)) (node (node (lf 1946378253) (lf 1008906378532257846) (lf 1946378253) (lf 1946378253)) (node (lf 14161633475) (lf 6125012668180596998164) (lf 14161633475) (lf 14161633475)) (lf 7986798647) (lf 1008916276754251848)) (node (node (lf 125905692565667) (lf 9150620994035402981440) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 855785095410728998) (lf 112713566560397) (lf 112713566560397)) (lf 3326231) (lf 85767544438812))) (node (node (node (lf 1155211) (lf 981894675969933352) (lf 1155211) (lf 1155211)) (node (lf 106114751766673) (lf 9150612004428334268512) (lf 106114751766673) (lf 106114751766673)) (lf 1008928926708908190) (lf 85767544340491)) (node (node (lf 10537312389) (lf 100061195714612) (lf 10537312389) (lf 10537312389)) (node (lf 12684992669) (lf 8191102041038283653128) (lf 12684992669) (lf 12684992669)) (lf 199018786078794) (lf 119856096297012)) (node (node (lf 4228112407) (lf 8265006138411358617658) (lf 4228112407) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 7010456384819777716246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2105533) (lf 1053954472319729740)) (node (node (lf 1035927981531652230) (lf 1117002666804428872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6510207049) (lf 130855038484548) (lf 6510207049) (lf 6510207049)) (lf 3375413) (lf 8486322014807327686684)))) (node (node (node (node (lf 1597575) (lf 1026906483659014172) (lf 1597575) (lf 1597575)) (node (lf 6862972516324592599178) (lf 8412697194487219961932) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 103367511432038939215151174) (lf 3162439)) (node (node (lf 1187979) (lf 136347495612456) (lf 1187979) (lf 1187979)) (node (lf 1387137825643986964) (lf 1103469879971020826) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15772442819) (lf 112159514787880)) (node (node (lf 12416458889) (lf 123151745466420) (lf 12416458889) (lf 12416458889)) (node (lf 7084410014100092207262) (lf 7010429357724455305228) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 16040943847) (lf 918836587893719098)) (node (node (lf 15100813469) (lf 8486511182484352008250) (lf 15100813469) (lf 15100813469)) (node (lf 5973286921) (lf 7305631313796454940698) (lf 5973286921) (lf 5973286921)) (lf 2105569) (lf 126450683002891))) (node (node (node (lf 10000375941) (lf 94563637493800) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 1053962166686400596) (lf 95119232770189) (lf 95119232770189)) (lf 136354476007624) (lf 3457387)) (node (node (lf 2214731789) (lf 8264961094718503436332) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651826838) (lf 134703463399494) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 131407143526567) (lf 94567328546860)) (node (node (lf 120407060603027) (lf 8486367065097252634678) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602264933595545760) (lf 6272631652368769122316) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 2023603) (lf 1008911878707740736)) (node (node (lf 11476983971) (lf 1026926274868314176) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 7969741127546529169444) (lf 120410282221763) (lf 120410282221763)) (lf 3244301) (lf 1117015862219309152))) (node (node (node (lf 9740205138888510980100) (lf 1035927976698888232) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 1117015860944044118) (lf 4228243495) (lf 4228243495)) (lf 794653) (lf 126452897726475)) (node (node (lf 10403094675) (lf 1026915279752036396) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 7305631303900850290696) (lf 105015911211163) (lf 105015911211163)) (lf 843817) (lf 1116987274916986924)) (node (node (lf 103914654638229) (lf 1116992771199762486) (lf 103914654638229) (lf 103914654638229)) (node (lf 125907571876035) (lf 7969687075554907602964) (lf 125907571876035) (lf 125907571876035)) (lf 16712130743) (lf 1035937874786959432)) (node (node (lf 1026915284114751620) (lf 8265060189303468556360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129756131049612) (lf 101166882308138) (lf 129756131049612) (lf 129756131049612)) (lf 3178785) (lf 1035913683047612444))) (node (node (node (lf 1155085) (lf 1053952271081603112) (lf 1155085) (lf 1155085)) (node (lf 864788446912544912) (lf 9150621013826612281444) (lf 864788446912544912) (lf 864788446912544912)) (lf 123710025179297) (lf 1008892087766876188)) (node (node (lf 10256777031044682629126) (lf 105558753935412) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356244527) (lf 101166882029576) (lf 35738356244527) (lf 35738356244527)) (lf 131407546245291) (lf 126453166161972)) (node (node (lf 10671579287) (lf 8265042167208377647162) (lf 10671579287) (lf 10671579287)) (node (lf 127007083520195) (lf 7010483406417541988374) (lf 127007083520195) (lf 127007083520195)) (lf 140753864851644) (lf 9328836692)) (node (node (lf 2751782921) (lf 8412724213885960978504) (lf 2751782921) (lf 2751782921)) (node (lf 794697) (lf 891817192172601406) (lf 794697) (lf 794697)) (lf 3522869) (lf 864776895999770652))))))
set_option maxRecDepth 524288 in
private def p18396 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11843c54cc38a7a165c0c0859304e614dc28985250afe02ec16c8ca103461222660c07500e613ea65fc2170a1132f622d878a8e5b04740b242d580e201cc17d82d506121cb265dc21705c532e614482d6996f06e41104cb58b1e0b92659c48f09f9173600981da8b770d241d1838286070b3c18145ad879a0f3c1a583e286f701140f04061868e0e541bc85ad00c1020e019804d017e020c1bd85cd0b75020e0ac80829963152c0f04caf8936141a656c037012932ae03c846f08da02ec00d81489953146c1f04ca7888e304a652c4390909328e0bb82a501f9321e2888c869943051c0a580eb0895327e220847686ab099413f435386aa0d4c2a345d980e609742ec4c9d869e0daa64dc3330afd32662df8084992f144c28646018c020c8a64ac5250b25324e24a84ae99230bdc0b44c8f84ce09e2646c187063d04d61678175026930be0c38c2e9917126c2864c8987e20e12617c273185d321e24a850c85a30a241684c858a2e0f7a63dc4030c8d197614d865b8c26196630a832288fb11f40c745df86920e0a004c0090bbd195e20980f284a3094418f465386920e12325c64718cd16d62da80608c8f14c42fb425184e6164a126c2510afa0932322c0410196092c321c161012518fe289857e8c1b1454129434f869e0d342a342bf8b92183215bc2b70a7e0afa2d4c3e90b510836039820c86f705bc63d408780de021a030c04b00c1018e025806280bf012c02f40658096019209ac071026904de038813686f301441bc408380de020a1bbc05106ed07ae028837a809f013c0f540ff809a03fa080c04d0201040e026810281fb013407e43b780ea0eda042c06f0109186e329864a8be3196c2f840098cae002230cc61b0c31182e30d860a8bff186c2ff46398c8a18fa31bc6450c6d14c632e85308c67197431c45e58c6617922f1c6430bc5187632c861c8a63191c2984c6b80ae31aa626c07b1899311e03d8c46989301ec6244c458a923112614c549185108f603d823c879301f41e4409980ee026204bc077012d12c62a584b083e3015c0f843cb80fa0f2a0fcc05703f107d602b81f483e7015c0f941f780ae07da113c07b044d087e03d821e844301ec1104c1780f6305a112c07b044915ae2a4856a82130154084409580ee0252049c077012512be2a584ae896f152c25b44b38a9612ca25ac54b096901ae029806a8adb15242b645718a9215c22b7c5490add304e03c8c12829301e40a4414780f2051a619c3511865309e01d8c269363015c4d84c838b3e15fa640c5170afd31fe2fe85f58c8a17d263ec33b0afe145c0ef438580b20e1263dc0d901f931e612a8c63819a0a02618c26304f930660db81e08c9301ec60c45c780a600ec035409d8b8e027230fc439091516b630f85b08b53012c03a85ad0b51189e21c84828c4b196431343cd80fa0f322f5c09d18c603fa1e7c07d079d175602b82630175170e05380b904f900061528000810f00bc04345c1814e0a022d4c3e500960d1c1c9837883d3028c05a827c8013170404e40038cb6192429840018096000431985eb03d200240018c308003012c2dc85d500010036006809d0b8616a2308c1b904a5183e30886248bbb183c31985dc98b331646334c77808208fc63ac1b903b51766167809d0bb204d22edc1b70bb516fe2da85be841b0b3c1064c5f80ae317a638c0b518e131ce039820c8bdf196c2f746078cb6181a638c0a3050131be069828098db194430b4c6b84c607c22f6c5fd0c8a17b262fc26318bd1946329865098d30a2414e4605864616be2d7860498cf0a2414d464d8bc216d632685b48bf3197430245ef8bf20a6a2dec6590b7917a62f485c98cb217ba02ec04f00b916b6312809d0b5a17222e2c5c50139319604e83790b8a1886326862080bb06d40f5400180ba000407e45ab8b5602722e8c64d0ba1318e2e8864d0b8916ae2d585c698c301040ed45cd8cae17322edc26f00ae0aac0f845d38c86176a2d5c5ab0ba603f22f3c6570bcd187e32b861e8bb317642e1c6590b85177e2ef818e829701e40a54c3181fa01742e686570b61172e32c85ca83c701ec0f1463b80fa30c2111c65b0c75078e135822283bb077400a81e298bf06dc0f84c5d802e00ac0ed414d80f2053262bcc570c09070e0e081c30a8d0a6607781cb0531316e04583e298b3193c309c65b0bf116be2d786128c03184c32e860098af19742fb48eb91d6116c46f464b8c9614c262ac55b0b29314e0d2848a8c5b19743164c5185ca0b9c14982208bf7194c2fd4c4f8116068c0b34c4d838e09b41104c4b8a6a306a624c26b043d311e1348220988b16742b64c43802600a41b54c4185ca0ba403d81b904d6088211ec1b9047a087a61fc30905c930961a88c24873b0e741c88b14987b0bbc1744c3b8146029c23b4c398b4230de179857e870701641c14c358c4606f632185d2837706ec0de8546986701641f5838298630fb41e74c2f87ea02ea616c0e3081930ae0be8476985315742b84c2780a603440354c2580fa0fac1e44c238b4e15fa610c51b0a6e307e17b857e983b14dc60dc2f50afd30661368222982f06fc10f46358cb618d260ac5370a3615fa609c0eb029130462a985688a5f15a4297829a938f0a2c17e82d0936306fc13481f8935b26b4215842d136126b64d68435138d303e1fd83ff1455) (ReplayFast.packedGroup 6 0x11c1b84aa7819201aa549c04509692a360d684888f6f0bdc3d5c16702d6037c0a646338c6617da3c6c2ed18d91dde176857e8e2b15842c947118b4e30da386c17b199d08f624a8c87047a141a380c493095d1bde25884af00921eda36bc49504221422369c2f70a36024412946c386be0d9401646bf839e08d204cc04301311ade03e807b19151a7e3e784df0d751a1627884db0d691a062d2856c8cff17ec14d467d8f7e116c3ca4679804607c2332c07d00ee32122b7c2970a8d0cde21d856e865f0cbc672833708c61e1c22c8a9f0f050cde33f867908aa2a7c33e432f88be339422d867883bf11dc2cc413397320b246748133065e077c36183370516154c36886650d02109c36946818d7e03c42dfc29d067717fc32a8568866f0ccc36b845b0da1077e17986850672077c34b870d00460cea0efc6850156008c0f88337065a1a7c0ef833b99c60dec19d41df8d0216fc0ef468189ca1a0234fc68506720bcc34bc54b0d1f14642bf41df95262c7c16781de8d0b0bcc03b807b04a6093428c8b2e8c6f18dc2fe432f85920cbc6744673850e0a7219dc2f3066b01dc03c816882670b246748133065d0cce17a807700f22eea197c4f10d2d0cae2fd8c66854b13c427286b083bf01dc03c8b25163d04ce5cc82c919d23394114807d002201ec0118133066e0a941978207163a2e8c0ef8cb106550cbe03d807917510a9667281ab05490cae6438685066a01f4008807b0046077c63e8c8708ca1dda152c33506760cbc19b80ab004607c4114807d002201ec0ed8aa706560a941678673190e1a3c5e3432b88be1c42152c2290022008c0ed807700f62e04347854b0afe145c34f808116862c9c1528b4882672e641648ce919ca1eac195833302662f0c35b85bf15251ade03d867f08f62eca099c2290156027c670867304fa04ca339c2070d6e1c540e6870082671e3403e807b190e2a3409985130b421bda099c67302661db2546c45716821e9a3c6c07d00f601e4228844f0a82143c2d0859106811c5638a85530f1a15a462c8700866708a4008802306662f0c58e81db17450cce0558229013e01ec03c827d17510cae03d807906662a341958ba9163b01dc03c822b16590cae1958333154e16fc58e8a92951b0cac1998aa70452004401181db17462a342df8b1d859e2c7a553c2290022008c0ed80ab03e201ec33486610cce07345d18b81059e2f1a3d5c2c919d2339458e82290022008c3d581db06660cac672807d00f611642df8a93163e2a9c1678c8717461a3e34781cd03a61ac2347c68f039e1bf234fc69f039a1bb23d5c2c919d233943d58459163b13c433047ab99ca16fc58e8a9f0f552a9e5498207154d1eae33e87ab040e2a4a58ecce50b4e1bdc11480ab013e01f4008807b0046321c28981df04fa2a7c3d38b410ed92a7e03e8079153d2a9e03e80790f562a7e236844e952701ec5958a9302a605545b14a93965601dc03d8b1d02a22cda546c07700f62cfc0a98bac8def01f4008807b004601e42bf85370a6a16fc65884510a1a2a7c54686f70f562a4c3534a9f8022008c658807b0cce19843428a93839a081c5534a8d80ee01e40998a8d1526056454f4b4180ee115c33e86a70102073c5a04bc384522d6a5ddc1a502cd2e065e18b81054a2eea386c66908c61c32674cce519cf1a1c2318794974701e45d14ce585ea01dc03c819d02cd338e17a807700f601e4126833702cd3386008802303b52d4628c8b64964b2ca41528b5116ea05645924b9b89d21aea5ccc0a900420422594c07700f22e645ab815916512d961798077002201ec0118c3916b332c412a4b2b80ee01ec03c8b2b173605645ac4b398156027c140406187d20182597c0110046078258fc07700f22cbc58f8b6502aa2ce2597cb2f173916fe010801101f1021e017805f0b7e021a3c6c78d08621eea66fc07700f2067c0b346e381e21b8a5adc0ab013e09f2597cb5b02b22cba58fc15102a62c7a59ec1551679337613481bf03e507160e281c70a8d336e2bb85730526151c0e382e899b306dc0f94cd782f602ea66ac0d30ca305f405d46178372087a198c17b04ca0cc418f452f864a185430b86130ca214ba253c48f094d334e66780bb00f20ba2668c50f0a260f2232bc0350cad333e03d826b017533362898508999709bc0f84cc981d205322f5c04d0bd5331e024802c998b06cc1158c729987167c2c9417f8aca151a072c17f01ca0422660c18105be09ac18f42838492033404b427b8506029413d4cbd8bf6185a636c305051a0b8a427c09102d51f363e6885309d224ca3e6c4f109ca213a3e4c5a50afd08f6136823c86e70b242b7436986d2005c1b947b786960daa1a6c541096212bc024834d06d51ea610b8c3c8f3f02341ef478b834a0cfa3b9c3c308951d160a0844c8cbf126401646418c9e15a2193c54b19010b5624c8497005901d603a859f197a1eda03accbd0f6e0b543d4846d00ea32f43db82d50f5211b432f806d064d182e177857e89f715442b48c6d064906560d1819501750c9e1938cc50ee50c9e1e1844f1986112a03ac79f00ea14f422587a905ab11543c540758f9232f43db807500e6165c17d84fb0c821864305848905aa062419387448f3f1f243cf85970b260fbc139852c8f3f15342ad879f0f9a1e2c21385690c9e088e1118cc0998b)) (q (ReplayFast.packedGroup 6 0xb9240bc8171a62204c22e881c9a63117c2328a0e902f118422d8463102d18ce213891e89fb18cc27e4d2f8a7e2c1a696c3150ac6165a695c35107d60f2a675cceb0b2d1d5e05787568bdf0a1c2f74d2980520f3a693c2f30f9134962ce8c3e9a4702bc3b04735815e1cd2690c0270052089c05c83ce997304c465c4d1f88a626f268ec1691a3703bc14e40b3803e02ca68cc5490b4615fa68bc42b146934560c880ba816702cc1e74d1386b20f3a688c59f0e29343e2d08592838f071c0dc84b0940310c42198a009a1b0d8c3804c4586123112685c4930aba131a4f2c42b086a2792684c5330afd31162d08c448f9315243e44c579972315c6334d07837212d2682c0b10059340e1b381d9096934061b383e28dcf02bc3734cff84c20a0267ec12b074e049a337c0af0cdd32ae057874c994f06fc1348226988b16642cb8561167530fe2ad859693ef10bc218842313ed24862188423124110060628400830b061408445d982ea17625a4c579169118a60678628860709741814bd5830632aa2d4c0c50b5117262a18c44872f14542e4423d8afa08f2106c25d041907060e08bd4810b03341cb40338066021236bc5150dad2c1e1768c3e954f060c5834037806e2a9a626c183194d140e2818c4c98ab167462a4c1784d2305a1e6c3cd079600ac1ab8745044933ee2ba85930b3214f416f844c99f305042274cf78afa33d60a08cf3889a15141744cf180e201cc65c4ced87ea09b405d45bb87e216ea675c53f05c533460e982328dbb334436c85110db9334628c85150f8532b60d28488994706dc0f84c9b851a0ae2639c3090b29311e013801303c1311617282eb05de3132321c0cb0c852f5615481f4979306dc0fa4bc38a8613325d0c4950a2212c259eccd10a110af62a282bc96770fbc13685050a592cce2cf8596965b011407c481588aa20524d2c4e509b6269240ac46308c22052120c241167a2e82588c4e716212cae27384dd09de29fa58ac5650926131a43ec4db09e221f21cec3a10739281e068828090f72c4450384f110f52c4627984ef11652c2626984e709ca2822502ca0709b62812583c0eb16592b7e0648cac95a70bb41744797837e311a079c0f317a91916289849f0782141a2e4c217049d12060ce82f50833168419f43f784c607ca1cbc2390086024a006c07101ba05cc006439387261e14215877c872710c421387968673056c04a40af872202ba12fc1db0969096e2068546848305640a88b32800305dc00041618b3a15fa057c3a1015d04a602a8053024d03ce0fd8bc8815f014c02c805515a60e4c58480f302522b7c0b780d901fe17442f080c707fe063c0a78159159a014c02c80a1001e024c11480af15fa08e458140af818e014c02c805515a605bc06c80ff0ba217842e785c900ae2bc4057801b00e6096c0da85eb18e60fdc166818f028e054456d408582b202fc042412980b2014c0948123162904a63be805900a6104c5888387167601640298a8906722c0a079c39300a6016402a8ad301b2015c5788a8901de0e1c05780a1003e006c0078b0717862c5420c8425072e2c5c5888129091612042be8c45161a328c2e785cb02c203cc56d8ceb028e11241778b2b07be0daa079c05300b2015456980d900ae2bc465185cf0b9605842e4825f0142003c0798acd0c8a024c1208ae704522bf40d8820c81e700cc0aa80f282c3014c02c805515a603640a7816101e600cc5664c4580a601642c88b18890301640298a89188904a602a8053090204a2622cb3b0afd2f0e583843b09de13cc35c4b0780b2014c5838c4516292c1e214842d0f621ef21ccc39107322c421c4c389160d0ce65e18339193533ae057801b029a33861788148998b15442b445c58b3e120a1c9cceb072617123dac25b198917162e287b519c233ac2cf839f00b233b4602405d84b60172677c01b001e03e2675cce10f6a1714675859f19db04542454ceb80b2014c584838f161533a618f8b0c99c30e446704ce58162028413e4ce382820a341724ce18742171402c8053023a2c225d6c56317592e7e19d8c689677007c007836f0a2e0daa3dacc4500a61ed402c839c8f6b0e4c1ff85c50f621ef402c80530f0a10cc3da805900a60474567c3a116111ed61d08b148b8b171402c805307422b3a2e2c3930f6900163118621037a171400280fe899f124c258400184be0002265c4cf0a76132a598cb31173e055459d4b3182b205445984ccf8786141a645c51b01220f8a622c3870f6210fa2f7c5ef0c9d2ea63408b088f6b01640298391159d1ec65d4855b07fe1aa43da8b8109da1ec23dac6a909c61ed2601c55b18892ea65d48c6c85930b242d2855b0ad91a061c9839b18050b162af82c50d011a3e34781e0990b0b1c2b8465d850e197263ec6130c2a0ca2636c55b0b3a15aa61bc64705352f1e31b829a975310f45d4484f85ee213a5e1c0b101420a025ddc30917670bb41a0473f8e7e116c39c4bad80ae015418a828d05812ea63ab845b0e992e8e22d870a9703016402b8b63892613325acc05700aa0c3c15b4b498af62d62314c05300d600440cc80ba8b6b15042a281c88717089c110828d05de0b921a2c34507160dda200c4010b6a18a25a0c3d7167f0d2c1e44b378ac61652596c4470299070e0e181f09657024c593c2f10afd2c961ac8546963b) (q (ReplayFast.packedGroup 6 0xffc24783d9143236ec4facd1708aa074c52a89631a6e15644fa4dbb9472245c51989571b76101c6dec559050e191a6ddc8dd1a72255a1ecc54901660bc42ce857f07b214726abc1d31aad186e14385590c35236e229845b11b536e622d883e9b17116c22989e687ff362c6d283d907fd369e22d845314750ffe22d845307fe279a1ecc59d0a922c9c17881411b6635042a2829308a21d14173807d07b211d418b81670f62066c05d42db89d221ca149c29305b6369a6dbc45b123536d62ce8c5507ea30fa6a0cdb305e208646b082e905ca007413583191a8136ce23983bb089d36c61f684769b5f0fbc59283ce9b1728740a082f11b1536b628e857e9b53358417480271b5136ae1a983849b5300ac20681c49b4f315413682209b4b10f463641df817209b40ef4da389e221526d0c3f508ed077e2d081de924715842ca49159246116c22989149247245c22a89229b1b050450540b381660bc46c681411b17300c3968c6c9aa335446c4c04302d135b636184ae9a370b1c2b64d07804e00ac2064c4186ca12ca396c1230e59286618a8d6c830f00ac68340b3943202cc0c3890d88b611744864a198166061c507c91708c2243a4e4ca0f1391061e6c682f10282061c505c3091b11061e0c38a0b0166283e22d845d142d282e0c380b3139329242308a2a8f0b0fb41e541879b1a050405982f11ae6061c22d878508561174505478582820bc422e89b712960a1c2a98a0e830f02cc1788d8d028235cc0c3846112c226e450c894f084e097e1438a0e830f0bc46c681411ae602cc1fd89c90f0a1e1c4de8957050e31040c3847304be15d468d82e705ca362c6284d1b82820bc417d8317064602ec30a819b0c26346c0b2425f85e2152c2bf8da30b1203dc6cc835f04bd31060a082f1089a113c2a283cd1881283e2b485bf0caa03bc30c8d3d02c90fee1fd845b1b410fee1fd846109de277a1fdc9e907f6283a6d1cd5102d2010402184b49b430ffc6804d8d816628726bfc1b91b1935de24984b2943b28746bb4d5182ca05a406580968f2f0054015836a8f1b1e343cb85631aa135de6bb845d08a62832620c9c9188212c20bfc54b092605fa680c9d908ba27a266dc0af0ea92a4e28b808f1a0129a64b8842f129127de1438553054d27262a184991ac11c3622d8a688853255c2198946838f116c22a89c8816735e428b82f1016605040e3858905ca0b9c2a28543052a01ec2288cdb011e0d9c5498168830f02a40c341c78a2e1c3467c40b39af2145c059836106c60d9c4f287571b2a071c21449e580ee01f41ef47579956116c3ab442985e236446ca82e30b0a341a212c42513ee27942144a6988aa29a2683c027081a35fa31acd9105c5109668386350849367e2298a409a0f28cc524842d13d1086603c80231ac102ce28b80b304311096501842514bd086612f8d790a2e0bc41f18d0700ee023c29f858504320b8a683c51707c6367c03b808f1afe3652214ca37085227c2059c0b307b5086668380b1043236526cfc2f10a82151420684b5027a310212fc02b002e125c12f4d9d87da0fbc63d4d9b82f60592422c4ef09e22112484c4ef1211366617282e700f636426cbc07900f60b9a615c3f5185536561788d91005a364e09e8d609a7f0c542b18d8705c6043469f4d9185260a540164d8985ce0b9403d853f1b1134be6978d829b1f0c2419f4d8d84c208826c5c53f1a0936262d0830918a20b9c682c26d0b2925862a8855312c1336e0a082f11af20efc2c1858919b634146284d87851a0c542b18d63058136162ba85948a070b8c28185469b07168418485969b030d2c1e54d7f8a960a4c24c85469afb06841a04d51860a354214dc1cd053535ee26684c907e60e0a0c3c0b5030e3142686c5171a1935e62a58517164d35de51c8457141d35d60dd81da9adb157c14682f11ad935066a080ba9ae70a3418a82e49ae30a3418a82e29067073469b48239066116c22f88229067291c23188329adb0b8c3cb8d6c947f34ec22d8453147d34ee5338a4698f7167469d4c4585da31142d08c7a9adf074c32e4d6d858e326a6b5c1d303a221026b4c8e91a7225a26b3cd6708ae114c5154d6794d211745114d6583a607444214d638f2e0b8a6b0c2e905ca09ac1104d5f850e16fa6aec2fb05cd356e2a182e285430a842534d59947a115c5094d578bf634da683cd070441355629f84cc9aa7255422989569aa30b0c64d4d4f91b6114c46e481d9a9e114c22c881c9a9f28e422f881a9a9b0a341754d4b880e28da6a4c45513f920a623188289a8f11542308a1e9a0f12646834a6788aa116c533482988aa116c4144d4583e213326a1c1890a5d190614380030c81345e22a845b1245287622a846108b62872049c0cb012533ee2998535098d33de0e68892879b33dc1e683ef19f531ee1848cea8287050c18c844d0a7a165a4fac28718f51fd622d87f48cbf12dc25883670cbd18de68b8a42854318dc150470d85e20eec0a08cf5089a15042a28c4105ca12d413583d70442059c6a0801d0e1918d6213843313e917be2f78c10882b15a432786350c26129c20a82a09a6b0bc40a08d349a83022c0cd81669a7f1e5c64d4d3d83120ca269dc55b0b2534e60e98d37850e0a6a67ac2f119e92c961ab8b2494b7109c2188a5a9a6b1134699c5370afd34c6176828d060a) (ReplayFast.packedGroup 6 0x11c42444d6b8b2a09b420882e701d205226b4c1ad1ac1358e1dd844a99ab099c66a4d6186260c4405d4d5d88da1222500c2ed1b1d10d650089ef086a291a6a5c07900fa11426a0c53d0a7e03b23b6c45508c21db269fc5430a760aea680c2f5034a05aa4efcd0108b611844ef495f8aca1332214c42912bd34ee24c81d70961345e148814c9a2b00b409e8d989a27081c1174c53839a314a423c461108d341603c807b05d12f1e2bb816a918f01f45e3486390c6118443248c5918a116c4634cdb813e02ac13c4a37827e28da130c26104ce1422533c4950962299c64dc049095d17360c0814c804f009c2e64bc7869600b24bfcbc712fe10cc4c54bc788622f1a4a4c357079110a621484351291177615c8111058104d613781f281b7036c09a85dd0605314e1918cbd18cd314609d844c9293250c4a384311291313e29e8d7a986f15941478546978f10d44bd4acf839a319a534c391159d233e46784311195299e24a850d18ea12c2147c28f052200b2531c0af0d31297e13881f293ab05ac0b48191029926d604883de935b151415c495f94d2257a217c9ad136a271421789d494bb0a5c1a74a5982761142070c0e101c6151a2b5c43d0ad5295607585468337066c68a4a4d97a607fc57f4a3982ce045c0b447b7832a02ec04487b6946f102c2264a3385fa197242bc85908c2215a4fac2f7092a145410b850913ea0504679859105cd27d651989f5092a145410b850d00fa142417b80911a061b4c1e0825504ce075c14080a101a600b409e81669467145424a82170a1a14241f783c9069612ba518c58d0a8d27d62a5851518710eae007801f00a601641b883aa93e71d1467c8409079518ee2d38c528b5b099c2ca43b987be16b41dc863a92e325c4219842713e525c6518842d13cd258e0a08450929b23d40e9893491cb167c241848b08de065227bc48f09ed128622a891a886f1154230894c811f1394047425f8aca1322047c08f11ca0a342a28003123e258c12f843712c6097c247845514b2100c250425f946e238c529895f1482101c12f49639252115448e4961887631b248fc46d0e892396001853f0f77168c3c6c43b0ad5129e529843788aa29c220ac55d079b168c21b856a86e7168c21d837284330bc410c800302823584627801d01760eec2358cf8811f0f3404787bb080b101422a8457142d101652084611445023e047841508aa101425385610c8f134c52844a791ca247220ac3cd082a15842698a6e882b0f345208a59080629c424784a7094224a2047c3cd0006364c17882190a92156c6d48415011e014c02c878d19b61154655408f85e2000c2cf85490ab6191c18b808f0a8d097e247825e921f0bc418c813905c9239651b88e314a6129c247825f12bd129e001859f05e2361c18a8d3f1936044424544a192d236f46b4408f827215241e682f10432000c472808f11de128400a836f094d23be2cf843702b7067c245408f800604e4178849d1b2a023c477846f032a344c0b5804702b523be2cf8593091214a40ca4405880a352a472c34f06b2056a3c6c4370761191e2818594894f056c6ce83ce882b04e42cf82f10a7a103400f834f06ae056c208c3171a0a0b8a0adc59f07ba056c045848908de02ea1e6c0030b3e0bc410c814108da0b946b0814319f234d418b801d079a313c6d980ba881f116c52643d988b6223a149cbc7094d097e0e982870c8d02ce2f88614800702cc178800307b2290c12f8a0b0282286212fc00301660f645218a190526000c1ec80b3148624ac4e782f1028235cc52d896104be25aa1ecc0b300060bc41ec8a0b0282369a1ecc293000602cc22d82f1137e369c0a08d73146a25642a8842b04be2462149c003052602cc150ca7708b6293a001c40f05e2000c505814105420f6422a8a5487b3000c3c682a105e2282c0a0840f0822109c201841507b2190622a896287b30f642478a66882b103c00182f114160504150841109d62132208c2930e19103e178800314160504150878d0526291c52488dd146628e44ab848f12c2101c61b89168543116c15043d98aa61902150c00309ca0bc450582931a75000e531829305e235041ec8003081e35cc0a08d6b14ce1154150855114a9103e20788ef14ba25bc0e984270bdd103e4b0848f0542074c47288bf084e100c32042a1882a103c20882a08007298c1498d4105e2000c6b981411a2d000e1498a631a82247c20183d9084e1544496848f117223e4608864f08c227d40018c51121d0f6614982f114fa23c452f892f03a60f644b88d7302821c326a0c4e5149131461428d4094c7116c1498a6309ca31426a0c1411a81314617888e3123a074c6288d3b8282367a628cd7312be197469b82fb0bfa0b9c2fa8a79840a08ba531c4e513890ffe6be80ba87b30a1c24784030c8d0a4e14983ff0166290c1ec829307fe02cc50cc45514c51eee2a48d5c85270ffc6dd8d3b05260bc46c6429387fe36ec4e988ef05e20a4c49681d30f7628644b7865d09a60bec53c8c550a56314409c8dbe85270a4c2a480b31abb0bc42ce8dac85270ffc6dd89d307fe36ec47782f1028224b40e98a191a8225bc1498d5d0cb9326e1468d63193530de0e98287186d364e17880271b25191e2ac86471a6d36fe2ce8c3f1b6a11da6ddc3ff091e0f6450c8dbb1b7e239e22a88e69b7f)))) (q (q (ReplayFast.packedGroup 6 0x1a1c22c87ae86070c0c17e84bd15d90db602880ab0046156c1b684931a890db662a8397015a02ac296430380f601e457e865f15b50afe65184ce855b198434184e30ce1037606e832f0e921aec38b854b06420afc39982fd05590afe00c80a9015a027c055867900f601e417587b50596151429f8d7516ad0ab61908019015202b404f80ab0cf206f43e782cb16cd06f604f8019015202b40558679092615842664051837a0142106c2ef04a506d605580a9036906f606e85e8836b0cbc18f41b38a7e2f0a09bc4cb00f601e417585c91aa904262af809f002201ac21e8c8481ff081c5e040dd98da0494601409d80f601e406e405180f601e4028809d01bb0c546a6409d80a21ac40da809d09b212f415180ab00ee004403d802300f2300c0f981e115c22ba456b8ac915f206cc11580dd15da0c0c15f820c81bb0ab42c88ad1037a2bda04ec01100f6008c03c87c10f9e1cbc16287470d6a078437f81d118ce2b545718613059e1962028c6b1036a02ac01181f900a2027457c405180a2027625e87c10f9e31b425e809c80a301443e087cf18da027621e875f09da1ad2028c021015202ac01181f900a2042456840518156008c0fc807d15e60fa403b8ac900f22b5c03d8ae900a202b4054806d01ba05cc0de8af70b222bb412e82cf01fe106c57a836d08ee110409b85d3018202721b6c47f15ba03040a985d881ff01e456b817301ba01f4579836d070e03fc6e0436d8ea6135c3ce41bd80f22b5c0b9807d15e60d1c1f480250022107422184690c6218bc310862506ee0edc1c3838d07a20db457740ff8c4606f407f4a8980f601e43ad47b580f601e417782e68eb70bb417346b1836a17a42ce85610ad60e443ad84e90d3517a65cd87c686f3158424d8dd0836b1ac40da807915b601ec57e8a890156027c1bc8b190b0e164458685e9059e15f439987770c1609fc581465f859e2c321bcc07915b601f41bc45e980f22b6c03d8afd003200940088b0d1b320b3c39941b5980601dc055809f002201ec01181b5058a07842f48281049917a666d8b02836b157425c80ab00f6008c03c81f1099a150c0da8ad3026506d6055802303e22bc4008865f00f62bf40fe81b50bd201720dac07b15fa06d403c8adb00ee2b3405580a904561ed410682cd19d11ac657384d309be1ac226cc7c709b21aea1bcc44f06f21eba573c6b50156004401181f315e207f432fc1e115cd0a5e28b865e805700ac01482968ff7145c25744d1892613423fccde50ff6116c3fc4de588be118c4c54dc5805210242288dc508951ffe4de845f0ffd20d6412845b106911ae22f845b103d0ffe17b83fe87770eec235844a828b12540148217052a32b46438c3d07de05141e4439780f601f46434095842e0bbc1cb8255019a0252498c4e509b624c22eac5d50991040606c81009bc7293c0e888989bc3152c521889103a2245a1ffcda907fd121e0d2848687af0f5c1b846478c8e293a6efc4db09ca292a6eec54b0a92377444f84e5113937762a5854909e213a45304ddb8ae637660d4848a9baf145424d85089a5f05f40bc8d2e89a306fc26841c384de070a6eac0e10059374e1098c3c9ba3147c2634dcf8a3212c266ac3f519a937361e18cf89b97158428f84c89b9315f40b34ccb8056008c00e801505e218d25ffc517096d2f5e2368d8296d315ec0b24b6797fe12f45eb49ad8a7a26b25b0c1b7056a332a5afc52d07ea165a2abc26d044d079e2ab81e7054d2d764e382fd0c092d5e5e281fd17a52c862d08d610b2d2c6e5ab8b20926724cc58d46e38dc61c92591cb2316be054c5b44b5796ce054c5ae493396ae054c5b048539162372445984d31169210e459885303a6210a0e7c1cd039e24ca458c4f109ca136c4584d75807635d26e4c4e909be29fa33cc67901752dde0dd837a962f0bd40b34b1383020b7c6504379962e110c58940c382de030a0b8c17116ed0b4e1a383e906f1017e017805e85170a2c1694dc58306051a52ec02b005229726dfc03b03c2076c28c84ae88fb0bdc28a8d1887d7168c2454269818e11f20dfc1bf04d207c21a8c3eb06a20e123c2c34b0f0923662888dbe91af0f0c22848c988da113241ec46b09050f361e688d909e220f2325c2890c950f3641e8dc51192235c1e648c989e6232246bc55d09be235a6e3c1ed03b5371646a845b11a10d662a0844d08a20d643c24dc387da0f226d5c5130f91231e02488c680b7016c526421b8436083c00141f582f2051a0e0c1c1070a36ac01582af03e90d161f3841b068937061f4834706ed36fe24a85089a7734ec30a4dbd8aa22e7a6ddc2ff064532d624d8cac8e8b14fc29e81410e8a0bc465a4db38caa18641944dad8a0a0f2a69dc607031919d622d845f0ce9311667283408c9b14f4622844a831b0a2416940c381860634326805e997f116c3c847bd88b61aa63de86a8854f0a2c17e82a68f7b1ec427887bc99770bbc65d4b5985862d62656c515197d0c0e0ba8302940316845004ca9812232a2414c5a719592076414881c9a07146c681439785de0e5a61fc59d187d16ae28c8d3a866f157c2d182c7066d013602685aa800b01340024c7d98fa31a26d4c27704ea02ea6aec59f1ab936560238c9c9b270c241a08277141530fe2ad859304e630fa6c7c5610a5616526c6c59f090d361e023836a9afb) (ReplayFast.packedGroup 6 0x165a128c2510b2d00fe0b3803f02c911fe022804102d111a6286825507de2d02126cb2b0499110e2898cce88830b54259441d8a2a085c1778254882b0c246da43e9887a157c2b843d7892631021e6c2f702c90ede1f183df06960f3a1cac1a919490e3e67082e2871b118c405438580fa0fb4328437b830636c21bbc28d1a2d0db62d382f50f15002e02b800a868f146425a4345912211544504303929e11844ab42ff8a2a085c28642cf8786325a166c83508c6117c52442c58142316c46383de857f1c346cf8a48855b146c4da42a584e6335a13cc2f5068109365848a0483ab02940f8400b836e06d2003c1fb036200c403181d50bca16e2002c3e702de0e3c20d8005000e002a002c38f02de106c0024241892a12d2106c0e901d60832115c58b0a8d083626084c50a8d001600283768417071411341eb8bae183c0f542098ac2131a101cc35068907f61598547069e039c20641b5869e331a0d9c2f7011205aa0afc323197a0a6a054c2ef015105565588a9b02aa2ab20abc54b18310096039802482ab106c6ee4087817a021a099c0430a9604ca0a8c04701f104ce1a583d6815b152409980ad084610ac48e40ad826615240568de08267152c2a481331bc2109c53b81d1115d04ce2a58549084610ac6f14109884e227206ec3f3070902b6213892e801717ac002800b06ed02a661e818105c5014622d845f0fad012e028804b15c9014610081fd15d5013646584630fc500862af8d1a801b00341528051004211040a88d0d0099014600681b309e21a6a010c07d00ee00840088079015203bc02880f91b9203740b382f107be00340568a9f036902b608480ad001a36f409984610efd042639284610e3d02b637984610dd901460548021002203e4054818901de01f403d8079033e06740af815508a21514174810900a219941014051815a31f402841098212055a0aac7a308b61e0a054c155015203720abc90d0df102a60ab80a90407080c3c3845d0ecd080e22d84610edd06d60da842708621e620dac77f08561e1a0abc1b5033e003427784f102ae1a120dac2a5001906ce277800c815301f403b83df0afa0cd454f80a9013e0cbc0d741578cc21194231874f1a1a1d9a0aac00d09e201dc03c81630cc2003427884630d490546342800c826f090459141338e3e36f43b44109801a139427784db0dfa1ba468686fe81bb003427886a6815b0034272874280a30034272872a809b1db43c184570ecd003600680510cf9009612e804c801b02b4012800d1b4a0e0a028c00d015a00940288383082a0e1204ec2ed1a09016e28d8c1e80a32a7c3d784550f2900661038b5c801b014400681bd1806006404e805b0cc201dc03c855b18da16742b581230d360e54106405b80b6027608e8c6c80b701dc03c8163024631b200ccc03065e07fc1008c6d00b602ac054831f003202b404f867900ee01e408e812302c60274336866b0cd228cc333409d80ee01e406e8b1f165224cc16786e280b71674636855b03fe300c00c80a9015a027c0558679065e01dc03d80790ad60474091816300b630f40d981510559016e055809f0022008c13c81db009707fc1008bbc801b02b405580a90032027c03d80790d760424673805b06660bd40068733000606d461e867903661a7a006cce700b60ccc3df86bb0156008c00681f309d213cc3e387631a1a11743bd400d80a21aec0ff81090fa2016c00686bb0d3e15942748b630f8d0036166804b015a02ac0548019013e01f403b807b00f219e45cc813317b62d145d38bd917a22e0c05e802f07d20d1c10582090019016e02886bb013a006405480ad013e02ac02d409d8e92339c35d81090fa201440ff804b0156027c03e807700da01ec0118079013a3534399813704f21b7c1038bcf17ca2f8c5a38be103e60e541f48347017a0c0417f84b918c904de055809f05020bdc0aa409d99ce1aec08487d100a207fc03b807b00460274399813705ee2ce41268253066a14641bd415580ee01ec12985190bd104de055809f00f609e436f8207179e0aac5ef405b8cf20b2c140805a822b152c28c871082130e5c27487c681bb01dc03d8079174a2d0c0a98155175e04545b54051826e0374028869f066e042405680ab072e14b43328023015607cc0ab87b907fa1dd20abc15715f106d61468d0482af12f458c4151965224cc0a88155166904de06e80510156027c03c849312be079409b827d050214641628d31099e1aec38287330396080c2f68c66826f06d40ab80110046076c26781370a2e1b4423083cc82af01dc03d851904a60bdc0ab81bd858e300a0abc07700f21a1c565815715b106d61cb809f00ee004403d806b021234343e8877b036a027439981bd0dbe146412982f708ca1a1a0dec07d00ee01ec1038b4707a62f920dac0ab013e09f45a8828081bb0cbc59c805101ba06f40da822a841b2cc458d41b5836a0834055802303f2027c008806b03b60c246d286bb05962d5a115c05101ba06f40da822b041b01dc03d8519041908ae008802303b604dc36f86db0d1216742ad856b09c61b2a0dec1bd00a104de03b807b15f62b2c1158ae481bb014419780dd06da1c5c3a48303026e1ccc17e8b00826f0e5c055807b00f20b9c09b857d057d0c0e3a48717015601ec01180790f9e07e4181873305d60b9c2a282f11a96)) (q (ReplayFast.packedGroup 6 0x27c0528cd901b212fc065856503b603f4067803702320aa409281b50a8e3274075884f026e13cc27787e0810706dc002803b00d6029466c80d90196014c0ab81d5013e159425f80fb0202033c04183911771020e01d81db04520a8c01b83911722020c5a741018202046c081410181fa0402081c39116d904061c88c0481fb001401d806b01b2029466c84bf036e07542b2809f019e055c029842101fa044c1548c291aba109207ec053007606dc0ab800503aa01ac04f8421014a33642b280d9097e029c06780cb01f6078425681db014600dc07e834f0a8e00e41a6812b058e10942428379077103f621082a9051a0a44614812b165a1edc21240fb8566044c0fe40d9836e00ec00281d500d602940f88cd881af11141f6894881570ddc01ac2eb0299001601a8119015603ec00281b701ae2f2409a817e806b02ac07d8005036e035c5e48135006a04940bf4035820602ac0db803b000a035c1fb8bc9026a297c59b8bf519ba15d40ed857704a6078425182a3070e07ac01a810116e100d60bb80d901fa173c30e85cb17ee104c01a865702ea0d72081c0d7179200ec0db81f3017204d405580fb000a055c0e0817e8203106c080820317ed0406080810302ee2dba0f5ca5f17f906be44584e9145902ae00281b7035e032c0db803b00a62f240f9810503c202ac16a8dbe835f035c0db8a5f07ee2e3a0bfcd3f1b7d05d61e8814f15bd05b62cd816d08ed05ce2cf8d8e8227151c06dc40b081200b206bc005036e032e01d81e1092636fa012c37f041a00b2002c00d074a00ec0db80530832036c1fb8bc919ba07cc09a8a5f05460fa405c885304c60d7c1b186c3051e035c002811f02260aec6a083e501962d345f48b8f17ea03040124005836e036c52f83f703e6096420c800482db167c2ca4005874e0e9400240db883201a400683a7074a0e1c0db803b00a605d40f781f102e60d7c25683630d860a3c1c781db035e091c11f8adf01ea036c06582ae81b703d40a780d700a600ec00681f10aca0a8c25c81eb0576047c0b6817f176a036c07e85d10bc209a45fc40db972a2e1c5bc80db16a505fe0b683e702fe091431082d316f62d545cb80db171109162f08b7d04d22e320bfc0fd02fe175c30782d317da302c5d580db16e507ae2ed81eb025506be0ba817300a6003403484190aca00ec1d281f106be0a3c0d7811f057607ae29482a4835f06bc01d81b700a6003420c81750aca0e940f8817306be076c0f784ad097e055c0f5803919fa09142ed82530a3e0e2a255c815102505fe0bf80fc835f05d40b98053036e0e9c00680690832159401d83a503e20d7c14781db06c612fc0ab857705ee0bcc01c81af023e122c40b4209884e10c444d41af857604ac617848302f606ba0f8c1b7162a07820bac1b702ea06dc0f88271074a08221f2c3e707ca3032002cbb717fa2e3c0028bfa883300341d281b70076014c20c81f1179209c460c82098956082220cc1e1020a1b0a157c157036e078409584ab095a188c36182af14a9098e1a5836311b20f2a122cc5f01a230c41228263140e0b0c67e8b61083100960bb8024871f01f41f783c90c461b2a0f5c35f00f21b0c0758c3682ff106c0f540e381c605fc0f04175807607820b9c03b183105c6245817d090505be0d480d482db05b40b9816f02ee2e720b6c17102da05d45bf417182e22dd2175c38f05d51b2e02b802d03e607c4205817e8d770fbc6d640ed881603b235ac07b19d91ac618482ed05c507560ea806a8073014c01c8dd48d4f119423088068d4b03d40b1415b8aea056a34fc5a1061209e234dc21711b11a2628d83e28d0f1154416408d8aee147c6c7808d01751a1617b8685102213cc3f0468585ee20941668455105a15dc341c46d0c4d19f61f78b3e876f158c2368b32864b04c419241e785fa18040f3408d811a15f41db414b8306052a2e3c51f195d033e06785c68cf30bdc27887d2864b34ec1924671859604aa336c1cb099d04b6007801b00a604b2335c5ab1ad919a62b382ca825b03e4096428b85fa0a2a333c45b0fd9198623187de8cbf1ffc231845b1001188e2a182911ad90d662be84b504820d62105c53f0a72151410541c58a8614fc2a281c5194e155c26445b9893616e2063c5710c4500160638004877f0efc6e246258a821892047c4a3011d077e05a81de80c70e8403144878b4e121a1f4c2c707d1196624d8dca80bf02f402f46538872376a265c59f099519462888c928c630c5c6b5462f85e2345206dc17501b518962048c4e83bf0c440ef444985da282a0a1c47502850ce62d38a8c8197032c19c437b88920dea031c0310402018a15ec53d0579188e001860b8a362c9a2f6c5a105da364a19ec5a1067917ae2ae8d0b16c6133c1388ca28bd317d411a45d38766194c1d844a1894236dc49643eb833e10ec1f544a18ba611b425089268ba7167c2e945e5833e12222ecc51b0c15174e244819f1236118c3f741f983f226c417145c98a2e0efc1b083e08b73147c657850f0a2a305a2c5c04706dd09be28f8c5483f309bc0fc433d867a165a2b8c513164d15ae22f87e48483144412044ed859e150446b44d98856331226bc44907bd063e0b7818e8997158423785290b250e0e1b18bfe867b168419f833d19aa16521a9c3530705131e1378c8c898b169c3bb44c18ac2) (q (ReplayFast.packedGroup 6 0x5fa0c6c18d04910ade22f8806853b118c22d880c831b063412ac25308b60952113c4630ff90636113829d03190ace650844e853b10ec07c4227831a089c14e42af8a3630e214ec9f1053a116c501429d93e209ac148c463102109ae2cf846d0bc909a60d58d5c844f13941134259801e15842658b20844f27ac113825388b627fa113c18d13d611b42cf84630bca203a0f8c97f13050756113855704d616520c6c18d03e2075412c897b13d624144f38253119609a422c880684d3074c144825f13de098e33f85f31a25097e17a8daa84b307540f8855b06e611546c589f884ab13a443c42538a36349a0eac1d504930b6c4f5424588aa21da0eac1f1031a0754122845513f626bc48388cd03a6092451989448493116c19b89f8848f144c2e342458a92167402d823f88aa0e320f8c20b1a9207c422a84eb10ed08360218642841727ac101c9f109d621ca0fec3b507b907ce28d809104a907c622a89fa83d70de432c8c250b71078629e894901ae32520eac45512f9070624d851f0a1d06d62b0851f1b0a171a0c6c18d13ba11544ec418d88ae11844f3417f88c220120bac2171ab60bfa0a3c14705be235a0a3c51307861644285412f8ee637342a0812e826f315427f82e6825f0f0c1678b13089d04b667c8d350a0233d2094c7e903a6203a07cc46d0b89036620486bb0161030e28f8cb4816311b466140af862e149c2ca40a18c9a360a02cc51f0e29015e1e185130ee6113c60e840b028d01562368d8c80a714542bf404b8936147c28485750e29007e28b83e2803b034c67f401b83da097a007c12d003a006c00786a108c21a7400f84e50d59007e68684db0d65007600786b88037298c007c00f1a46007400780d9003606ac0578cab0ea233143278613003e04a467780ef0dce0db4634871b060a0a741438708803f33143278613015e006c2d382c30dce1c2423188330cde1b2417a869701f100763ab800f826e1aa433a801b033a04dc3548cbf003604dc2d0801d025e0bd41c98055023a05ac00f800f00ae014c025401f80360bd42d0801d00ae014c00f832d0095007e00d85a11889003e00d82f500b2014c00f800f049202442bf854b06e20eb202ac01b05ea053c1c380b1014205fc02a857f05f60d0413e851900b60eaa00ec00f003a05d40ed405580360c8402b8055036a06345df8b85176200c406141b58036014c587832d160906360fd8bcd065a2f2a0bfc05700a6003c00e8cb115162adc0fd8ab0825f006c09b85a102fe0bd4354805700aa014c007801d025e1204500842105f632fc0c6857f19622aac54381fb1569063600d82f506863394124816702622e8c608864f0c0e116c377818d0e4105fe5ac801a82eb006c179800f003a32c43474137803604d62d381ab0c3d040e1788ce2819f0bf4191401b8036033c1638175020604d435c86ad09aa1aca09ac01d001e040c0f080b10142015c0298134820704dc0bf86a1036a072c1c18102836b006c06782c70d7205d4359854f026e1a8402c8053036a10e41d78363020506d634586a908622eb42b48c590d2505fe278817f039606d20bfc01b019e0b1c09b8791070605fa0dac01b019e0b1c278879102ea1f2c381800f003a076c0da848d0f4215542018bad0c961cc20dac519019e13c400d82c7026e1e44257836302ff11843bc4175819e15945c0801b019e0b1c0ba87c509e21ab20bac4e90036033c16384e50d7104de00d80cf058e348c0578699026e13843ae4137815e15945c080f989d61d62067c0f9015e033c0968760826b0a04025412d8ab616743c687b082570bdc048851b04ad040e230869c81f303e400d82cb11de1ec207cc0cf01f103f62cf892281f3016402983b1087a10e416640cf8cd2006e08180cf01f2006c354877d09b2193c30985510726015402980fd024e03bc3778b9f0ce61c845d6870a81fb0624354877d1b66136207cc10301f1006e00d843900aa014c07e41038036040c02a8053025e04b40cf87bc81fb03f4097410388721ef207ccc030f21006e081812901de300c69180af0162015c02a80530036003c00e86e7195603e4097842108aa11843aa874b0ea215446de85bf0e360a1414382f102821c2451c82e9057a024446b82208207015402b8103056e0bec0c480cf1806348c057875101b213ea081c1891806348c05780cf0e1203646d98c1081fb067c09640d981b210cc216877c81b31d44213874c819f1cfc067873f08da1cec22a8738819f1cd42cf8626808f011c6c440cb9ac20cf2060c3630ff5027e24c81b70961020e0608b4a80d701ac272887a80d72c4443d84e9110100e61b7836b006f145c2674005807606dc002806b014a029c66c80370bbe032a01bc005007606dc0ea81bd007606dc0ab800503aa01ac0528cd9184e0784065856506b612b40ed80fd006e072c0418039193a0a1414680cf0206027c06c846113c50366078867904a60de410540cf819e0364081c9f1020313c443940d9882e100c23089da819f18ac2ff829f013f211448540398106014c01d81b702ae00140ea806b013e029466c80d9097e309c0f080cb0aca03ec25681db01fa033c01b8361051e00b401c8c370226213c0758101024a04dc3e984f11021040615d812b0b2210fc1ef8daf0a0a12242bb860c8107020c029803b036e055c00281d500d6) (ReplayFast.packedGroup 6 0x158c00684af0aea15f428c85951b1e0cf40138c5d04f614a46bd81ed000a00b40208067091a05bc05d40678a060eaa01ec3ab007a143c1c1806709aa003418d80ab887205c423785c480cf00f428783ab1742158c2a5800d00ce0d941af828f015615d425483770b2a17642a3826d04e2039c2da8226815700341d5803d0a1e019c1b2835f051e2e8425882d5020a17642cf852080cf2e842b184b3096e150c2ba85d906ee165403382710a4500f61d58ba10ac6152c0068493099e35dc6e7857d0a2e00f41eb835f05d60a3c05583150392089c06d80e1055502ae1d5854b0926003401e83d71aee0d7c175828f099e145c2be85751b9e2e842b185970156103461682ab81d63544110c81509e2162a055c563001a044c2238d73088100f61d58d77099e145c2498dcf1742158c2a5800d0f2e02ac187831b063a0c5411085d10bb6132c05d81a90bbe0ac4155803d1939177e2498b63069235ea155c2ab056a0ac46ca812681570eac26785171aee1e5c2be85750926373c5d08563001a363c2ca82210a5235c42e8833d04f6176c0558629091604945ef40ab801a0eac267857d0926373c5d085171aee1e5c2ba8d8f04420cf42b185971ae217442ed846d04f616542948c430bbe02ec0d480ab0916133c28b857d0926373c6bb80d501321cb45ef45db84f6159c2ed45df8ace11c42edc42d087e2f9a1dcc3b90fd6117c48b455789e2155a2ecc56306ee165413882c08aab13c42aa449d8a2e12722ebc5a7183512062408a2708c229122e8c4ef09e220ec43f820710c1173e23088888b9713bc25045bf89de05fa2dcc42708c22212280c5010b17220c23287d68a03118c23087d4866f13bc2804067801a019c0828336869b14641a6455789b621422aac4db10e1153e26d88948a4712cc2a1853b0bba0eca290c4f109b622ac22d88948a1f13bc43e442d89e20826104842c8a17044c50e45038ff60fea280c4f110d513fe2498565013e006c1f98b6289c3003411382d5095d135626a848108b61174270888289f7003425783b300ce0b5226ac4d5088a11842708a2689ab29142708890897f0e940028b6289431f4c2318872893b003425b836104a5126651a845514ad12362b1831d08e2165a242c45308b628f2240c45b08ba284a23ec4651421025e009809688ef1184521403f807e025c58b444588b611844434441893a07260f6801b0c92072221ec151024d10b6446842b1121109618d80ba883721d421388728833115422d8996882f115c40d4415886608621dcc4630ccd0eae27283aa82e7132c0b9817086e706a4152408d811a320a0b8c4390b3e05c41b943ab87720eaa1ffc46308aa20aa1dcc56710a60ee400684f1099605cc0ca8d5d1146115444943f7887218ea1f6c45513310fa621c82d287730fa41dc430587ea0c1219ec30f06790fa627883e788b6224a1f2c45d08b62842186c30d01750eae1d583ae87bb11ac231882e877313c445443af89e2224a1d5c4f1074f118c3ee4393928e116c4a1417f82fe1a9c4ec439185ee0e3e0488166871b169c0d282788293118c0a4423f847e0e3440341498292201a1c6c46308b2279a1c5c5210a4602ea1c2c20709410cf62b182c306790dde5af859486e7376405d427f8b2a099c1a0425588e214b42cc424f8b2e30ac2ca4249829a2c5a123c46f08e2082e188829682e70c6c0b941f38786091a0c6cd3d109d060617b809113a9050e17b81f2826f09fc13282670b35036663c824e814306046cd404d849209540c6804d0612050c6928c55082a156c2a48a8905da1684050847101b218c405d81ad06820b6c07d85ed026e1f220a1c14304150db618485a11b0636842ca41499022109c40440fb989a052414a8502814311b4050400f801e03ea1aec00f0d69032e00780ca8227003c0894025801e009206dc00f01b50236007808c869b003c3354343801e188a19ec00f06790cde0078440865b003c1c24321801e231a152c00f05490c1600783fe85d7003c61b42d5801e0b5216fc00f0c690b6e0078da8858f003c6b042bb801e35a215bc00f0c5d066e007819a851f003c1474297801e1eda137c00f1b21094e0078296844f003c3614203801e334a0cac00f0329062e0078c2e8177003c05d402d801e00b2026c04d031627a415b818d0416152416d418b809a27ac0c58807040610ec22c80f913cd062e02689ab031606341788d1913d62414113847d058e232c4a181d30cba134c17d826f13d9089e2cf8549057a276422b825313cd062e105804d809a26cc0a1818d044e16742a482bd0575013616f804d053904a60c58328809b0b7c0a1859d0a9206340bf85d908c608fc02687e908da04a46928d2d05f619743f842df828603642a4818d05b7167406389de825b11b409642c7862a35c427f8c5484a711b467c8d9d13e5050e0a1825308b6139450141438286036423184e5102103660a1859f031a0bc406c82bd0a6e15e429c85331a0a243c20882c7011e1794048891f07710b4e00788e4858f003c2cf819f0bca11bc05d8c5b011605ac1ef83c10b150af62ec8571011d03660c682f1043211b43a28141123e33e406c8cf28433115423089dc8287050c231880e8287167c0c682f108c2278422a89fb08da050c3a28141123e373467985930a8a30841368218857711844d4417f88c6))))) (q (q (q (ReplayFast.packedGroup 6 0x28a21a1c343136e11744de434388b611844dc41ed83da369c50c43399b72210219bc45b08c2235218ec8b708b622e218dc45d130906160c28596862b067c18a41ef83de244c2158916862b167c30f430f91f6116c47e430388da3442175c00313150b7e0e88d36858b216c22d8858857321bc22d886c803b04ac00e8142856b285422e8a4684a7006c129417585de05d2158c59f0919006e24b801a855711a4284429d81160b1214bc0b50c61025628a809484db1444533425d9b2e0b7a12cc34f1639092e4ac845b12d5089e4c484531315080e6a9845b0c8107b66d38a4282b70c6418b82028203069468080df162d007e00584db09e2007c42f800b003e0404278815b1a1a215a0adc01f09e21394005885c803f007c27884e5021a007c27884e5020210e41d7845501f2228a086c3e71151007e2788101003e04346868098821b148400fc101003e34342788439021a16e4441845701f2223a086c00b03da040421c801f1a1a13c408681cb02b6133a086c5ef108e043200fc1ed09e2136c080854f0b9e10e41b183830a2e007c048802709f507b60f684f10a9e13c426d866083db04041108d0d03d9088627884e5074e224a0f8c81503e2119422c8a0c8433086422d846310610866522845f104107c640a8417095507be218863283db13c428041eb98ce34dc49d41c987620ecc1bf8370838b351c5088457147503b6076895882ff273c22d89be829305240bf41b794b618da0dac3e508ee28920bfc47d103d05de4868a0e82df05bc181417192de116c4ae416f88ba116c4a54107820e255c22f87f28293118c2308818821711ac1ee8a4280a3042c02888908203040428740fb830603ea082c3a1073104060828493020221142778dcf0396002c2788855083617ba080c14909de04020b5c54b0a2e320a0a4c16f020a05ac2778149001611540b8842101f225c20b8c567085210d421788cf000600640f8416f908a04140b584ef029211840b885530bde357c2b481cb01de19546bb84cf0c3215f428b8d51043226a40a080cf12f105262b3800b029205bc23187e882df118c0bf87f10a2e19b42f7416b820a16840b5816f05ea10cc210854b0afe145c4ef80f9082905be21981b482d706dc27781050a9605dc0b785d70a2e05aa0bbc1b709de04142a5800b09e207142eb851702ee072c2f78461128105de2a585d70a2e15840bb8bd7048907160e281cb0bde0e4a0e2c4cf0a2e277a0dbc4ef036b003414e823f08da0ce412c41778a9635dc52e80391b0e010c68041718016368a0b7c45b121105ae2308902822f255422b894a821b21242f788588217118c22d87da820f118c3fa41058ace01aa076c45512c9039e08b811d067d038e17b869681bb236c4738d4e808b11bc05d403d81ba32242c9401b86c21fea007c8d9190e14941e4400b875600f4005801b0a1e152c2b180450396003c17d8557061e155407380e3004a167c34b82f70441039e07c8d5d0842350a012c5190a960d8c641824b0d11006e0058045001e0c5418e831b007a158c1d5854b001a124c26580bb01ce14642d5802501da34341a18113003503b62498519095e16ac00680bb0a96177c158834f022632741e7879e81cf158c62e81db01c606dc23683951af5002e29083ab00162114686816a804b146424984af0b560c542b1854b001a171c1bc8659064230cc01282b50562038468680ed03d5002e1d5849301ce16ac28c80450ac6152c006800b1a1a0d0c285400b8756039c28c8493095e16ac2168045001e0c3c17d803d0396158c2a5800d07f6177c19b83610562002c29782eb022603840c480eb079a2072073c521007a01140ed81b7001a0eac01382d518ba158c6bd8d0d01a90116007830f05f600f40e58017009200ec022850f0aae15541d984210a5e14840c4859f075a32242444045807a003c1d5804909261fec25780d5099615f40228041063600340b980670b7d03562788099888a224422e8882801f00f42b183ab0a960034007850f013203542cf8b3308da165407185190b560d0c2708a5f020a0b02071c02718ba076c20681ba81ab003c29040998a1e158c00b8049007614845998c890759006e14b8220801f00340078173001a00f407180490756152c249800f06be0a3c6868563003616ac285401b801a00f407180490756152c249800f06be0bac073828f0ac612fc2568d0d004e09ec63a81db0016006c27f865905720b042ee852b021a041c05d80d50132000c085416b921a13c4426410b84f610b42788863088a2f9c44b8207107d039e16180e71b8e26b2071c3ab001e3434249803d0ac6152c0068651095e15d42be85190b2e16546c78173196e31742948d71102e066c04681db05d60a3c0f68aa705720b040858164811b0104022816a80cf066c0b5400f8756124c01e85630a96003403384ad0092177c0f681ef000a003c0ed80e30b3e132c2468b3308da165405d81a9011a310c64e828d05520a5c21e408d89960232071c00d007a019c02483ab0ac6177c0f684930a96003c00284ad0972159c216843f01c61bdc64e836b036a0a340e282a906922e4c5858c0117d63024602817704ba16a2071c00d007a019c02483ab0ac6177c0f681db0926152c1b082eb051e00b407180eb02de0244648416f89e2172a073c2f30679019e1d58493007a) (ReplayFast.packedGroup 6 0x3a42678d031af60aa40eb8665022500e600582cc8043014401c8577021613ac01082cc807308a440b8d0d007103ae47f845b120101e6342846313e100761cf84008037007442782f7071e037c03c8253003a213c17b838f01be01e400d81c2803b007407580f5027a1254681839703860854016413d86c20f02075c01d13ea060417b809102d205e400e8397092a340c2a5863f13ea036c4ea8cc901d6151c2c082d30dae0ef40cd401d859e024417b851903222a4c64583df13ca0d841688169003a075c0e1813d027e053469080b918de1b4a168c51919160d844f280f5059e070c00e414d829a17241af42cf8a960aba096c4b7097a0b44263859f059e269c259812d097d0b4616789a705e212ac517859f182a294448f847c859f0fdc4eb8935059e0b444b982fd099212da168c4b705a20bec167893507ee275c264c4c7064b0c94077865b18d10c9604882f7109e05a40c48324859f24d41fb89d7059e29fc4a68c670c261854519832312e60bec16842cf898e0fdc4eb88f5059e0bec17e897305a3294422d845514f60edc53742cf926a0fdc4eb83230c2a181c1688205040e2a045288495059e11f225fc4bf14dd101e203861a844b20cc0e68224898f29442308a2e8127152c04943f787ee12f625e8a7a87ef12dc1fb8a0909e622d225fc45514a112f622d8a50896f20e42318a50896735e40478a7e87171adc1c541cf839e210a0edc08d03b50276176828d013a0cf20e7c4b3039e359445d44b39166073c479424185ea152c2d08c8081d315742b640958a3212544fa8217048203a41678094895f1c042dd85ea80731594249801b0ff60d9c6bd8dc7007109760e68d1318fe2b3a0e1c1d903ae00b209dc8f908b623da097c8df19ee2462096c59f025902a6177854b025e125434d82171a06070c12e826f0f5202a46098a3080af04ec02b44899a0e06ea1a9c48906a50dbe05c85c08027004c1b7448987e212220c0c029012217240c044ab88c22942254c5490b3a016a049c5110bad01060208092893f1254221428f86c20d9c147449785de35ca246c4e90fc1121e529845b14f90f66457845b11310d161a2845307b112164e0845b13a10dde1bb88dd08c61f9a23ec45514dd0f061e08ca888ef24bc22d891c86d30da4082446b925e248448e437788b615aa0e3c1c706ed11064e1845b13a50eee6a583bb0175085610a8142885704f417443779a3e26ea0a3c51305e20ddc699814686ef05041bb442588e6358a0a6cd2902990c7e28d8b6505ea168468482af0a720c146258c210122213c58b80df063e173422185910ee50c162d082f50612243c2088d83060a16520eac6d303aa04aa1e7c3f107e6166218fcd090b2e060c26b814c848f0f0c289808b07bd051e1e1896282770f0c09d844e80ab015413a814680ab06941998487071a015434f8246812f0c7c15b403f807e025c0a641d583720752025c1dd00950c7e10e825c835b147c1e7417589d60c7a042c5a705da18fc29985390a260c2458386b10822360c2ca8bd50a0a06b41ef83db010a0d02097c3c305fe05d42a0812e878b167c1588563087e164c59b846f0849016606180588757167c6be4335893e0f12169c5750855070e24f83aa80cf0cd4033414786660b4a097c147025d012e0e0804a81cf0bd431d80e71a01012e2d085670016007c42984410ac2147c24d81bf0b2a012c2848579038511a628f80fc829307040a484eb0a0110f60ce8278849309cc1a0402b80562c9204bc097020100fe0d282f5007d04060d28101049110762cf85e484730bc4641416385ee058c11c8340866f14642a58c3885570cdc21e422b8996147c2b085c701622cfa112c5e90bf903a617782170555036e1e18443059e085401680db08a21dcc074822a812b0254021841c83832e8400f416d820a0eb402640d782da0892025c04b01ae0702232c51f11b1111e1cb843e888b047c24540f381e62c0a220c659116102ce11780b3064510fe2938525017510f646e845d11a110de274888a886b22642748a4e885f16841888d8e87030dfc1c043778786235c22785410b0e110a18fc37708b2118c4474209841222bc44f842311310956236859f1aba048c24142118ca2007a05ac5a1016a02dc189825480b3167c28f8dd700b203f4108831e87af0f5c32c43e1964a0f821aac3550b310d66534804c85ab15f41ac84b500f20b52216c50d0a0e149c30b434b801e0d2c643431f88e20c7a0f1c64903c61652215c53b0b02141a10fcdc30b2505b610f8c49016a02e4293816c885311d462843c5878a106e292850684b70d3c12d441787de0aca20acd5908aa118451043d78936147c2b08c17009614242638d8485170a2c1eb89c6879f15841e743fb88b626721f3c97708b625d21f2c46113150f762428a6508aa29121ebc205026213b21e7c49b199a305c264439387260f36520845910490e666078398875f144c1f143ab8782325a1d4cc2507510e061c0849b16790dbe014836e874f0fcc687439993c60ff4501439597ba12f46034237846e35fa1c4c38917510e4e231868687131a041c4438384ce14b21bbc7d908aa1f5a1b5c56301610d961ff8a3b08b2207a1afc13f00590c8609586d319160ab40dc807b00920d2c19082b7146e348208bc437022d0d2645e845b117d0ad615a846108b6)) (q (ReplayFast.packedGroup 6 0x82006c00d00d6002c165827b09ca13c408681dd178a10e45f88109025d003613d81dd039e214c0358bc505960034010409f891a20da006c00d02e502662318898812f11b40588273166501fe2d08c7280cf029413385d480af017c05e8c9880a307bc235403787ea02ea010c021006e08a40338003012e0c3c01b80210452019c0018097013e0a1c028829b0341014602b807f0a2e027c143803700a2008411480670006025c1f382a3003e044c2fb86130c5a1854194832305f63494233847b18da0bac4ca84af08421564201841f01aa12ec298407f813e0a1c01b80210452019c0018097020e015c0cd8d3903a617f414985f50c720d6c11a807f03fa13da04bc05100ce0264059809702060ae204cc097006e019c04f82fd16ba314c1038218812f026404f8067006e0e145ae4067806e08a402b85130042019c09e83c3012e1254216813f0939025e02b806703e6027c028809701d203fc269817e812f015c03381f3006e08a4010813d01aa134c0cd4067813e014401b81c700ce03d417e810b1229019e02b8021018e0afc27281ed012e019c46c40978042015c06382bf0a3e136c1ee4067843a086c6bc8495072e152c17885130c8a141c1de8a9304de025c016858502b603840458066818f15242ce80c68217314c1a240e985fa1814145409f813e04ec04f802100ae00dc1148203027a03a414482c504ba073414d81710bfa0f0c2fa81f3045e042c10284d3190e092a085c09f12b6116c4b640ff80a21212075cc5d004e1032059c0510881027e005809f037a04b426f83d8813f042c0058057006e08a4010809f057e15242ce80c7068a06b407a8103147d027e25c810b0016003402b803703e602cc04f80eb042902ce08580b3021600dc0e9802100ae08a409e800b09d203fc10a8181090d03fe2b18051006e08a42ce81e304f607740d080ff0431042e00581bd08ed040e12e803681d7121c12e83d881ab008402b803704520f7409e81d48167015c01b8229004207b40da813d03e6066c0c88188813301440754057806e026405989c902ee073402b800b02dd02ce01b8099016607340bb40b3806e026411480210166000c15a810b04ba05da059c177006e01441a18099143a008402b816f0166042c62982fb18aa147c26f848081670bc4146814102060ba417d82050165015e01b80510686026450e8021106628cc32e85fd02160bec2fa82f1028229e4173405180a203540af40518042014401b8229027a015c00f815e836b29cc22d8a4a80af168428983c3048e015c6258c1d0a0e143452c835c82bf057c23b815f02ee008417a87c90a2e057c0da845b109a13a449541b5923213a4424415f80a2008417a80370452057c2a581b5042a16943e48c810a22000c0854215806e08a401089c9027a044a0dac02102be152c17a8037048216842bf8511056a097404c415f82be0a8401081b504be06240288037045204f40cd819184ba04320c4c40f14e9057e01082f503121f240af4189831200dc0288229004204f42898215032213a410cc8ad08b6225a10ac4e9034107564c7845b133d0686433845b10c90646144803703a6098a0c0cd13065617ca083c021006e08a4001899108b62682074c93708b624e2028c0e900a20d12074c02105ea03a43e482be81d328740108181048207b2028ca1d0a2e13a40f6403781d201440108037020e075428d831f055e2d940d081930a6a10fc2214107806e03a402882cf0322041c15f41d581d2014428d803700420abc2d08b650a6e14e4299842508520c1416d81d483cf0cb4156419b87f62632028c0510323064407480370b4a152401082f5190223ac27483388323008425480e9806e0aac01082f501d2169434b81b5031313a404c40e981aa272206ec169040a32e201bc03701d203720c0c4eb068905860db82a081d3008407489c900360a84074815f89d20f62098cc690bee17e414482f70286081416b8c7d026206241c7414d85fa0c92089c99308b6268a074c02101d20d0c00d84e502fd03a601080e9143a006c083c4e503d903a600f800b004203a40b78107036a07044fa8177039628cc085410781d213ac04c40e9803e00840a3801b001607cc4d2893109ca0c9417e824a81bb00dc028c02101ba0aac09e805101d223ac28b81c1003e0f0c24a842c81d30144275833880a3238c22d88f0806f044c0108107055604f402888c5067206f41a482fd03ce0c8c07486150c260c7416f8d3711d6072c01b413f827e102c46b413d828e000a089c0210952008417b80990b3a1a5c27481b48217042c1f289868217116c18d41078042287425480dc81eb106411340e991da116c47040519182116c461403983960702010c3b900a20084274810a8043014440e88170a96145c01c857f0042197c17982ed06ee1fe426f825d0432208c28f849e8043152c40e88170a2e00840838051007215fc14384f1059a156c07487f905de0ddc11284df02be01fc10c82fb0b92133c6c784931a1a328c6bd40e9902e145c01081071466079c0e584cf043100e6028859d09e20b32010c0390042042c27480508043152401088170a2e058204fc5170abe15243808d0d09260d9c14785470226027c31240218042086426f8050804300e402885770afa2074010837705de205c1df85650af613a40858d0d0926) (q (ReplayFast.packedGroup 6 0x360068017009a008403a81c1004a007c27884db01ba2292026c00d002e0154039804d004201e418a817480f3025c03c8a1f08c228ea03cc999139628ec23180791055025e3d3859f05de071428d8c830a7214cc20880aa80f30534005896480ab008409a8337009900f621c8054805302f42d7818c802f01c400680790a32152c1c982f71906006c6b3400d80e2005c01489fd001a025c01e812c812f3434202400d80e20032014c0170051020630089f6805301c4014807589e20102014c27b001a002c00f821104da0b2c1b1867d17e5005e0398071002e27f4014880b08c6279a014c04d0a96168417a80f90afd005e03a8029002d01b61768093071a069411b8ccb03b500a600f84f109b600a445240178f5e23a44538081002e266c12e8a71005201b2040c8a711d21ebc4b4803d044a04b4014842f1a1a29c4511825d0102266c41683e9000501d603a8079914e13a4536407589ca007c26d8a6b0ac2168428f865906f216541c08309182d01ce038892909e2212a038c55b0f760082037c02b079101b626f812c807b137c45340398b420cfc0d58020802f0bb419e401381ca002c08684f501ca00f427284db00ea126c00986dd002e07040798078802f004c07284db00ea139401e810d01861b62009c0e50026005c32784db00ea139430a810d06460bec0368469007101b6072807100de01cc11885f300da025c34640718d2201b627880e4807b039401e84f10d2900f600b8603021a0394009803d0aa60a9c0f2865909b601d201ec6e100e601c462b81cb01ca0704272871280731ecc26c879a802f181c086806d0072027400b876501ce1c8c090803d0f11005e01c801708aa015c09087a4802f115404e8607021a01b42a584950152006c68180168153128c08686eb0ed633c40824017807a005c054409d81ea03ec0e5810b013a040a085c5f100de01cc11686ce81eb17c403780f502161b3c35f86a2821703d42f8806f00e6040c66886bf0d19040e36686bd08aa1b54303810d19e2118c36281470cc503ee0e080e481eb17c4037807304621b6201cc4610042000422b87808027039407a80130aa61544387401381ca004c272803900e201cc27885690d5e1a340e0854b01f6072c62b86a30d2a10c41768c230d5503ee07280f98a22007a07ac00b01c9039e67886f08153181c08580e719e202a2073c6070e4633c408540a988aa1c9a01cc64f0c0e004c072803909ca02a411183370b4208a436e82f30f861bec67887290612085c07a40a981ca139405486d90d8207043278613039634dc35e40a98c9e02762f8806f00e608c201cc013013a193c07c860719e21c8c010860719e2115400087268027039400586e50e0e0394037807300261b1c0738741012e17cc01c823280271c1c072801f00da04843a08103012e182407d80a90e6e004c089410381ca01c403989f50e32040c0e0412189ca0392089c4570e79039e037807301cd043600f80e481f303e4010410b8dea115437840e580ae0394085845908c61e02085c67b08aa19da082c71d00261dc2081c1cb18ad0396081802101ca00043d640e581ca040e1f5802081f71c6467886e481f31bc422a80010de9039e6688d570be5039622a879281c30c2c18640db8c22095a016c02d04de374a06ac19304f100de0be8036818f07a408140b183160d02052cddf0c8d026617b8052812f17ec01c8d3680af00040104013872e004a017c02f00ad025607d814a8107169c073407f887618ea03cc0c318ea1192020c4a1014a21e4439826b048900f600d80a88053147c2b0807f01a9005e1df80da8027038404a400188da167c00084c109960c0c54f83731ab900066ae8001076e0dac236859f1a5a0ac454f819f082e0dca000c001002611b4692824d0b3e1a0a009c1a900022a7c236859f00260a9413983f3090602ac12a812106b1004e0bd8001002e0c5c058853d119211b422583510002167c0cf81f500f2167c2418439009a004c082401788da02c429e844b06a22a7c2cf80bb077620f421c812106d20132000c26908da167c00080d300521a5c17783310b32099c069826908da167c0cf8199002e0fbc0204029991e0d5200bc44f08960acc29e8597026e0b6434b40018a9609a4236859f000203e4227844b02f214f42a284090b2e094401e8cc102820b64643857f064e007c21d84390246048409680830f2e12b40fc8a4d0132031a000c26908da167c0008c7b016216641a8853d1192330446c801f002e0954014408387120a444f84029825a07dc1ca4017833e007c2cf80b9062e07d401483cb02d6005c17c40798242120a000c3ef0002010629681a90332111a000c26908da167c61f8527003e0d440008697002f0b2c2418439024229a403c400187de025c29e88c901ca11b4293853b04e209cc59d859f00020f2c6c08029002e33ac0cf81f4802f005c0148c5d05a900060b5851702ba0104236859f0906095409080008083010410684b480032fbc5268bd317162bfc041800082130fc41d341078b422eea079cc9b0961031e3f080c701e5040e1838bb281ff073c55540f58afe14e417140e98a221dda06ac42f01a9038624a82ff03ae07640a283c700590376288822b0ca10356249851108ca185c25840c7904e0dd440840bd85ee024406e81428167145420d40a588f2) (ReplayFast.packedGroup 6 0x21a003c0330972009c008854b0a6a14cc2bd85490af200e45428aa9156600c40d884cd005e08a412b806b1622018c003837f0b62139425285e7086a227c55e804f00860e8c04d837115860f44211801c807300445428aa903f62aca017c5490a9600440178aa88067152c2a48852804f152c2a4802710a500be00181ce804f004454283a1001612e456284c3157e0eb41d88029018a00440138aa90402018c2d985bd005e2a44018806102662b02017c5b70bc6004408e812302222a5c5528a9d006605641fe818e8053004455d40278092055a011c01103fe2a12008c011002b152c2a4806a80230054008807b004601dc5a48b5a803f152c2a48051041202b40e881b714c1005602080290a9615244298cfb0a5200a42a4854b10a614cc29a84cd0072007c01783870af615cc16d8027032e317c0df8c6b01960b1c2cb8475002a00340c18459007e2da439681430232072200fc0410a6a15e40108135003e098414040298a6a15e4014826101560082013c57b0ae60b0c013827705b603840cb833e8053000c0228573005200bc13a8053017600840cb861e80a714cc084403f8a96152404f402f8a9614d4299854903d2170c13e806710a500a61c3854b0a92028c05380d101a6033413b8029039e2a0c5518a8f005e34ac01f83d3155d00be547805f0b6616f42bc83d107c600bc019814f02a62a5455080df02a1011601c80418ca6008201fc54b0a9206ba01cc36f18e214cc2b980bb04ca16b2014c54b165e0b6c0ee40278a9615240ee80fe801f03bc014400b80e2000c4f8802108aa00044fe40038042002c00780270b3e007c001805901c6159c18a824c804f009c01f800b003e000400184550082125426d83d70072105201fc01f001e00fc22a80418016007c001804d09ca256448c8567014a196423481e505f6020201fc54b0a2208e200bc5170a960ac40008013092a0e5c1e281a30116316c147801704b5003e2728001001e0d92013c00109de0032007c01f001e0004277823e801f000c007859f004e0c9c17c8001002607041b183af030e3182013c00103e1003e005800f09ca00041b2400f803e145400984950006167c02c81c1072e152c000807900aa003c037823d00a5004e0138013004200fc000855b008100fe2b080210026009c000845509b62492013c045004e020c01f4045804200fc00084e5093200fc2b1802100021394076803f0026109c299802100da009c000859f09ca011466286550c3201d42b880cf07d901d6009803f0042000427283fe808b000c00084551395009e01f8013004200040228075007e01b4010859f0ac615342998085004e0264272814903960cec0f5408580ea00fc00980210002158c04281c508c211540e988d280eb00fc01080010ac601d40e081cb010b17bc08b4075807e00840098001008b10cc022406d803e00fa022c4550019010622a8928807f156c2b0812d00420004009845509ba0032009c55b0ac200fc009812c807f00fc02281c1003e14440208021000214ec03a4045807e158429d8038808300fc2b185610082000c00f80270382155c26d806c808300842cf803f01c600042ad83cc807f15842ad80a48073136c27780c113d900de0128106804f14ec29f802680570094500402799761634656402580ae0c2454482ed034e06740d58d2f0592000c2d080250a7e1584358812d03be02ec1e780390246047c1ce83b109be0102012c30915120bb42d08d830b2a0a5c01b40178d4a332452a400f8a4a0cd410f80b28007011419b801f0016003c001804504820214184809300ae1684012836c801f01140e08045092a005a001c093008a152c02b85a10382000c00580270a22125421681e1005606ec06b800e804f008402b8003004e029c05b803f03e1009e197804500420704049854b00ae009c15d848903e20bd40ed40178126152c02b8016804f0114010800300160704049854b00ae16842ca80270926005a013c383071a07c200bc027091203ac2b740038b42024c02281c1002e025400180af0612360c02b843d187609f204ac0450126168418485951b06152c1768057012a03a422440178126168418485951b0601142a582ed00ae005c04a84490a221312049c093012e0272049c0a9008a025c0e080210ac2152c02b82f50126320c00b808d016a1eac14188290b1e0e32054c021012e069404ec05703e1025e02280838ac214ec03cc0c10a1d01d610880f318ea0d2a025c59707ea1652022c02104420bd402b85a106660694022804b105211bc16d810704160d02025c1a507550116110833300ae012c03c807506220c2408088290116011203ac5670442012c03c807501fa214a03cc5a1062607a406a40758b42069417a8075066620a423785910176022c041407584ce0922039c34f07c101b60e5806d127e24f463386130c2a01cc4b6812908ba1fdc00d895080e7167c00080e312ce11643fb406d80da21c4278812d00e627442d180e31006118c026407390e213c4096859d08be038c401406d80da072c519406d90d213c4096886909e636944c040558a3212540a28217190e0d3437b404d80da015402689c080ab01cc02a89c480e700842ae87ba80db01546d289c480ab13c4436404d90da138c4d5401389be2262004c0130011009612780c6802f0c242d080e300d9)))) (q (q (ReplayFast.packedGroup 5 0x1de16380131665002e1fc800a801b113c006407588a20032039c475001901be239800c80db0504006406b88120032032c2f100d5015e177805700bb00e4010405780ba115c02b800c80030084000806480d70a5421540078392001a001c003086d00c6001803080d3000c096406780060e62032c0030725018e001877a80c3000c50b405f8006254a02ec0031221016e0018a1a80b3000c515405580062472029c00311c501460018992809f000c44c404980061e3a022c003011e35e40184043800200743d5808b0a39010601080030002129a01fc44d001900f651b800c8077007401040398a360072011c2f5004500d608a803d00fe01aa018c057006100ce184875a8063003422a8a4e802300840008010805f00040064005800a01ca014c00506a5009e00282588047001431f401f800a182a00ec005190500660028b76802f001402d4015800a15fa008c455001b00844b08003001a1012007c00f0261003601080050b3e007c4cd801d00b623a4494800d002a25a42738a6d002e004200ac0050b3e007c4cd801d00b623a4494800d002a273412084e714d9005617e8019146635bc0e5801514d9007e002801d057a35e4536401d800601c41c9401583822e84538401194e20974453400787620ecc2e9837d06e100160038029023e001421085730916152c2a4820909d20582002c005158e001c0928028800b001c014801f0a96077408c8011023e001400a80030a6a14cc2a4801d10a610d43e684cd07e60e940138023109e00fc0788a96804f009c00885790a96007c00381dd0af600ec65880db07b600bc56f4027800e00a42bc857b003e152c0ee803b1962046400880db021e0324597811f000a0054299853903160b04013402f803e001c01d8029196206e42bc811f0af6152c0ee811902ca004406d80c9188e2cbc29c8537089600bc05d8273006900be00380290af6046429985730142165a011c029000e007c08f85790af6152c0ee803b1962046400880db15be059400a80050a6614d426683a50a6e04940648d2b06f60ea4628838a803f00a4003812500222b0c0118029000e15cc222801f021e0552011c023002a000c00383a5005e00cc0088031155100ce0088abc8063152c2a48413094a293a017c0111585008e014802f000e0494011402f884200a4003857302322a54222801e804f001c0348029021e0494008857b0ae61524338832f0161008e08c8a98803b15cc30f4007804e00442a58549006612e4003801d150a2ae455980c500ba179c2d88b1100c90076008802700462aca003c0110a96001c0ee81b918ee08a46588049150a2a4455e83d50736) (ReplayFast.packedGroup 4 0x29c64f400582560bc4048851b04261ed41c8808d05c20adc00980048037146c109820f0f6a0bc403682e5072211fc14a829d03ce006a00ac019041e08143da802d00ae003401882f1002a007403682e50a8a0a1429f803f00ea16540378073076a15d405d8cb3011218f412b81690bf60a6200ec07b0b3e016200ac019040a0034018802d091e015c27c863d002a01b422b805f080e016a00ac01d001a00c4016848f0032081427c863d0bf6015c17882e5050a00541218d1c803b0bc42cf8587003a0b942a28059007d00762cf805900d9006617882e700da0064369806080330bc4173806d001a00c400c851b0007115c001401985e20074171853f0a8a0b9c036813900ca003401e82cb18c603645038c6f00322f1c0c28126807b02e41338c9f0b3500b600680410186214a00dc03d007e01ac016400d85e2003428c801d00360162006c05713ea010400d82f100da125c34b800d00de01cc2c485870b061ed417382e5040a083c2a282850a8602ec03a8089076a34ac3c2816909a20d1c077806903960a7c24884fc801b01b4178800d007a00fc03e854106ae146401681c3008e12d2006c06d0019018622b845500c101ee009859480f3169c009846f058e09fc05d4077816e028c2388076809f015402981cd009d0166229845700b1)) (q (ReplayFast.packedGroup 3 0x8d419180bf0602002c004400d83960044026800f009d000e0018014800f167c00b824100460bd4199804300f100160108061005d000e2ba80030a260112001c007000a0bc46b9806d001a000c0184005800a001e178805c800b008400280070b12163c18c8317001a0bc4237801319be02ec04481b302ce0b74013801907d206cc014811b02d900662c4848a802711bc017819508ae018a003c41d0041001600285a1003e00ac01b8025006a1ed4006801305b604e4019806702c6046408e80f7000d004e009804a800b0064002823b002b0bc401d400580320054095801b05e200e4107802d09ea001419081e702fa) (q (ReplayFast.packedGroup 1 0x1a004c001000a000c004801100a10026004801100a900260068c670c2618542fe85f5029e008400884790b3e067c30f8049009a005c6dd80530652) (ReplayFast.packedGroup 0 0x7100020024002800300420cbc0ce882900ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18396 : (runProg 6 (evenMask 217) (s18396,get4 s18396 0) p18396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h52 h56 h64 h76 h84 h90 h104 h106 h107 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u55 := (R u56 (R u52 (R u40 Z2884 40) 52) 56)
  have u54 := (R u56 (R u52 (R u40 Z2890 40) 52) 56)
  have u24 := (R u56 (R u52 (R u40 Z2897 40) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s18396 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4984,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 Z986 52),Z5689,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u40 Z2052 40),(R Z7737 u28 28),(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3572⟩,⟨⟨Z267,(R Z5136 u84 84),Z267,Z267⟩,⟨(R (R Z1233 u84 84) u120 120),Z5864,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2490,Z4100⟩,⟨⟨(R Z517 u12 12),(R Z5345 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1556,(R Z6830 u24 24),Z1556,Z1556⟩,Z2755,(R Z4300 u90 90)⟩,⟨⟨(R u71 Z745 71),Z5527,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1797,Z7203,Z1797,Z1797⟩,(R u127 Z3242 127),(R Z4559 u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5016 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1072,Z5727,Z1072,Z1072⟩,Z2242,Z3645⟩,⟨⟨(R u71 Z319 71),(R Z5165 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6238,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2556,(R (R Z4150 u84 84) u106 106)⟩,⟨⟨(R u76 Z590 76),(R (R Z5388 u90 90) u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1606,Z6894,Z1606,Z1606⟩,Z2863,(R Z4382 u106 106)⟩,⟨⟨Z798,Z5568,Z798,Z798⟩,⟨(R u52 (R u40 Z1837 40) 52),Z7303,(R u52 (R u40 Z1837 40) 52),(R u52 (R u40 Z1837 40) 52)⟩,(R u127 (R u126 Z3294 126) 127),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5066 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1110,(R Z5766 u106 106),Z1110,Z1110⟩,Z2295,Z3809⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5225 u106 106),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1393,(R Z6510 u24 24),Z1393,Z1393⟩,Z2655,Z4195⟩,⟨⟨Z635,Z5443,Z635,Z635⟩,⟨Z1656,(R Z6948 u24 24),Z1656,Z1656⟩,(R u121 Z2961 121),Z4447⟩,⟨⟨(R u65 Z851 65),(R Z5612 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1903,(R Z7501 u24 24),Z1903,Z1903⟩,Z3382,Z4676⟩⟩,⟨⟨⟨Z164,(R Z5103 u84 84),Z164,Z164⟩,⟨(R u71 Z1158 71),(R Z5805 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 (R u46 Z2365 46) 62),(R Z4052 u84 84)⟩,⟨⟨(R u65 Z421 65),(R Z5272 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1490,Z6793,Z1490,Z1490⟩,(R u52 Z2675 52),(R Z4255 u90 90)⟩,⟨⟨Z692,(R Z5474 u107 107),Z692,Z692⟩,⟨Z1744,Z7069,Z1744,Z1744⟩,(R u127 (R u121 Z3055 121) 127),Z4506⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5657,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1975 u110 110),(R Z7634 u24 24),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3471,(R Z4919 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4993 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1038,Z5700,Z1038,Z1038⟩,⟨(R u121 Z2126 121),(R Z7755 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3593⟩,⟨⟨Z287,(R Z5143 u84 84),Z287,Z287⟩,⟨(R u57 Z1242 57),Z6002,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2504 u104 104) u110 110),(R Z4124 u84 84)⟩,⟨⟨(R Z545 u107 107),(R Z5356 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u127 Z1583 127),(R Z6841 u28 28),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R Z2767 u125 125),Z4322⟩,⟨⟨Z758,(R Z5543 u106 106),Z758,Z758⟩,⟨(R u40 Z1819 40),Z7232,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u127 Z3247 127),(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5029,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z5734,Z1076,Z1076⟩,Z2247,Z3691⟩,⟨⟨(R u71 Z324 71),(R Z5172 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1369,(R Z6358 u24 24),Z1369,Z1369⟩,Z2592,(R Z4162 u84 84)⟩,⟨⟨(R u76 Z594 76),(R Z5395 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z6919,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,(R u127 Z2868 127),Z4399⟩,⟨⟨(R u76 Z802 76),Z5587,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z7332 u24 24),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,Z3319,Z4631⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,(R Z5772 u106 106),Z1118,Z1118⟩,Z2336,Z3835⟩,⟨⟨(R u71 Z361 71),Z5247,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u76 Z1439 76),Z6718,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2661 u116 116),Z4206⟩,⟨⟨Z647,Z5452,Z647,Z647⟩,⟨(R u65 Z1689 65),Z6973,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 (R u121 Z2992 121) 126),Z4464⟩,⟨⟨Z859,Z5625,Z859,Z859⟩,⟨Z1919,(R Z7515 u24 24),Z1919,Z1919⟩,Z3390,Z4695⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5110 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1167 71),Z5821,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2427 u63 63),Z4064⟩,⟨⟨(R u65 Z430 65),Z5290,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1498 u125 125),Z6806,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u56 (R u52 Z2679 52) 56),(R Z4268 u90 90)⟩,⟨⟨(R Z703 u110 110),Z5486,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1759 u106 106),Z7078,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4520 u107 107)⟩,⟨⟨Z938,(R Z5665 u106 106),Z938,Z938⟩,⟨(R u7 Z1990 7),(R (R Z7642 u24 24) u55 55),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3500,(R Z4940 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5000,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1053,(R Z5711 u106 106),Z1053,Z1053⟩,(R u46 Z2149 46),Z3613⟩,⟨⟨Z293,(R (R Z5150 u84 84) u106 106),Z293,Z293⟩,⟨(R u121 Z1277 121),(R Z6058 u24 24),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2518 57),(R Z4131 u84 84)⟩,⟨⟨(R u76 Z582 76),(R Z5371 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u127 Z1588 127),Z6856,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u126 Z2803 126),Z4344⟩,⟨⟨(R u76 Z785 76),(R Z5547 u106 106),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u52 (R u40 Z1824 40) 52),(R Z7250 u28 28),(R u52 (R u40 Z1824 40) 52),(R u52 (R u40 Z1824 40) 52)⟩,(R u127 Z3257 127),(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5037,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R Z5753 u106 106) u107 107),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,Z2254,Z3753⟩,⟨⟨(R u71 Z328 71),(R Z5178 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1378,Z6386,Z1378,Z1378⟩,(R Z2608 u116 116),(R Z4168 u84 84)⟩,⟨⟨Z599,(R Z5403 u90 90),Z599,Z599⟩,⟨Z1640,Z6925,Z1640,Z1640⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4414⟩,⟨⟨(R u1 Z814 1),Z5591,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1869 u104 104) u116 116),Z7419,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,Z3351,Z4650⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5083 u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1125,(R Z5781 u106 106),Z1125,Z1125⟩,(R (R Z2346 u110 110) u125 125),Z3860⟩,⟨⟨(R u71 Z366 71),(R Z5258 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6751,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2665,(R Z4216 u106 106)⟩,⟨⟨Z653,Z5459,Z653,Z653⟩,⟨(R u65 Z1698 65),Z7037,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3021 57),(R Z4478 u107 107)⟩,⟨⟨Z879,Z5633,Z879,Z879⟩,⟨Z1924,(R Z7568 u28 28),Z1924,Z1924⟩,Z3425,Z4716⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5122 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),Z5833,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u127 Z2437 127),Z4076⟩,⟨⟨Z459,Z5296,Z459,Z459⟩,⟨(R u126 Z1536 126),Z6811,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u56 (R u52 Z2684 52) 56),(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u7 Z713 7),Z5492,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1763 u106 106),(R Z7157 u55 55),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z3121 u116 116),Z4531⟩,⟨⟨(R Z964 u84 84),(R Z5670 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2021 71),(R (R Z7693 u24 24) u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3528,Z4954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5006,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1060,(R Z5718 u107 107),Z1060,Z1060⟩,Z2196,Z3619⟩,⟨⟨Z298,(R (R Z5155 u84 84) u106 106),Z298,Z298⟩,⟨(R (R Z1309 u28 28) u30 30),Z6154,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,(R u121 Z2542 121),(R Z4142 u84 84)⟩,⟨⟨(R u76 Z586 76),(R (R Z5376 u90 90) u106 106),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u127 Z1595 127),(R Z6868 u55 55),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u126 Z2816 126),Z4371⟩,⟨⟨(R u76 Z791 76),Z5560,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u52 (R u40 Z1830 40) 52),Z7294,(R u52 (R u40 Z1830 40) 52),(R u52 (R u40 Z1830 40) 52)⟩,(R u127 (R Z3261 u125 125) 127),(R Z4596 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5049,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,(R Z5761 u106 106),Z1105,Z1105⟩,(R u76 Z2286 76),Z3801⟩,⟨⟨(R u71 Z332 71),(R Z5201 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1389,(R Z6450 u24 24),Z1389,Z1389⟩,Z2613,(R Z4182 u84 84)⟩,⟨⟨Z628,Z5424,Z628,Z628⟩,⟨Z1650,Z6937,Z1650,Z1650⟩,(R u121 Z2953 121),(R Z4430 u106 106)⟩,⟨⟨(R u65 Z843 65),Z5601,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1898,(R Z7446 u28 28),Z1898,Z1898⟩,Z3357,Z4656⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5092 u84 84) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z5794 u107 107),Z1129,Z1129⟩,(R u62 (R u46 Z2358 46) 62),Z3868⟩,⟨⟨(R u1 Z389 1),Z5266,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1476,(R Z6768 u24 24),Z1476,Z1476⟩,(R u52 Z2670 52),Z4231⟩,⟨⟨Z663,(R Z5467 u106 106),Z663,Z663⟩,⟨(R u65 Z1704 65),Z7056,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3034 57),Z4490⟩,⟨⟨Z909,(R Z5653 u106 106),Z909,Z909⟩,⟨Z1960,(R Z7590 u28 28),Z1960,Z1960⟩,Z3443,(R Z4913 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5131 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1229 u84 84),Z5843,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2454,(R Z4084 u106 106)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5320 u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1547 u90 90),(R Z6817 u55 55),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z4288 u90 90)⟩,⟨⟨(R u71 Z733 71),Z5521,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,Z7181,Z1788,Z1788⟩,(R u126 Z3204 126),Z4546⟩,⟨⟨Z969,Z5680,Z969,Z969⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z7714 u24 24),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,Z3564,(R Z4969 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4986,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z991 u24 24) u28 28),Z5691,(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨(R u57 Z2086 57),(R Z7741 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3574⟩,⟨⟨Z268,(R (R Z5138 u84 84) u106 106),Z268,Z268⟩,⟨(R (R Z1234 u84 84) u120 120),Z5974,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R (R Z2501 u104 104) u110 110),Z4104⟩,⟨⟨(R Z518 u12 12),(R Z5352 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1579 u63 63),(R Z6832 u24 24),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2758,(R Z4306 u90 90)⟩,⟨⟨(R u71 Z746 71),Z5530,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1813 u107 107),(R Z7217 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u127 Z3243 127),(R Z4560 u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5017 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1073,Z5730,Z1073,Z1073⟩,Z2243,Z3647⟩,⟨⟨(R u71 Z320 71),(R Z5166 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,Z6294,Z1341,Z1341⟩,Z2560,(R (R Z4151 u84 84) u106 106)⟩,⟨⟨(R u76 Z591 76),(R Z5390 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z6897,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,Z2864,(R Z4383 u106 106)⟩,⟨⟨Z799,Z5570,Z799,Z799⟩,⟨Z1846,(R Z7309 u24 24),Z1846,Z1846⟩,(R u126 Z3302 126),Z4624⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5071 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,(R Z5768 u106 106),Z1112,Z1112⟩,Z2310,Z3823⟩,⟨⟨(R u7 Z339 7),Z5228,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u76 Z1426 76),(R Z6518 u24 24),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2658,Z4196⟩,⟨⟨Z641,(R Z5444 u106 106),Z641,Z641⟩,⟨Z1658,Z6959,Z1658,Z1658⟩,(R u121 Z2962 121),Z4448⟩,⟨⟨(R u65 Z853 65),(R Z5613 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1905,Z7503,Z1905,Z1905⟩,Z3384,Z4679⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5104 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u71 Z1161 71),Z5817,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 (R u46 Z2367 46) 62),Z4055⟩,⟨⟨(R u65 Z422 65),(R Z5275 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1495 u125 125),Z6794,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u52 Z2676 52),(R Z4260 u90 90)⟩,⟨⟨(R Z700 u110 110),Z5481,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1750,Z7070,Z1750,Z1750⟩,(R u127 (R u121 Z3057 121) 127),Z4508⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5661,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7636 u24 24),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3472,Z4925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4994,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1041,(R (R Z5708 u106 106) u107 107),Z1041,Z1041⟩,⟨(R u121 Z2128 121),Z7783,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3596⟩,⟨⟨Z288,(R Z5146 u84 84),Z288,Z288⟩,⟨(R u57 Z1248 57),Z6014,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2506 u104 104) u110 110),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u76 Z575 76),(R Z5361 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1584,(R Z6844 u28 28),Z1584,Z1584⟩,(R Z2769 u125 125),(R Z4330 u106 106)⟩,⟨⟨Z774,(R Z5544 u106 106),Z774,Z774⟩,⟨Z1820,(R (R Z7238 u24 24) u28 28),Z1820,Z1820⟩,(R u127 Z3254 127),(R Z4571 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5030,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,Z5736,Z1082,Z1082⟩,Z2248,Z3715⟩,⟨⟨(R u71 Z325 71),(R Z5173 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,(R Z6362 u28 28),Z1372,Z1372⟩,Z2596,(R Z4163 u84 84)⟩,⟨⟨(R u76 Z595 76),(R Z5397 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1633,Z6920,Z1633,Z1633⟩,(R u127 Z2869 127),Z4400⟩,⟨⟨(R u76 Z803 76),(R Z5588 u106 106),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1866 u104 104),Z7384,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3324,Z4636⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5080 u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1119,(R Z5774 u106 106),Z1119,Z1119⟩,(R (R Z2342 u110 110) u125 125),Z3837⟩,⟨⟨(R u71 Z362 71),(R Z5248 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6720 u24 24),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R Z2662 u116 116),Z4208⟩,⟨⟨Z649,(R Z5454 u106 106),Z649,Z649⟩,⟨(R u65 Z1692 65),(R (R Z6982 u24 24) u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 (R u121 Z2996 121) 126),Z4470⟩,⟨⟨Z864,Z5626,Z864,Z864⟩,⟨Z1920,(R Z7518 u24 24),Z1920,Z1920⟩,Z3413,Z4702⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5115 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1169 71),Z5823,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2429,Z4068⟩,⟨⟨(R u65 Z431 65),Z5292,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1499 u125 125),(R Z6807 u24 24),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u52 Z2681 52),(R Z4271 u90 90)⟩,⟨⟨(R Z704 u110 110),Z5488,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1760 u106 106),Z7095,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R Z3118 u116 116),Z4523⟩,⟨⟨Z940,(R Z5666 u106 106),Z940,Z940⟩,⟨(R u71 Z2016 71),(R Z7648 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3505,(R (R Z4942 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5002 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1054,(R Z5712 u106 106),Z1054,Z1054⟩,Z2151,Z3614⟩,⟨⟨Z294,(R (R Z5151 u84 84) u106 106),Z294,Z294⟩,⟨(R u121 Z1279 121),Z6106,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2535 121),(R Z4134 u84 84)⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u127 Z1589 127),Z6863,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u126 Z2806 126),Z4347⟩,⟨⟨Z787,(R Z5549 u106 106),Z787,Z787⟩,⟨(R u40 Z1825 40),(R Z7253 u28 28),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u127 (R Z3258 u125 125) 127),(R Z4583 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5038,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5754 u106 106) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2256,Z3756⟩,⟨⟨(R u71 Z329 71),(R Z5181 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1381,(R Z6406 u24 24),Z1381,Z1381⟩,(R Z2610 u116 116),(R Z4170 u84 84)⟩,⟨⟨Z609,(R Z5406 u90 90),Z609,Z609⟩,⟨Z1643,Z6928,Z1643,Z1643⟩,(R u121 Z2949 121),Z4416⟩,⟨⟨(R u1 Z817 1),Z5592,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z7423 u24 24),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,Z3352,Z4651⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5086 u84 84) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1126,(R Z5784 u106 106),Z1126,Z1126⟩,(R u62 (R u46 Z2351 46) 62),Z3861⟩,⟨⟨(R u71 Z368 71),Z5260,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6757,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u56 (R u52 Z2667 52) 56),(R Z4220 u107 107)⟩,⟨⟨Z654,Z5462,Z654,Z654⟩,⟨(R u65 Z1700 65),Z7046,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3022 57),(R Z4480 u107 107)⟩,⟨⟨Z882,Z5634,Z882,Z882⟩,⟨(R u40 Z1928 40),(R (R Z7578 u24 24) u28 28),(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z3427,(R Z4909 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5128 u84 84) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),Z5838,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u127 Z2441 127),Z4080⟩,⟨⟨(R Z462 u12 12),Z5301,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1541 126),Z6812,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u56 (R u52 Z2685 52) 56),(R (R Z4276 u90 90) u106 106)⟩,⟨⟨(R u7 Z716 7),Z5501,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1764 u106 106),Z7159,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u126 Z3200 126),Z4535⟩,⟨⟨(R Z966 u84 84),(R Z5672 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2022 71),(R (R (R Z7696 u24 24) u28 28) u55 55),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3530,(R Z4956 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5013 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1064,(R Z5723 u107 107),Z1064,Z1064⟩,Z2198,Z3620⟩,⟨⟨(R u7 Z316 7),(R (R Z5158 u84 84) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6178,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u121 Z2544 121),(R Z4144 u84 84)⟩,⟨⟨(R u76 Z587 76),(R (R Z5378 u90 90) u106 106),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u127 Z1597 127),Z6888,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u126 Z2818 126),Z4374⟩,⟨⟨(R u76 Z795 76),Z5564,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u40 Z1831 40),Z7295,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u127 (R Z3263 u125 125) 127),(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5061 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1106,(R Z5762 u106 106),Z1106,Z1106⟩,(R u76 Z2287 76),Z3803⟩,⟨⟨(R u71 Z333 71),(R Z5206 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1390,(R (R Z6494 u24 24) u28 28),Z1390,Z1390⟩,(R u52 Z2616 52),(R Z4184 u84 84)⟩,⟨⟨Z629,Z5425,Z629,Z629⟩,⟨Z1651,Z6939,Z1651,Z1651⟩,(R u121 Z2955 121),Z4438⟩,⟨⟨(R u65 Z845 65),(R Z5609 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1899,Z7489,Z1899,Z1899⟩,Z3372,Z4660⟩⟩,⟨⟨⟨Z141,(R Z5095 u84 84),Z141,Z141⟩,⟨(R u7 Z1141 7),(R Z5796 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u62 (R u46 Z2360 46) 62),Z3875⟩,⟨⟨(R u1 Z392 1),(R Z5269 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1484,Z6772,Z1484,Z1484⟩,(R u56 (R u52 Z2671 52) 56),Z4236⟩,⟨⟨Z680,(R Z5468 u106 106),Z680,Z680⟩,⟨Z1712,Z7059,Z1712,Z1712⟩,(R u127 (R u121 Z3045 121) 127),Z4492⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5654 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z7591 u28 28),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3446,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5132 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5845,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u46 (R u40 Z2469 40) 46),Z4091⟩,⟨⟨Z493,(R (R Z5330 u90 90) u106 106),Z493,Z493⟩,⟨Z1553,(R Z6818 u24 24),Z1553,Z1553⟩,(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z4291 u90 90)⟩,⟨⟨(R u71 Z739 71),(R Z5522 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1790,Z7182,Z1790,Z1790⟩,(R u126 Z3206 126),Z4548⟩,⟨⟨Z973,Z5681,Z973,Z973⟩,⟨(R u56 (R u40 Z2042 40) 56),(R (R Z7717 u24 24) u55 55),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,Z3566,Z4972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4991,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,Z5693,Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z7750 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3589⟩,⟨⟨Z269,(R (R Z5139 u84 84) u107 107),Z269,Z269⟩,⟨Z1235,(R Z5986 u24 24),Z1235,Z1235⟩,(R (R Z2502 u104 104) u110 110),Z4108⟩,⟨⟨(R u76 Z522 76),(R (R Z5353 u90 90) u106 106),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1580,(R Z6835 u24 24),Z1580,Z1580⟩,Z2761,(R Z4308 u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z5532 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1817 u107 107),Z7223,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u127 Z3244 127),(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5019 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1074,Z5732,Z1074,Z1074⟩,Z2244,Z3651⟩,⟨⟨(R u71 Z321 71),(R Z5167 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,(R Z6306 u24 24),Z1358,Z1358⟩,(R u52 Z2576 52),(R (R Z4152 u84 84) u106 106)⟩,⟨⟨(R u76 Z592 76),(R Z5392 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6901,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u127 Z2865 127),(R Z4384 u106 106)⟩,⟨⟨Z800,Z5572,Z800,Z800⟩,⟨Z1848,Z7320,Z1848,Z1848⟩,(R u126 Z3303 126),Z4627⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5076 u84 84) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1113,(R Z5769 u106 106),Z1113,Z1113⟩,Z2332,Z3830⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z5237 u106 106),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1427,(R (R Z6530 u24 24) u55 55),Z1427,Z1427⟩,Z2659,Z4199⟩,⟨⟨Z644,Z5446,Z644,Z644⟩,⟨(R u1 Z1663 1),(R Z6961 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2963 121),Z4451⟩,⟨⟨(R u65 Z854 65),(R Z5615 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1909,(R (R Z7512 u24 24) u28 28),Z1909,Z1909⟩,Z3385,Z4686⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5105 u84 84) u106 106),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1163 71),Z5818,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 (R u46 Z2368 46) 62),Z4056⟩,⟨⟨(R u65 Z424 65),(R Z5278 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1496 u125 125),(R Z6795 u24 24),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u56 (R u52 Z2677 52) 56),(R Z4263 u90 90)⟩,⟨⟨(R Z701 u110 110),Z5482,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1754,Z7073,Z1754,Z1754⟩,(R u121 Z3059 121),(R Z4515 u106 106)⟩,⟨⟨Z917,(R (R Z5663 u106 106) u107 107),Z917,Z917⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z7637 u24 24),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,Z3495,(R Z4927 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4995,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R Z5709 u106 106),Z1044,Z1044⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7822 u55 55),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3608⟩,⟨⟨Z289,(R (R (R Z5148 u84 84) u106 106) u107 107),Z289,Z289⟩,⟨(R u121 Z1274 121),Z6038,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2507,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u76 Z578 76),(R (R Z5363 u90 90) u106 106),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1585,Z6849,Z1585,Z1585⟩,(R Z2770 u125 125),(R Z4332 u106 106)⟩,⟨⟨(R Z779 u12 12),(R Z5545 u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u52 Z1821 52),(R Z7244 u24 24),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u127 Z3255 127),(R Z4576 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5034,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5741,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,Z2250,Z3716⟩,⟨⟨(R u71 Z326 71),(R Z5174 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,Z6374,Z1373,Z1373⟩,Z2605,(R Z4166 u84 84)⟩,⟨⟨(R u76 Z596 76),(R Z5399 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1637,(R Z6921 u24 24),Z1637,Z1637⟩,(R Z2874 u120 120),Z4403⟩,⟨⟨Z804,(R Z5589 u107 107),Z804,Z804⟩,⟨(R (R Z1867 u104 104) u116 116),Z7399,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z3328,Z4643⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5081 u84 84) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1123,(R Z5775 u106 106),Z1123,Z1123⟩,(R (R Z2344 u110 110) u125 125),Z3854⟩,⟨⟨(R u71 Z363 71),Z5250,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1447,Z6724,Z1447,Z1447⟩,(R Z2663 u116 116),Z4211⟩,⟨⟨Z651,Z5456,Z651,Z651⟩,⟨(R u65 Z1694 65),(R (R Z6991 u24 24) u55 55),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3018,(R Z4474 u106 106)⟩,⟨⟨Z875,Z5630,Z875,Z875⟩,⟨Z1921,Z7535,Z1921,Z1921⟩,Z3422,Z4703⟩⟩,⟨⟨⟨Z194,(R (R Z5117 u84 84) u106 106),Z194,Z194⟩,⟨(R u71 Z1171 71),Z5826,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u127 Z2430 127),Z4072⟩,⟨⟨Z436,Z5293,Z436,Z436⟩,⟨(R u126 Z1530 126),Z6809,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u52 Z2682 52),(R Z4272 u90 90)⟩,⟨⟨(R u7 Z707 7),Z5489,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1761,(R Z7130 u28 28),Z1761,Z1761⟩,(R Z3119 u116 116),Z4524⟩,⟨⟨Z958,(R Z5667 u106 106),Z958,Z958⟩,⟨(R u71 Z2018 71),Z7674,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3512,(R Z4945 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5004,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1056,(R Z5713 u106 106),Z1056,Z1056⟩,(R u46 Z2154 46),Z3615⟩,⟨⟨Z295,(R (R Z5152 u84 84) u106 106),Z295,Z295⟩,⟨(R u121 Z1280 121),Z6114,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2538 121),(R Z4135 u84 84)⟩,⟨⟨(R u76 Z584 76),(R (R Z5374 u90 90) u106 106),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u127 Z1592 127),Z6865,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u126 Z2807 126),Z4356⟩,⟨⟨Z788,(R Z5552 u107 107),Z788,Z788⟩,⟨(R u52 Z1828 52),Z7258,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u127 (R Z3259 u125 125) 127),(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5040,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R Z5755 u106 106) u107 107),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,Z2259,Z3776⟩,⟨⟨(R u71 Z330 71),(R Z5185 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1384,(R Z6410 u28 28),Z1384,Z1384⟩,Z2611,(R Z4172 u84 84)⟩,⟨⟨Z620,(R Z5410 u90 90),Z620,Z620⟩,⟨Z1644,Z6933,Z1644,Z1644⟩,(R u121 Z2951 121),Z4422⟩,⟨⟨(R u1 Z823 1),Z5596,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z7437 u24 24),Z1871,Z1871⟩,Z3353,Z4654⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5090 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1127,(R Z5789 u107 107),Z1127,Z1127⟩,(R u62 (R u46 Z2354 46) 62),Z3864⟩,⟨⟨(R Z386 u104 104),Z5261,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6765,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u52 Z2668 52),Z4223⟩,⟨⟨Z657,(R Z5465 u106 106),Z657,Z657⟩,⟨(R u65 Z1701 65),Z7047,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3032 57),Z4482⟩,⟨⟨Z887,Z5636,Z887,Z887⟩,⟨(R u40 Z1937 40),(R Z7581 u24 24),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3428,(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5129 u84 84) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1210,Z5839,Z1210,Z1210⟩,(R u127 Z2443 127),(R Z4082 u106 106)⟩,⟨⟨(R u76 Z467 76),Z5305,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1542 126),Z6814,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2719,(R Z4283 u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z5511 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1773,Z7173,Z1773,Z1773⟩,(R u126 Z3201 126),Z4536⟩,⟨⟨(R Z967 u84 84),(R Z5673 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2023 71),(R (R Z7704 u24 24) u55 55),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3531,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5014 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1067,Z5725,Z1067,Z1067⟩,Z2207,Z3633⟩,⟨⟨(R u7 Z317 7),(R (R Z5159 u84 84) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6190 u24 24),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u121 Z2548 121),(R Z4146 u84 84)⟩,⟨⟨(R u76 Z588 76),(R (R Z5380 u90 90) u106 106),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u127 Z1598 127),Z6889,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R Z2821 u120 120),Z4379⟩,⟨⟨(R u76 Z796 76),Z5566,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u52 (R u40 Z1835 40) 52),Z7298,(R u52 (R u40 Z1835 40) 52),(R u52 (R u40 Z1835 40) 52)⟩,(R u127 (R u126 Z3291 126) 127),(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5062 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1107,(R Z5763 u106 106),Z1107,Z1107⟩,(R u76 Z2288 76),Z3805⟩,⟨⟨(R u7 Z335 7),(R Z5212 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1391,(R Z6502 u24 24),Z1391,Z1391⟩,(R u52 Z2623 52),(R Z4191 u90 90)⟩,⟨⟨Z631,Z5426,Z631,Z631⟩,⟨Z1654,Z6942,Z1654,Z1654⟩,(R u121 Z2956 121),Z4439⟩,⟨⟨(R u65 Z847 65),(R Z5610 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1900,(R Z7490 u24 24),Z1900,Z1900⟩,Z3373,Z4666⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5096 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1143 7),(R Z5798 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u62 (R u46 Z2362 46) 62),Z3881⟩,⟨⟨(R u1 Z398 1),(R Z5270 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1485,Z6780,Z1485,Z1485⟩,(R u56 (R u52 Z2672 52) 56),Z4239⟩,⟨⟨Z681,(R Z5469 u106 106),Z681,Z681⟩,⟨Z1738,Z7061,Z1738,Z1738⟩,(R u121 Z3046 121),Z4494⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5655,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z7596 u28 28) u55 55),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3447,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5133 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5848,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u40 Z2472 40),Z4092⟩,⟨⟨(R Z514 u12 12),(R Z5333 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1554,Z6822,Z1554,Z1554⟩,(R (R Z2744 u54 54) u61 61),(R Z4292 u90 90)⟩,⟨⟨(R u71 Z740 71),Z5524,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1792,(R Z7191 u24 24),Z1792,Z1792⟩,(R u126 Z3208 126),(R (R Z4554 u106 106) u107 107)⟩,⟨⟨(R u52 Z974 52),Z5685,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R (R Z7729 u24 24) u55 55),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,Z3568,Z4979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4992 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1032,Z5696,Z1032,Z1032⟩,⟨(R u57 Z2095 57),(R (R Z7753 u28 28) u55 55),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3591⟩,⟨⟨Z270,(R Z5141 u84 84),Z270,Z270⟩,⟨(R u57 Z1239 57),(R Z5990 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2503 u110 110),Z4116⟩,⟨⟨(R u76 Z525 76),(R Z5355 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1582,(R Z6840 u28 28),Z1582,Z1582⟩,(R Z2766 u125 125),Z4319⟩,⟨⟨(R u71 Z751 71),Z5535,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,Z7231,Z1818,Z1818⟩,(R u127 Z3245 127),(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5027 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1075,Z5733,Z1075,Z1075⟩,Z2245,Z3663⟩,⟨⟨(R u71 Z322 71),(R Z5170 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),Z6354,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2585 u54 54) u58 58),(R Z4160 u84 84)⟩,⟨⟨(R u76 Z593 76),(R Z5393 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),Z6905,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,(R u127 Z2866 127),Z4391⟩,⟨⟨(R u76 Z801 76),Z5579,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1859,(R Z7322 u28 28),Z1859,Z1859⟩,(R u126 Z3306 126),Z4628⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5077 u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R Z5770 u106 106),Z1114,Z1114⟩,Z2334,Z3833⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z5240,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u76 Z1430 76),(R Z6698 u55 55),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R Z2660 u116 116),Z4203⟩,⟨⟨Z646,Z5447,Z646,Z646⟩,⟨(R u1 Z1672 1),(R Z6971 u24 24),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R u121 Z2964 121) u125 125),Z4452⟩,⟨⟨(R u65 Z856 65),(R Z5618 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,(R Z7513 u24 24),Z1914,Z1914⟩,Z3386,Z4688⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5108 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u71 Z1165 71),Z5819,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2401,(R Z4060 u90 90)⟩,⟨⟨(R u65 Z428 65),Z5285,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1497 u125 125),Z6799,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u56 (R u52 Z2678 52) 56),(R Z4266 u90 90)⟩,⟨⟨(R Z702 u110 110),Z5483,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1757,Z7075,Z1757,Z1757⟩,Z3071,(R Z4516 u106 106)⟩,⟨⟨Z926,(R Z5664 u106 106),Z926,Z926⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z7639 u24 24),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,Z3498,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4996,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1051,(R Z5710 u106 106),Z1051,Z1051⟩,(R u46 Z2147 46),Z3611⟩,⟨⟨Z291,(R (R Z5149 u84 84) u106 106),Z291,Z291⟩,⟨(R u121 Z1276 121),Z6046,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2512 57),(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R u76 Z580 76),(R Z5366 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u127 Z1586 127),Z6852,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R Z2771 u125 125),(R Z4335 u107 107)⟩,⟨⟨(R Z780 u12 12),(R Z5546 u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u40 Z1823 40),(R (R Z7247 u24 24) u55 55),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u127 Z3256 127),(R Z4581 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5036,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z5745,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,Z2253,Z3752⟩,⟨⟨(R u71 Z327 71),(R Z5176 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1376,Z6378,Z1376,Z1376⟩,(R Z2607 u116 116),(R Z4167 u84 84)⟩,⟨⟨(R u76 Z597 76),(R Z5401 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1638,Z6923,Z1638,Z1638⟩,(R u57 Z2941 57),Z4404⟩,⟨⟨Z808,Z5590,Z808,Z808⟩,⟨(R Z1868 u116 116),Z7411,(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3341,Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5082 u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1124,(R Z5777 u106 106),Z1124,Z1124⟩,(R (R Z2345 u110 110) u125 125),Z3859⟩,⟨⟨(R u71 Z365 71),Z5251,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1461,Z6741,Z1461,Z1461⟩,(R Z2664 u116 116),(R Z4215 u106 106)⟩,⟨⟨Z652,Z5457,Z652,Z652⟩,⟨(R u65 Z1695 65),(R Z6994 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3020 57),(R Z4476 u106 106)⟩,⟨⟨Z877,Z5632,Z877,Z877⟩,⟨Z1923,(R Z7567 u24 24),Z1923,Z1923⟩,Z3424,Z4704⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5120 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),Z5830,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u127 Z2435 127),Z4074⟩,⟨⟨Z440,Z5294,Z440,Z440⟩,⟨(R u126 Z1535 126),Z6810,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u56 (R u52 Z2683 52) 56),(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R u7 Z710 7),Z5490,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1762 u106 106),(R Z7144 u55 55),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z3120,Z4528⟩,⟨⟨Z961,(R Z5668 u106 106),Z961,Z961⟩,⟨(R u71 Z2019 71),(R (R Z7688 u24 24) u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3519,(R Z4948 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5005,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1058,(R Z5715 u106 106),Z1058,Z1058⟩,(R Z2160 u58 58),Z3616⟩,⟨⟨Z296,(R (R Z5153 u84 84) u106 106),Z296,Z296⟩,⟨(R Z1282 u90 90),(R Z6126 u24 24),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u121 Z2541 121),(R Z4136 u84 84)⟩,⟨⟨(R u76 Z585 76),(R (R Z5375 u90 90) u106 106),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u127 Z1594 127),Z6866,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u126 Z2815 126),Z4364⟩,⟨⟨(R u76 Z790 76),Z5559,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u40 Z1829 40),Z7259,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u127 (R Z3260 u125 125) 127),(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5045,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,(R (R Z5759 u106 106) u107 107),Z1103,Z1103⟩,Z2285,Z3780⟩,⟨⟨(R u71 Z331 71),(R (R Z5198 u90 90) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1388,Z6434,Z1388,Z1388⟩,(R Z2612 u116 116),(R Z4176 u84 84)⟩,⟨⟨Z625,(R Z5421 u106 106),Z625,Z625⟩,⟨Z1649,Z6934,Z1649,Z1649⟩,(R u121 Z2952 121),Z4427⟩,⟨⟨(R u65 Z840 65),(R Z5598 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,(R (R Z7443 u24 24) u55 55),Z1893,Z1893⟩,Z3355,Z4655⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5091 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1128,(R Z5790 u107 107),Z1128,Z1128⟩,(R u62 (R u46 Z2356 46) 62),Z3866⟩,⟨⟨Z387,Z5263,Z387,Z387⟩,⟨(R (R Z1472 u30 30) u61 61),Z6766,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u52 Z2669 52),Z4228⟩,⟨⟨(R u46 Z661 46),(R Z5466 u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u65 Z1703 65),Z7055,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3033 57),Z4486⟩,⟨⟨Z897,Z5645,Z897,Z897⟩,⟨Z1957,(R Z7588 u28 28),Z1957,Z1957⟩,Z3430,(R (R Z4911 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5130 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1222,Z5841,Z1222,Z1222⟩,(R Z2449 u107 107),(R Z4083 u106 106)⟩,⟨⟨(R u76 Z477 76),(R (R Z5317 u90 90) u106 106),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u126 Z1546 126),Z6815,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z4284 u90 90)⟩,⟨⟨(R u7 Z722 7),Z5514,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1787,Z7179,Z1787,Z1787⟩,(R u126 Z3203 126),Z4540⟩,⟨⟨(R Z968 u84 84),(R Z5678 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u40 Z2035 40),(R (R Z7711 u24 24) u55 55),(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z3563,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5015 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1070,Z5726,Z1070,Z1070⟩,Z2210,Z3642⟩,⟨⟨(R u71 Z318 71),(R (R Z5163 u84 84) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6234,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u121 Z2550 121),(R Z4148 u84 84)⟩,⟨⟨(R u76 Z589 76),(R (R Z5383 u90 90) u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1600,Z6892,Z1600,Z1600⟩,(R u127 Z2862 127),Z4380⟩,⟨⟨(R u76 Z797 76),Z5567,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u40 Z1836 40),Z7300,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u127 (R u126 Z3293 126) 127),(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5063 u84 84) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R Z5764 u106 106),Z1108,Z1108⟩,(R (R Z2289 u106 106) u107 107),Z3806⟩,⟨⟨(R u7 Z336 7),Z5215,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1392,(R Z6506 u24 24),Z1392,Z1392⟩,Z2652,(R Z4192 u90 90)⟩,⟨⟨Z632,Z5438,Z632,Z632⟩,⟨Z1655,Z6947,Z1655,Z1655⟩,(R u121 Z2957 121),Z4442⟩,⟨⟨(R u65 Z849 65),(R Z5611 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z7497,Z1902,Z1902⟩,Z3375,Z4668⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5097 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1146 7),(R Z5800 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 (R u46 Z2364 46) 62),Z3955⟩,⟨⟨(R u65 Z418 65),(R Z5271 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1487,Z6786,Z1487,Z1487⟩,(R u56 (R u52 Z2673 52) 56),Z4248⟩,⟨⟨Z690,(R Z5471 u106 106),Z690,Z690⟩,⟨Z1741,Z7064,Z1741,Z1741⟩,(R u121 Z3048 121),Z4496⟩,⟨⟨(R Z913 u84 84),Z5656,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z7633 u24 24) u28 28),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3469,(R Z4916 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z5134 u84 84),Z247,Z247⟩,⟨(R Z1232 u120 120),Z5855,(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2487,Z4096⟩,⟨⟨(R Z515 u12 12),(R (R Z5342 u90 90) u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1555,(R (R Z6829 u24 24) u28 28),Z1555,Z1555⟩,Z2749,(R Z4296 u90 90)⟩,⟨⟨(R u71 Z742 71),Z5525,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1794,Z7193,Z1794,Z1794⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R (R Z4556 u106 106) u107 107)⟩,⟨⟨(R u52 Z980 52),Z5687,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z7734 u28 28),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,Z3570,(R Z4981 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18396 ok18396)
