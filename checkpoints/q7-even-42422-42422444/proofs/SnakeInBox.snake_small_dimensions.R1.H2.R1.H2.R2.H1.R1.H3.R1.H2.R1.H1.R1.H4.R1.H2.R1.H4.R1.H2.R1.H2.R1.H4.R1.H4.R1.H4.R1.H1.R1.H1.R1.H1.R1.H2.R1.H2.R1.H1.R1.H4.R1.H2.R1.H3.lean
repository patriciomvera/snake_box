import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s24376 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026915279751774252) (lf 155653) (lf 155653)) (node (lf 11068532859376786292748) (lf 1130493675550572552) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 6376087631) (lf 3408183)) (node (node (lf 112711552966797) (lf 8053653556) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076626847213796245654) (lf 1130496975293464602) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7047258153) (lf 3441003)) (node (node (lf 1515681) (lf 864793390150582330) (lf 1515681) (lf 1515681)) (node (lf 1613893) (lf 1130511270421233712) (lf 1613893) (lf 1613893)) (lf 811059) (lf 119854821228551)) (node (node (lf 11476967587) (lf 125352379449416) (lf 11476967587) (lf 11476967587)) (node (lf 1062962225558880396) (lf 891787498379329544) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3219847) (lf 85769021292572))) (node (node (node (lf 106663500726404) (lf 94566053642284) (lf 106663500726404) (lf 106663500726404)) (node (lf 1450155) (lf 1103509461182251016) (lf 1450155) (lf 1450155)) (lf 15369789635) (lf 3195205)) (node (node (lf 3288604689) (lf 126450683084852) (lf 3288604689) (lf 3288604689)) (node (lf 9224227824150620029098) (lf 1130507970812559392) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 61030076604459) (lf 3424633)) (node (node (lf 119859250954395) (lf 8486484160886587736122) (lf 119859250954395) (lf 119859250954395)) (node (lf 12027628456416746422278) (lf 134705074077790) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 9224480056518695862450) (lf 774704904928591900)) (node (node (lf 94569074278532) (lf 1026932873280389196) (lf 94569074278532) (lf 94569074278532)) (node (lf 53331750395977) (lf 1044936278686892054) (lf 53331750395977) (lf 53331750395977)) (lf 3293449) (lf 6442876968))) (node (node (node (lf 10000375941) (lf 1035922479409578028) (lf 10000375941) (lf 10000375941)) (node (lf 4362477585) (lf 137998105182220) (lf 4362477585) (lf 4362477585)) (lf 9003056068993060733092) (lf 3178833)) (node (node (lf 46732801122323) (lf 864791189650931766) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228341791) (lf 1103512761596231716) (lf 4228341791) (lf 4228341791)) (lf 15906676941) (lf 3408255)) (node (node (lf 8117414157133615939732) (lf 918839883542921280) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12101532530700077023300) (lf 1103512763743715396) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1693419988264583272) (lf 819740901202378780)) (node (node (lf 22542605918217) (lf 1026940568519573594) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569875) (lf 882806693175001126) (lf 14698569875) (lf 14698569875)) (lf 3326231) (lf 981890277923356712))) (node (node (node (lf 9740205152083120300038) (lf 981886979388424244) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1387172460461703204) (lf 1130488178931875862) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 131407143297191) (lf 3408225)) (node (node (lf 10134659209) (lf 981884780768084022) (lf 10134659209) (lf 10134659209)) (node (lf 141300197695665) (lf 1130531060959739942) (lf 141300197695665) (lf 141300197695665)) (lf 7449944113) (lf 837769590141796359)) (node (node (lf 53330676293663) (lf 1026926276210622528) (lf 53330676293663) (lf 53330676293663)) (node (lf 14631395522) (lf 1103512766159634536) (lf 14631395522) (lf 14631395522)) (lf 2007261) (lf 864776897476165660)) (node (node (lf 10994736881380184383498) (lf 137998105485324) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1558297154224275530) (lf 1071984267011932264) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3457321) (lf 7114227752)))) (node (node (node (node (lf 286731) (lf 8412535047308448284716) (lf 286731) (lf 286731)) (node (lf 97318390292621) (lf 1103478674856214536) (lf 97318390292621) (lf 97318390292621)) (lf 53332689952801) (lf 3391803)) (node (node (lf 918828892453707908) (lf 112157300195380) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1531963) (lf 1130511268944838682) (lf 1531963) (lf 1531963)) (lf 7047028777) (lf 3408241)) (node (node (lf 50031738724379) (lf 102262635036730) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505183301) (lf 134701986218032) (lf 55530505183301) (lf 55530505183301)) (lf 2056437) (lf 8053850123)) (node (node (lf 15235113123) (lf 112156629172300) (lf 15235113123) (lf 15235113123)) (node (lf 5436465227) (lf 8560289124092278980616) (lf 5436465227) (lf 5436465227)) (lf 3293443) (lf 1035913683316555804))) (node (node (node (lf 2483101701) (lf 918828890037256236) (lf 2483101701) (lf 2483101701)) (node (lf 1400999) (lf 1130484879725854732) (lf 1400999) (lf 1400999)) (lf 1876069) (lf 3227975)) (node (node (lf 1543675923) (lf 125352379449396) (lf 1543675923) (lf 1543675923)) (node (lf 12953559227) (lf 1130531060557086752) (lf 12953559227) (lf 12953559227)) (lf 13355929156955920744490) (lf 3539321)) (node (node (lf 18143888236565) (lf 1035930175722487866) (lf 18143888236565) (lf 18143888236565)) (node (lf 15503777987) (lf 1130511271360757822) (lf 15503777987) (lf 15503777987)) (lf 958517) (lf 864776894657495068)) (node (node (lf 125355869642884) (lf 119853210615892) (lf 125355869642884) (lf 125355869642884)) (node (lf 6510223433) (lf 1044936279357980704) (lf 6510223433) (lf 6510223433)) (lf 3244301) (lf 100060390408232))) (node (node (node (lf 13221666949) (lf 864791188308672564) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 1130534357749841932) (lf 1466419) (lf 1466419)) (lf 57731273252903) (lf 3424597)) (node (node (lf 10537312403) (lf 918834384642572342) (lf 10537312403) (lf 10537312403)) (node (lf 12953575611) (lf 1130500274633703462) (lf 12953575611) (lf 12953575611)) (lf 7449960551) (lf 3539327)) (node (node (lf 2214846491) (lf 105559559405632) (lf 2214846491) (lf 2214846491)) (node (lf 58829979623499) (lf 138001997496390) (lf 58829979623499) (lf 58829979623499)) (lf 2056379) (lf 837755298235498524)) (node (node (lf 57727112241161) (lf 1026940569861783642) (lf 57727112241161) (lf 57727112241161)) (node (lf 1531287650685190164) (lf 999900283486847014) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3391773) (lf 112155286896680))) (node (node (node (lf 352267) (lf 102262634922036) (lf 352267) (lf 352267)) (node (lf 1499191) (lf 1130496975025029142) (lf 1499191) (lf 1499191)) (lf 9076843046387410583718) (lf 3375461)) (node (node (lf 1319063) (lf 981884782378696758) (lf 1319063) (lf 1319063)) (node (lf 9445602264933595480224) (lf 138001058709546) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 7047094321) (lf 100063611633675)) (node (node (lf 10625612834976808796176) (lf 981896874993221704) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 59928551710789) (lf 6493992579054663139336) (lf 59928551710789) (lf 59928551710789)) (lf 1810621) (lf 85769021095964)) (node (node (lf 102266125508770) (lf 137999716098084) (lf 102266125508770) (lf 102266125508770)) (node (lf 9224371956933029675210) (lf 1044942872669454404) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309867) (lf 119853881704488)))) (node (node (node (node (lf 548899) (lf 8043618180232095678508) (lf 548899) (lf 548899)) (node (lf 103915460010125) (lf 1103489669972656136) (lf 103915460010125) (lf 103915460010125)) (lf 193520556703776) (lf 3350935)) (node (node (lf 9961593097067841011718) (lf 7114227764) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1414164371814629418) (lf 1130525562596212762) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1908966) (lf 3506545)) (node (node (lf 85232590957989897477251082) (lf 918836585679126586) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97926681115941660810297348) (lf 1130531061630828592) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2023651) (lf 8053932043)) (node (node (lf 29140078338083) (lf 8412697194487219961932) (lf 29140078338083) (lf 29140078338083)) (node (lf 5302214727) (lf 101165002522644) (lf 5302214727) (lf 5302214727)) (lf 3482023) (lf 981879282806915112))) (node (node (node (lf 4630618117) (lf 8412697176895033917484) (lf 4630618117) (lf 4630618117)) (node (lf 1958055) (lf 1130493675819008012) (lf 1958055) (lf 1958055)) (lf 107598678076773038304280644) (lf 3424585)) (node (node (lf 10134659219) (lf 7527109351664846848054) (lf 10134659219) (lf 10134659219)) (node (lf 12953559197) (lf 1130496975964553252) (lf 12953559197) (lf 12953559197)) (lf 7315742797) (lf 3391869)) (node (node (lf 1279039888305635348) (lf 1026922977675739194) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 40136939708425) (lf 1130525565012131902) (lf 40136939708425) (lf 40136939708425)) (lf 8121147495) (lf 85769020932124)) (node (node (lf 10846928731713944436742) (lf 126450683084884) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 6107603027) (lf 8560036937906308562980) (lf 6107603027) (lf 6107603027)) (lf 3244303) (lf 100063611633704))) (node (node (node (lf 319495) (lf 981884780365135924) (lf 319495) (lf 319495)) (node (lf 3557187603) (lf 1130493676355878932) (lf 3557187603) (lf 3557187603)) (lf 128108608643271) (lf 3359067)) (node (node (lf 10256632915856606773254) (lf 100063611781174) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926223028272) (lf 1103489671985922086) (lf 175926223028272) (lf 175926223028272)) (lf 909391) (lf 85769020735499)) (node (node (lf 2080595991) (lf 105561170018368) (lf 2080595991) (lf 2080595991)) (node (lf 99740291179273090748661770) (lf 138002265931850) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2056429) (lf 837755299711893532)) (node (node (lf 57727649128457) (lf 125351439925344) (lf 57727649128457) (lf 57727649128457)) (node (lf 2023623) (lf 1044936280431722544) (lf 2023623) (lf 2023623)) (lf 3178785) (lf 7114129448))) (node (node (node (lf 42334217707533) (lf 105559559241780) (lf 42334217707533) (lf 42334217707533)) (node (lf 11437512780695877238806) (lf 1130512368188047382) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 66527500755045) (lf 3506533)) (node (node (lf 10805747849) (lf 1026920778652483638) (lf 10805747849) (lf 10805747849)) (node (lf 5033730115) (lf 138000118448170) (lf 5033730115) (lf 5033730115)) (lf 1657385142991847472) (lf 105558753935367)) (node (node (lf 1335331) (lf 6443139144) (lf 1335331) (lf 1335331)) (node (lf 12249124497688531386436) (lf 8560036922513145774088) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7449862207) (lf 981870486714220572)) (node (node (lf 59926672416811) (lf 138004682154094) (lf 59926672416811) (lf 59926672416811)) (node (lf 9224371956382669815962) (lf 1044957166320730192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178801) (lf 1035953265466703912)))) (node (node (node (node (lf 1597573) (lf 8043645201829859950636) (lf 1597573) (lf 1597573)) (node (lf 8707655931444491223180) (lf 1130514566271811592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 7181492323) (lf 3473729)) (node (node (lf 5435957261) (lf 1035947767908483124) (lf 5435957261) (lf 5435957261)) (node (lf 103916399648923) (lf 1130494776672829472) (lf 103916399648923) (lf 103916399648923)) (lf 59930565173323) (lf 3506547)) (node (node (lf 120409073885339) (lf 102261695610938) (lf 120409073885339) (lf 120409073885339)) (node (lf 112163408068740) (lf 134703463465030) (lf 112163408068740) (lf 112163408068740)) (lf 2056371) (lf 981870486713860124)) (node (node (lf 55528894308389) (lf 1026932871938179148) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449731143) (lf 828752501456273430) (lf 7449731143) (lf 7449731143)) (lf 3178761) (lf 94565113888808))) (node (node (node (lf 9463472261) (lf 94565114314796) (lf 9463472261) (lf 9463472261)) (node (lf 3288703017) (lf 1103478675124649996) (lf 3288703017) (lf 3288703017)) (lf 128108474425509) (lf 3244363)) (node (node (lf 12013756563) (lf 8486340043499488362550) (lf 12013756563) (lf 12013756563)) (node (lf 4362592315) (lf 1130507971080994852) (lf 4362592315) (lf 4362592315)) (lf 892973) (lf 3506557)) (node (node (lf 88521223397517) (lf 105559559307328) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729796874309) (lf 134703328395332) (lf 57729796874309) (lf 57729796874309)) (lf 7986798647) (lf 819740898920677404)) (node (node (lf 127005875298467) (lf 125352379449428) (lf 127005875298467) (lf 127005875298467)) (node (lf 1794259) (lf 828755801064947750) (lf 1794259) (lf 1794259)) (lf 3211543) (lf 1026922976333217832))) (node (node (node (lf 40134926016521) (lf 864793387331960884) (lf 40134926016521) (lf 40134926016521)) (node (lf 12282388627) (lf 1130507970007253012) (lf 12282388627) (lf 12282388627)) (lf 128108608413863) (lf 3490139)) (node (node (lf 12282159251) (lf 918834387595395126) (lf 12282159251) (lf 12282159251)) (node (lf 106115691389089) (lf 134701315129382) (lf 106115691389089) (lf 106115691389089)) (lf 1958118) (lf 94560953106443)) (node (node (lf 6375596055) (lf 1026926274868412480) (lf 6375596055) (lf 6375596055)) (node (lf 119860459299010) (lf 134705744511056) (lf 119860459299010) (lf 119860459299010)) (lf 2105581) (lf 8043645193033766928412)) (node (node (lf 58827831877675) (lf 1035953265735155812) (lf 58827831877675) (lf 58827831877675)) (node (lf 1794139) (lf 1044942878038360132) (lf 1794139) (lf 1794139)) (lf 3211559) (lf 112157300195368))) (node (node (node (lf 81000834017446539126980612) (lf 105561169854516) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100617327796375) (lf 1130534358420930582) (lf 100617327796375) (lf 100617327796375)) (lf 66527500755017) (lf 3424615)) (node (node (lf 1220745) (lf 864793388674187322) (lf 1220745) (lf 1220745)) (node (lf 14161584323) (lf 1130534359763107882) (lf 14161584323) (lf 14161584323)) (lf 974947) (lf 105560230330379)) (node (node (lf 2886000675) (lf 119853881704520) (lf 2886000675) (lf 2886000675)) (node (lf 121509793849485) (lf 1044936277747367944) (lf 121509793849485) (lf 121509793849485)) (lf 210014103650366) (lf 981870487788011548)) (node (node (lf 59926672416805) (lf 1130485978969063432) (lf 59926672416805) (lf 59926672416805)) (lf 1826911) (lf 3473717) (lf 8053932072))))) (node (node (node (node (node (lf 286725) (lf 94565113954348) (lf 286725) (lf 286725)) (node (lf 11068532857727317475340) (lf 1103473177297993736) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 6376087583) (lf 3424567)) (node (node (lf 94568470126724) (lf 112155823800372) (lf 94568470126724) (lf 94568470126724)) (node (lf 9076653868811560468630) (lf 1130500273828397082) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 66527500738601) (lf 3457387)) (node (node (lf 1515657) (lf 864793391090106426) (lf 1515657) (lf 1515657)) (node (lf 46734143692867) (lf 1103490772168654896) (lf 46734143692867) (lf 46734143692867)) (lf 679987) (lf 119854821228555)) (node (node (lf 12013838499) (lf 126451891093576) (lf 12013838499) (lf 12013838499)) (node (lf 1062970472097464460) (lf 8560181037701221892104) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3227907) (lf 85769960816668))) (node (node (node (lf 1089541) (lf 918828887621337132) (lf 1089541) (lf 1089541)) (node (lf 1450151) (lf 1130531058946473992) (lf 1450151) (lf 1450151)) (lf 15369789603) (lf 3227973)) (node (node (lf 5436088337) (lf 7114326068) (lf 5436088337) (lf 5436088337)) (node (lf 9224227824150620029082) (lf 1130514567882424352) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13355938164705535475786) (lf 3449251)) (node (node (lf 981886983818403986) (lf 981886980462428218) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 98531217785703672605851654) (lf 138003608961118) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 991349) (lf 774704905868115996)) (node (node (lf 125355869642914) (lf 1035940071595622476) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436448841) (lf 828753601236353050) (lf 5436448841) (lf 5436448841)) (lf 3326217) (lf 125351036878888))) (node (node (node (lf 11074117765) (lf 1035922480349102124) (lf 11074117765) (lf 11074117765)) (node (lf 11215908654132547092496) (lf 1130525561656688652) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 9003074083391570215076) (lf 3244369)) (node (node (lf 29139004465157) (lf 8043645207327418089526) (lf 29139004465157) (lf 29139004465157)) (node (lf 4228309023) (lf 1130534359360454692) (lf 4228309023) (lf 4228309023)) (lf 15906676909) (lf 3441023)) (node (node (lf 8117414157133615939724) (lf 918839884214009920) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12101532530700077006856) (lf 1130534361507938372) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 1693419988264583272) (lf 819740902141902876)) (node (node (lf 57727112241189) (lf 119853881753690) (lf 57727112241189) (lf 57727112241189)) (node (lf 1531287650685304900) (lf 891813892429758502) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3195163) (lf 1026926274868150312))) (node (node (node (lf 1122436) (lf 102261024309300) (lf 1122436) (lf 1122436)) (node (lf 1387172460461703188) (lf 1130491477466808342) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 135805189808295) (lf 3440993)) (node (node (lf 12416376981) (lf 8412697182392592056374) (lf 12416376981) (lf 12416376981)) (node (lf 141300197695649) (lf 1130534359494672422) (lf 141300197695649) (lf 141300197695649)) (lf 7449747505) (lf 100062672109575)) (node (node (lf 53328528777233) (lf 1035933475465379904) (lf 53328528777233) (lf 53328528777233)) (node (lf 1679437) (lf 1130534363923857512) (lf 1679437) (lf 1679437)) (lf 2007229) (lf 864776898415689756)) (node (node (lf 10994736881380117200906) (lf 137998642356244) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1558297154224275482) (lf 891820483728162884) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195179) (lf 8053751848)))) (node (node (node (node (lf 548875) (lf 819749697295401004) (lf 548875) (lf 548875)) (node (lf 130304007577771) (lf 1130500272620437512) (lf 130304007577771) (lf 130304007577771)) (lf 193520556818512) (lf 3440955)) (node (node (lf 253969) (lf 112158239719476) (lf 253969) (lf 253969)) (node (lf 34638576115755) (lf 1130512368456482842) (lf 34638576115755) (lf 34638576115755)) (lf 66527500509225) (lf 3441009)) (node (node (lf 50031738740763) (lf 918836584202731578) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042054213) (lf 138000521101360) (lf 55531042054213) (lf 55531042054213)) (lf 2007267) (lf 125351439925255)) (node (node (lf 1351717) (lf 112157300260940) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 828753600296828940) (lf 5436465223) (lf 5436465223)) (lf 3318163) (lf 1035913684256079900))) (node (node (node (lf 4630585349) (lf 1026915279752036396) (lf 4630585349) (lf 4630585349)) (node (lf 1564843) (lf 1130485979237498892) (lf 1564843) (lf 1564843)) (lf 59930430971973) (lf 3260743)) (node (node (lf 1812111379) (lf 126450951569460) (lf 1812111379) (lf 1812111379)) (node (lf 12685107373) (lf 1130534359092019232) (lf 12685107373) (lf 12685107373)) (lf 1941613) (lf 3187075)) (node (node (lf 18143888236557) (lf 102261695709242) (lf 18143888236557) (lf 18143888236557)) (node (lf 15436669122) (lf 1130512370872401982) (lf 15436669122) (lf 15436669122)) (lf 2007269) (lf 981870486713958428)) (node (node (lf 1368103) (lf 119853881704532) (lf 1368103) (lf 1368103)) (node (lf 53331750363153) (lf 909815091028377632) (lf 53331750363153) (lf 53331750363153)) (lf 3260685) (lf 100062001020968))) (node (node (node (lf 13221798021) (lf 100060390408244) (lf 13221798021) (lf 13221798021)) (node (lf 3691421747) (lf 1130485979774369812) (lf 3691421747) (lf 3691421747)) (lf 61029808136231) (lf 3473749)) (node (node (lf 10537312389) (lf 100061195862070) (lf 10537312389) (lf 10537312389)) (node (lf 105565935583414) (lf 134702523793446) (lf 105565935583414) (lf 105565935583414)) (lf 909419) (lf 837755296490422279)) (node (node (lf 2214846487) (lf 1026926274868314176) (lf 2214846487) (lf 2214846487)) (node (lf 58829979639883) (lf 1130525565549002822) (lf 58829979639883) (lf 58829979639883)) (lf 958573) (lf 8043618171436002656284)) (node (node (lf 26940786647049) (lf 1035947768177016922) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728711) (lf 1044936279760633894) (lf 1728711) (lf 1728711)) (lf 3440925) (lf 5637734440))) (node (node (node (lf 614411) (lf 918839882200645684) (lf 614411) (lf 614411)) (node (lf 34638307581975) (lf 1130500273559961622) (lf 34638307581975) (lf 34638307581975)) (lf 9076870067985174806694) (lf 3391845)) (node (node (lf 12416376969) (lf 100062672453686) (lf 12416376969) (lf 12416376969)) (node (lf 9445602263833815416992) (lf 1130507971483648042) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1657385143260479568) (lf 102261695397895)) (node (node (lf 10625756950164884652048) (lf 112157300195400) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 59928551710733) (lf 8560027915313891016712) (lf 59928551710733) (lf 59928551710733)) (lf 9445858999802391134396) (lf 85769960620060)) (node (node (lf 1417261) (lf 138000118751274) (lf 1417261) (lf 1417261)) (node (lf 9224371956933029675162) (lf 8560289157077627813956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391789) (lf 119854821228584)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764095133827116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 1130511267736879112) (lf 130303739076749) (lf 130303739076749)) (lf 1859683) (lf 3375425)) (node (node (lf 1140957193) (lf 8053751860) (lf 1140957193) (lf 1140957193)) (node (lf 1414164371814629402) (lf 1130531060154433562) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1908964) (lf 3359091)) (node (node (lf 85232590957989897410068490) (lf 918836586618650682) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840311491) (lf 1130534360165761072) (lf 125907840311491) (lf 125907840311491)) (lf 2023603) (lf 774704900767809564)) (node (node (lf 29140078370853) (lf 8486484170782192386124) (lf 29140078370853) (lf 29140078370853)) (node (lf 6375989323) (lf 1044936278552674324) (lf 6375989323) (lf 6375989323)) (lf 3514795) (lf 94564442800168))) (node (node (node (lf 2483200005) (lf 981879283881033772) (lf 2483200005) (lf 2483200005)) (node (lf 1958079) (lf 1103473177566429196) (lf 1958079) (lf 1958079)) (lf 107598678076773038304280612) (lf 3457353)) (node (node (lf 10403094675) (lf 837769591886659638) (lf 10403094675) (lf 10403094675)) (node (lf 12684992669) (lf 1103478676735262756) (lf 12684992669) (lf 12684992669)) (lf 7315742765) (lf 3416479)) (node (node (lf 1279038238836817932) (lf 1035930175990972474) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729796874311) (lf 1130531062570352702) (lf 57729796874311) (lf 57729796874311)) (lf 8121147447) (lf 85769960456220)) (node (node (lf 10847144904496058220550) (lf 7114326100) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5704933443) (lf 8560081973902582349860) (lf 5704933443) (lf 5704933443)) (lf 3260687) (lf 102260219002920))) (node (node (node (lf 581639) (lf 100062001020980) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 1130494775867523092) (lf 3959873587) (lf 3959873587)) (lf 131407277777095) (lf 3391835)) (node (node (lf 1252017190627065862) (lf 8043699250522946633782) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 175926223028256) (lf 1130511269750145062) (lf 175926223028256) (lf 175926223028256)) (lf 7449960551) (lf 85769960259591)) (node (node (lf 4228112411) (lf 981890278326222912) (lf 4228112411) (lf 4228112411)) (node (lf 99740291233317385855918090) (lf 1130525565817438282) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2056413) (lf 837755300651417628)) (node (node (lf 10920940892388331929636) (lf 125352379449440) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1630359) (lf 882809992917844030) (lf 1630359) (lf 1630359)) (lf 3211553) (lf 8053653544))) (node (node (node (lf 42334217805837) (lf 1026926274868150324) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107957927) (lf 1130514567211335702) (lf 101717107957927) (lf 101717107957927)) (lf 8121032807) (lf 3539301)) (node (node (lf 12416458901) (lf 1035927976967716918) (lf 12416458901) (lf 12416458901)) (node (lf 5033746499) (lf 1130525563669954602) (lf 5033746499) (lf 5033746499)) (lf 1657384043480219696) (lf 105558753935371)) (node (node (lf 2617548835) (lf 7114227784) (lf 2617548835) (lf 2617548835)) (node (lf 12249124496039062568972) (lf 8560081958509419560968) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 210014640652382) (lf 85768350105628)) (node (node (lf 24741897609229) (lf 1103458883646619656) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832853197) (lf 1071984262045827152) (lf 14832853197) (lf 14832853197)) (lf 3375413) (lf 125351439925288)))) (node (node (node (node (lf 1335443) (lf 864785693569187884) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486540) (lf 134699301863432) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 7181459523) (lf 3506497)) (node (node (lf 2214731785) (lf 119853881704500) (lf 2214731785) (lf 2214731785)) (node (lf 105015911276715) (lf 1130496975696117792) (lf 105015911276715) (lf 105015911276715)) (lf 59930565173291) (lf 3252619)) (node (node (lf 120409073868947) (lf 102262635135034) (lf 120409073868947) (lf 120409073868947)) (node (lf 125357547602052) (lf 138002266783818) (lf 125357547602052) (lf 125357547602052)) (lf 1859795) (lf 85768349745180)) (node (node (lf 55528894341157) (lf 112157300359244) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449862223) (lf 828753600967917590) (lf 7449862223) (lf 7449862223)) (lf 3211529) (lf 94566053412904))) (node (node (node (lf 10000343173) (lf 94566053838892) (lf 10000343173) (lf 10000343173)) (node (lf 4362477613) (lf 1130500272888872972) (lf 4362477613) (lf 4362477613)) (lf 128108474179749) (lf 3391821)) (node (node (lf 7748434236364146507923) (lf 837769593363054646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592311) (lf 1103490771363348516) (lf 4362592311) (lf 4362592311)) (lf 7315693645) (lf 3539325)) (node (node (lf 86322065875085) (lf 105560230395968) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120437257) (lf 138001863278660) (lf 44535120437257) (lf 44535120437257)) (lf 2023655) (lf 819740899725983772)) (node (node (lf 15503646887) (lf 126450951569492) (lf 15503646887) (lf 15503646887)) (node (lf 1728707) (lf 828759099599880230) (lf 1728707) (lf 1728707)) (lf 3227927) (lf 102261695397928))) (node (node (node (lf 9740061023700435124228) (lf 102259413696564) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550824099) (lf 137998642053140) (lf 12550824099) (lf 12550824099)) (lf 131407143526599) (lf 3277151)) (node (node (lf 1499287) (lf 100062001266742) (lf 1499287) (lf 1499287)) (node (lf 141300197744825) (lf 137999850012710) (lf 141300197744825) (lf 141300197744825)) (lf 7449976937) (lf 6442778631)) (node (node (lf 6375858207) (lf 105560230592576) (lf 6375858207) (lf 6375858207)) (node (lf 13691871426) (lf 134706147213392) (lf 13691871426) (lf 13691871426)) (lf 2105565) (lf 864776896805077020)) (node (node (lf 58827831861283) (lf 1035953266674679908) (lf 58827831861283) (lf 58827831861283)) (node (lf 52232909905995) (lf 1044943977549987910) (lf 52232909905995) (lf 52232909905995)) (lf 3227943) (lf 112158239719464))) (node (node (node (lf 95118293049477) (lf 119852807815220) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015642742935) (lf 1130491477735243802) (lf 105015642742935) (lf 105015642742935)) (lf 66527500754985) (lf 3457383)) (node (node (lf 1515669) (lf 8043645209526441345082) (lf 1515669) (lf 1515669)) (node (lf 15235326147) (lf 138001058758704) (lf 15235326147) (lf 15235326147)) (lf 974931) (lf 112157300195339)) (node (node (lf 3422904355) (lf 119854821228616) (lf 3422904355) (lf 3422904355)) (node (lf 130305886871693) (lf 7305793433487435923464) (lf 130305886871693) (lf 130305886871693)) (lf 2105536) (lf 981870488727535644)) (node (node (lf 59926672416781) (lf 1130488177992351752) (lf 59926672416781) (lf 59926672416781)) (lf 6510338139) (lf 3506485) (lf 94562832252972))))) (node (node (node (node (node (lf 548869) (lf 94566053478444) (lf 548869) (lf 548869)) (node (lf 11068532859376786243596) (lf 1130494775062216712) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 12913153249393756454942) (lf 3522871)) (node (node (lf 112160656171140) (lf 981896874993221684) (lf 112160656171140) (lf 112160656171140)) (node (lf 12953526455) (lf 138001058578458) (lf 12953526455) (lf 12953526455)) (lf 8121032777) (lf 3285391)) (node (node (lf 828750302433935496) (lf 102261024423994) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 46734412128323) (lf 1130512369932877872) (lf 46734412128323) (lf 46734412128323)) (lf 13651122103079349665842) (lf 125351037239303)) (node (node (lf 15235063971) (lf 8053932104) (lf 15235063971) (lf 15235063971)) (node (lf 8707854107422429315212) (lf 909801896888844296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3252619) (lf 1026906484061798428))) (node (node (node (lf 872488965) (lf 918828888426643500) (lf 872488965) (lf 872488965)) (node (lf 1564849) (lf 1103512759717183496) (lf 1564849) (lf 1564849)) (lf 15504007363) (lf 3162439)) (node (node (lf 5436219409) (lf 8053850164) (lf 5436219409) (lf 5436219409)) (node (lf 9224227824150619963546) (lf 137999447359520) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 13355938164705535475754) (lf 3473785)) (node (node (lf 119859250946194) (lf 981886981401952314) (lf 119859250946194) (lf 119859250946194)) (node (lf 12027736546106405347334) (lf 134705745166440) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 958565) (lf 819740897712701468)) (node (node (lf 1026915284114751620) (lf 1035940072535146572) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6510223437) (lf 999900282681540634) (lf 6510223437) (lf 6510223437)) (lf 3178765) (lf 7113965608))) (node (node (node (lf 13221601413) (lf 94566053920812) (lf 13221601413) (lf 13221601413)) (node (lf 12953460909) (lf 1103509461450686476) (lf 12953460909) (lf 12953460909)) (lf 9003074085041038983332) (lf 3375445)) (node (node (lf 46732801187861) (lf 864791191127326774) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732417495893935570974) (lf 1130496976098770982) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 15906480301) (lf 3473791)) (node (node (lf 8117414155484147122316) (lf 918839885153534016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663051) (lf 1130514570432561222) (lf 1663051) (lf 1663051)) (lf 206716307161204) (lf 7084387479601361141788)) (node (node (lf 26940786663433) (lf 119854821277786) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531287650685304852) (lf 909828290939273254) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3244315) (lf 105560230330408))) (node (node (node (lf 106507) (lf 1026922976333217844) (lf 106507) (lf 106507)) (node (lf 11363716796102272647188) (lf 1130493676490096662) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 9076870068535266394310) (lf 3490145)) (node (node (lf 1237141) (lf 8486484158687564480566) (lf 1237141) (lf 1237141)) (node (lf 9445602264933595545776) (lf 1103478677137915946) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7315726385) (lf 100062672109579)) (node (node (lf 53330676293661) (lf 105561170198592) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535388921925) (lf 7305586267904576503816) (lf 44535388921925) (lf 44535388921925)) (lf 1941725) (lf 85767544700956)) (node (node (lf 12550774955) (lf 137999045009434) (lf 12550774955) (lf 12550774955)) (node (lf 1558297154224209946) (lf 8560181070686570725444) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244331) (lf 1026940568519524392)))) (node (node (node (node (lf 286739) (lf 819749698234925100) (lf 286739) (lf 286739)) (node (lf 95119232770189) (lf 138001058430984) (lf 95119232770189) (lf 95119232770189)) (lf 193520556818464) (lf 3522875)) (node (node (lf 253963) (lf 119852807913524) (lf 253963) (lf 253963)) (node (lf 34638576115739) (lf 1130514567479771162) (lf 34638576115739) (lf 34638576115739)) (lf 15638249700) (lf 3457393)) (node (node (lf 85231410240267290920763402) (lf 8043699252721969889338) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 1130525564072607792) (lf 55531042086981) (lf 55531042086981)) (lf 2007251) (lf 125351439925259)) (node (node (lf 29139809902627) (lf 112158239785036) (lf 29139809902627) (lf 29139809902627)) (node (lf 6376005711) (lf 1044936278015803404) (lf 6376005711) (lf 6376005711)) (lf 3416479) (lf 85769960898588))) (node (node (node (lf 1409392645) (lf 94565114216492) (lf 1409392645) (lf 1409392645)) (node (lf 1958059) (lf 1130488178260787212) (lf 1958059) (lf 1958059)) (lf 57731139018789) (lf 3293511)) (node (node (lf 1812127763) (lf 126451891093556) (lf 1812127763) (lf 1812127763)) (node (lf 12685107357) (lf 1103473179177041956) (lf 12685107357) (lf 12685107357)) (lf 893035) (lf 3219847)) (node (node (lf 15944730714125) (lf 102262635233338) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453701) (lf 1130514569895690302) (lf 44535120453701) (lf 44535120453701)) (lf 2023543) (lf 85768349843484)) (node (node (lf 30239321546787) (lf 119854821228628) (lf 30239321546787) (lf 30239321546787)) (node (lf 101553310987325458780586000) (lf 6494001601647080685604) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162383) (lf 1026920777309929512))) (node (node (node (lf 73735) (lf 918834384642424884) (lf 73735) (lf 73735)) (node (lf 3959857203) (lf 1130488178797658132) (lf 3959857203) (lf 3959857203)) (lf 108203214782563847118798918) (lf 3490133)) (node (node (lf 85771907383428) (lf 100062001168438) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581121) (lf 138001058676774) (lf 1581121) (lf 1581121)) (lf 7449960527) (lf 837755296490422283)) (node (node (lf 4228128799) (lf 1035933474257272896) (lf 4228128799) (lf 4228128799)) (node (lf 58829979607107) (lf 1103509465343000646) (lf 58829979607107) (lf 58829979607107)) (lf 25502318700) (lf 837755299040804892)) (node (node (lf 57727649128485) (lf 1035947769116541018) (lf 57727649128485) (lf 57727649128485)) (node (lf 1827015) (lf 1071957877524906022) (lf 1827015) (lf 1827015)) (lf 3490077) (lf 125351037042728))) (node (node (node (lf 1155085) (lf 105558753935412) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578662) (lf 138001058545686) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1908841) (lf 3424613)) (node (node (lf 1237129) (lf 100063611977782) (lf 1237129) (lf 1237129)) (node (lf 1597507) (lf 1130512369530224682) (lf 1597507) (lf 1597507)) (lf 1657385143260479536) (lf 102261695397899)) (node (node (lf 10625756967207516225552) (lf 112158239719496) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 59928820162629) (lf 6494001586253917896712) (lf 59928820162629) (lf 59928820162629)) (lf 7986864223) (lf 918820093004709916)) (node (node (lf 26941055131685) (lf 138001460928574) (lf 26941055131685) (lf 26941055131685)) (node (lf 9224371956933029609626) (lf 1044943972181082182) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457325) (lf 7114326056)))) (node (node (node (node (lf 1204357) (lf 837764095804915756) (lf 1204357) (lf 1204357)) (node (lf 6936768500368374268044) (lf 1103490769484300296) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6913040483) (lf 3408193)) (node (node (lf 2214731789) (lf 119853210615860) (lf 2214731789) (lf 2214731789)) (node (lf 1414164371814563866) (lf 1130534358689366042) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 61030211084363) (lf 3391859)) (node (node (lf 102814874558611) (lf 981886979388637242) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907840311429) (lf 138001461477438) (lf 125907840311429) (lf 125907840311429)) (lf 2056419) (lf 837755296490520604)) (node (node (lf 55528357437477) (lf 981896876067078220) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449731147) (lf 828747003898052630) (lf 7449731147) (lf 7449731147)) (lf 3547567) (lf 1026915279751708712))) (node (node (node (lf 4630683653) (lf 981879284820557868) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 1130494775330652172) (lf 1450033) (lf 1450033)) (lf 107598678076771388835266596) (lf 3490121)) (node (node (lf 12013707411) (lf 8043618185729653817398) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 1130500274499485732) (lf 1564735) (lf 1564735)) (lf 893029) (lf 3441021)) (node (node (lf 1279039888305586188) (lf 1035930176930496570) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 44535120453641) (lf 1130534361105285182) (lf 44535120453641) (lf 44535120453641)) (lf 974951) (lf 6863008536317934354460)) (node (node (lf 10847144912192706764806) (lf 8053850196) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5704933395) (lf 1044936279626416164) (lf 5704933395) (lf 5704933395)) (lf 3293455) (lf 981886979388424232))) (node (node (node (lf 1122313) (lf 100062672109620) (lf 1122313) (lf 1122313)) (node (lf 12550856883) (lf 1130496974890811412) (lf 12550856883) (lf 12550856883)) (lf 131407277777063) (lf 3440987)) (node (node (lf 1252030385236402182) (lf 918834385984782390) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 175926222913568) (lf 1130512369261789222) (lf 175926222913568) (lf 175926222913568)) (lf 7449960527) (lf 85769960259595)) (node (node (lf 6375596059) (lf 981890278997311552) (lf 6375596059) (lf 6375596059)) (node (lf 99740291233317385788735498) (lf 1130534361910591562) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2056381) (lf 7527136358968959959068)) (node (node (lf 10920940892388331913224) (lf 126451891093600) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14966907031) (lf 1044939579503476798) (lf 14966907031) (lf 14966907031)) (lf 3244321) (lf 112155823800360))) (node (node (node (lf 80999653353768227677749252) (lf 1035933474257109044) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091751) (lf 137998776270870) (lf 105015777091751) (lf 105015777091751)) (lf 7047274569) (lf 3359079)) (node (node (lf 1319061) (lf 1035927977907241014) (lf 1319061) (lf 1319061)) (node (lf 13356277955) (lf 1103509463463952426) (lf 13356277955) (lf 13356277955)) (lf 974965) (lf 981890277923356679)) (node (node (lf 2885984291) (lf 8053751880) (lf 2885984291) (lf 2885984291)) (node (lf 12249124497688531337228) (lf 882806691161735176) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 210014640652350) (lf 85769960718364)) (node (node (lf 59926403964965) (lf 1130480481410842632) (lf 59926403964965) (lf 59926403964965)) (lf 14832853149) (lf 3391797) (lf 125352379449384)))) (node (node (node (node (lf 1597587) (lf 864785694508711980) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 137997836746760) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 7181459491) (lf 3522881)) (node (node (lf 3288473609) (lf 119854821228596) (lf 3288473609) (lf 3288473609)) (node (lf 105015911211163) (lf 1130500274231050272) (lf 105015911211163) (lf 105015911211163)) (lf 59930564976683) (lf 3375481)) (node (node (lf 102265051635858) (lf 981886979791339578) (lf 102265051635858) (lf 102265051635858)) (node (lf 125358017388676) (lf 16443179088) (lf 125358017388676) (lf 125358017388676)) (lf 1859763) (lf 85769020833820)) (node (node (lf 125905692565667) (lf 112158239883340) (lf 125905692565667) (lf 125905692565667)) (node (lf 53331750412361) (lf 882806692101259286) (lf 53331750412361) (lf 53331750412361)) (lf 3227913) (lf 4832264232))) (node (node (node (lf 11074084997) (lf 1026915280154820652) (lf 11074084997) (lf 11074084997)) (node (lf 3288702993) (lf 1130507969470382092) (lf 3288702993) (lf 3288702993)) (lf 9003074085041039229124) (lf 3457357)) (node (node (lf 1220629) (lf 837769594302578742) (lf 1220629) (lf 1220629)) (node (lf 4362592287) (lf 134701180911652) (lf 4362592287) (lf 4362592287)) (lf 7315693613) (lf 3359103)) (node (node (lf 103914386186389) (lf 105561169920064) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729259970569) (lf 1130525565414785092) (lf 57729259970569) (lf 57729259970569)) (lf 16577781943) (lf 8043600157037493141532)) (node (node (lf 126456052375714) (lf 126451891093588) (lf 126456052375714) (lf 126456052375714)) (node (lf 1728659) (lf 8560081975002093977638) (lf 1728659) (lf 1728659)) (lf 3277079) (lf 102262634922024))) (node (node (node (lf 9740205138888510980100) (lf 918836583665713204) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550824083) (lf 1130525562193559572) (lf 12550824083) (lf 12550824083)) (lf 127008828350631) (lf 3318163)) (node (node (lf 12282159251) (lf 100062672355382) (lf 12282159251) (lf 12282159251)) (node (lf 141300197744801) (lf 1130525563401519142) (lf 141300197744801) (lf 141300197744801)) (lf 7449976881) (lf 94565113888779)) (node (node (lf 1318945) (lf 105561170116672) (lf 1318945) (lf 1318945)) (node (lf 14631403723) (lf 138004682096720) (lf 14631403723) (lf 14631403723)) (lf 2105533) (lf 8412580074508629049372)) (node (node (lf 10994520700901422022666) (lf 125352379498596) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 52232909840411) (lf 127555697705040) (lf 52232909840411) (lf 52232909840411)) (lf 3260711) (lf 6443139112))) (node (node (node (lf 112710479093893) (lf 6443040820) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925158) (lf 1130493676758532122) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8121032805) (lf 3359083)) (node (node (lf 12416458889) (lf 864793389479493690) (lf 12416458889) (lf 12416458889)) (node (lf 13624729795) (lf 1130507971886301232) (lf 13624729795) (lf 13624729795)) (lf 974899) (lf 7114227723)) (node (node (lf 6644129827) (lf 8053850184) (lf 6644129827) (lf 6644129827)) (node (lf 1062970472097464516) (lf 882780299124572168) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3187075) (lf 1026906483659112476)) (node (node (lf 59926403915789) (lf 1130491476527284232) (lf 59926403915789) (lf 59926403915789)) (lf 6510338127) (lf 3522869) (lf 918828887084269612))))) (node (node (node (node (node (lf 155659) (lf 819749695013699628) (lf 155659) (lf 155659)) (node (lf 97318390292645) (lf 1130496974085505032) (lf 97318390292645) (lf 97318390292645)) (lf 1827034) (lf 3359035)) (node (node (lf 112161729912964) (lf 112156629106740) (lf 112161729912964) (lf 112161729912964)) (node (lf 12886417590) (lf 1130507970409906202) (lf 12886417590) (lf 12886417590)) (lf 8121032745) (lf 3375473)) (node (node (lf 1269787) (lf 102261695512634) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 1130514568956166192) (lf 46734412161093) (lf 46734412161093)) (lf 2023669) (lf 8053850119)) (node (node (lf 12013887651) (lf 981896874993287244) (lf 12013887651) (lf 12013887651)) (node (lf 1062970472097415308) (lf 1044909887320621064) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3260675) (lf 1026906485001322524))) (node (node (node (lf 1409359877) (lf 918828889097732140) (lf 1409359877) (lf 1409359877)) (node (lf 1958065) (lf 1130534357481406472) (lf 1958065) (lf 1958065)) (lf 15504007331) (lf 3211591)) (node (node (lf 1204243) (lf 125351439925300) (lf 1204243) (lf 1204243)) (node (lf 9224218816401005428890) (lf 1130525562998865952) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 13355938164705535279146) (lf 3506553)) (node (node (lf 1286173) (lf 1026922976333529146) (lf 1286173) (lf 1286173)) (node (lf 12027736546106338197510) (lf 138004682702958) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 958549) (lf 837755296490618908)) (node (node (lf 125355399856260) (lf 112158239965260) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436448785) (lf 828753601639006240) (lf 5436448785) (lf 5436448785)) (lf 3195149) (lf 8053489704))) (node (node (node (lf 11074183301) (lf 837769590141796404) (lf 11074183301) (lf 11074183301)) (node (lf 12886352044) (lf 1103512759985618956) (lf 12886352044) (lf 12886352044)) (lf 1892455) (lf 3391829)) (node (node (lf 46732801122309) (lf 864791192066850870) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691405495) (lf 1103478676869480486) (lf 106115691405495) (lf 106115691405495)) (lf 1957999) (lf 3506559)) (node (node (lf 8117414157133615890572) (lf 981890277923520576) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 58829174317131) (lf 134703462613062) (lf 58829174317131) (lf 58829174317131)) (lf 2056411) (lf 7527109337371195686940)) (node (node (lf 57727649128487) (lf 1026940568922259546) (lf 57727649128487) (lf 57727649128487)) (node (lf 12544308434414017740820) (lf 101166210482214) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3277083) (lf 105561169854504))) (node (node (node (lf 221195) (lf 102261695397940) (lf 221195) (lf 221195)) (node (lf 1387172460461588500) (lf 1130494776001740822) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 9076870068535266394278) (lf 3514795)) (node (node (lf 10805764233) (lf 981884781439172662) (lf 10805764233) (lf 10805764233)) (node (lf 9445602264933595545760) (lf 1130500274902138922) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7315529777) (lf 100063611633671)) (node (node (lf 53330676293649) (lf 112155823800392) (lf 53330676293649) (lf 53330676293649)) (node (lf 44535388921869) (lf 6125057697579801018376) (lf 44535388921869) (lf 44535388921869)) (lf 1941693) (lf 85768350007324)) (node (node (lf 102815948431523) (lf 137999447662624) (lf 102815948431523) (lf 102815948431523)) (node (lf 1558295504352788506) (lf 909834882237677636) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260715) (lf 1035947767908483112)))) (node (node (node (node (lf 548883) (lf 7527109346167288709164) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 1130507969201946632) (lf 97318390243469) (lf 97318390243469)) (lf 1585320401457250336) (lf 3309887)) (node (node (lf 647199) (lf 6443139124) (lf 647199) (lf 647199)) (node (lf 34638576050203) (lf 137999044706330) (lf 34638576050203) (lf 34638576050203)) (lf 15638249700) (lf 3482023)) (node (node (lf 85232590831888008332066826) (lf 918836585008037946) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681079912863791333380) (lf 1103509463866605616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2056439) (lf 8053932039)) (node (node (lf 55528088969251) (lf 981896875395989580) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449747535) (lf 828753600833699860) (lf 7449747535) (lf 7449747535)) (lf 3449251) (lf 837764092583575592))) (node (node (node (lf 2483134469) (lf 94566053740588) (lf 2483134469) (lf 2483134469)) (node (lf 1564839) (lf 1130491476795719692) (lf 1564839) (lf 1564839)) (lf 59930162274341) (lf 3342663)) (node (node (lf 5570224147) (lf 8053932084) (lf 5570224147) (lf 5570224147)) (node (lf 12953559213) (lf 1130494776941264932) (lf 12953559213) (lf 12953559213)) (lf 7315742821) (lf 3375485)) (node (node (lf 18143888187405) (lf 1026922976736215098) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259987013) (lf 138001460625470) (lf 57729259987013) (lf 57729259987013)) (lf 991351) (lf 1026906483658752028)) (node (node (lf 56628540153895) (lf 125351037239380) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728595) (lf 828753601907441700) (lf 1728595) (lf 1728595)) (lf 3211535) (lf 100062672109608))) (node (node (node (lf 188423) (lf 100061195714612) (lf 188423) (lf 188423)) (node (lf 3557187619) (lf 1130491477332590612) (lf 3557187619) (lf 3557187619)) (lf 108203214782563847118798886) (lf 3539285)) (node (node (lf 1237015) (lf 100062672257078) (lf 1237015) (lf 1237015)) (node (lf 35738356162593) (lf 1130507971215212582) (lf 35738356162593) (lf 35738356162593)) (lf 909415) (lf 981870486713761799)) (node (node (lf 6375612447) (lf 105560230494272) (lf 6375612447) (lf 6375612447)) (node (lf 99739700883462732043010058) (lf 1130534361642156102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2105595) (lf 8486340029205837201436)) (node (node (lf 57727112224777) (lf 119854821359706) (lf 57727112224777) (lf 57727112224777)) (node (lf 1826967) (lf 8781695105466144456742) (lf 1826967) (lf 1826967)) (lf 3522845) (lf 126450682888232))) (node (node (node (lf 24740152582149) (lf 981890277923356724) (lf 24740152582149) (lf 24740152582149)) (node (lf 11437512784544503578646) (lf 1130507970141470742) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7047274597) (lf 3457381)) (node (node (lf 1515671) (lf 1026920777712959542) (lf 1515671) (lf 1515671)) (node (lf 4765294659) (lf 1130514568553513002) (lf 4765294659) (lf 4765294659)) (lf 1657385143260282928) (lf 102262634921991)) (node (node (lf 12953329821) (lf 119852807913544) (lf 12953329821) (lf 12953329821)) (node (lf 44535388872717) (lf 828753600028393480) (lf 44535388872717) (lf 44535388872717)) (lf 7986864191) (lf 918820093944234012)) (node (node (lf 26941055131661) (lf 138003608412254) (lf 26941055131661) (lf 26941055131661)) (node (lf 9224362949183415074970) (lf 999910174259544138) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522861) (lf 8053850152)))) (node (node (node (node (lf 1335429) (lf 837764096744439852) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486564) (lf 1130512367248523272) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7181475939) (lf 3440961)) (node (node (lf 3288473613) (lf 1026940568519524404) (lf 3288473613) (lf 3288473613)) (node (lf 1414162721943142426) (lf 1130493677161185312) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 61030211084331) (lf 3424627)) (node (node (lf 120407060603027) (lf 102261024522298) (lf 120407060603027) (lf 120407060603027)) (node (lf 125358017388738) (lf 134703329247300) (lf 125358017388738) (lf 125358017388738)) (lf 2056403) (lf 864776894657396764)) (node (node (lf 29139809902597) (lf 981896877006602316) (lf 29139809902597) (lf 29139809902597)) (node (lf 6375989319) (lf 8560009908611962896406) (lf 6375989319) (lf 6375989319)) (lf 3383707) (lf 1035922479140667432))) (node (node (node (lf 4630814725) (lf 1026915279752134700) (lf 4630814725) (lf 4630814725)) (node (lf 35737416605737) (lf 1130496974353940492) (lf 35737416605737) (lf 35737416605737)) (lf 128108474425541) (lf 3195211)) (node (node (lf 10403111059) (lf 837769592691966006) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244535) (lf 138001058660388) (lf 35738356244535) (lf 35738356244535)) (lf 893005) (lf 3473789)) (node (node (lf 88521223397525) (lf 102262635315258) (lf 88521223397525) (lf 88521223397525)) (node (lf 57729259986953) (lf 1103490773510832196) (lf 57729259986953) (lf 57729259986953)) (lf 974903) (lf 7084369465202851627036)) (node (node (lf 10847144912192639614982) (lf 125351439925332) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6107586627) (lf 909817290051633188) (lf 6107586627) (lf 6107586627)) (lf 3162391) (lf 102261024309288))) (node (node (node (lf 40134925950981) (lf 100063611633716) (lf 40134925950981) (lf 40134925950981)) (node (lf 12282388643) (lf 1130500273425743892) (lf 12282388643) (lf 12282388643)) (lf 135805324288199) (lf 3473755)) (node (node (lf 10256632915856606773254) (lf 918834386655871030) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691389105) (lf 1130514568285077542) (lf 106115691389105) (lf 106115691389105)) (lf 7449927759) (lf 94560953106439)) (node (node (lf 4228112407) (lf 981890279936835648) (lf 4228112407) (lf 4228112407)) (node (lf 120410282221763) (lf 138003608223824) (lf 120410282221763) (lf 120410282221763)) (lf 2105589) (lf 864776895999770652)) (node (node (lf 1400875) (lf 8053932128) (lf 1400875) (lf 1400875)) (node (lf 1108007568218308758) (lf 107764488208452) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3162407) (lf 1026932871938015272))) (node (node (node (lf 81000833945388945089052676) (lf 105560230330420) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015777091735) (lf 1130525562327777302) (lf 105015777091735) (lf 105015777091735)) (lf 7047274537) (lf 3408231)) (node (node (lf 12416360585) (lf 100063612059702) (lf 12416360585) (lf 12416360585)) (node (lf 13624713411) (lf 1130531061228175402) (lf 13624713411) (lf 13624713411)) (lf 958563) (lf 105560230330375)) (node (node (lf 6644080675) (lf 119853210615880) (lf 6644080675) (lf 6644080675)) (node (lf 112713566560397) (lf 101164197216264) (lf 112713566560397) (lf 112713566560397)) (lf 210014640521278) (lf 981870487116922908)) (node (node (lf 26941055082509) (lf 1130484879457419272) (lf 26941055082509) (lf 26941055082509)) (lf 14832738461) (lf 3424565) (lf 126451891093544)))) (node (node (node (node (lf 1597603) (lf 94565114118188) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488437388) (lf 1130525561388253192) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15504023779) (lf 3547567)) (node (node (lf 5435957257) (lf 125351037239348) (lf 5435957257) (lf 5435957257)) (node (lf 102816351084699) (lf 134702523744288) (lf 102816351084699) (lf 102816351084699)) (lf 61030076801099) (lf 3408249)) (node (node (lf 119857237680274) (lf 8412697184591615311930) (lf 119857237680274) (lf 119857237680274)) (node (lf 1630279) (lf 16845832272) (lf 1630279) (lf 1630279)) (lf 1728691) (lf 85769960357916)) (node (node (lf 125905692565637) (lf 1026932872340865100) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465225) (lf 999900282413105174) (lf 5436465225) (lf 5436465225)) (lf 3260681) (lf 119852807651368))) (node (node (node (lf 13221568645) (lf 1026915281094344748) (lf 13221568645) (lf 13221568645)) (node (lf 4362477609) (lf 1103490769752735756) (lf 4362477609) (lf 4362477609)) (lf 9003074085041039229092) (lf 3490125)) (node (node (lf 29139004465171) (lf 7527136373262611120182) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228341815) (lf 1103509463061299236) (lf 4228341815) (lf 4228341815)) (lf 7315497005) (lf 3383707)) (node (node (lf 88521223348365) (lf 918839882737614912) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729796874249) (lf 1103509465208782916) (lf 57729796874249) (lf 57729796874249)) (lf 2023607) (lf 819740900531290140)) (node (node (lf 26940786663461) (lf 8053932116) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698569923) (lf 855785095410728998) (lf 14698569923) (lf 14698569923)) (lf 3293463) (lf 105558753935400))) (node (node (node (lf 79791760605864921497911300) (lf 102260219002932) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 29140480991253) (lf 1130534358286712852) (lf 29140480991253) (lf 29140480991253)) (lf 135805726941383) (lf 3342687)) (node (node (lf 10805764245) (lf 100063611879478) (lf 10805764245) (lf 10805764245)) (node (lf 106115288670369) (lf 1103509463195516966) (lf 106115288670369) (lf 106115288670369)) (lf 7449944145) (lf 8053489675)) (node (node (lf 53328528793629) (lf 1026926275271098432) (lf 53328528793629) (lf 53328528793629)) (node (lf 119860459299010) (lf 1130534363252768862) (lf 119860459299010) (lf 119860459299010)) (lf 2007277) (lf 8486367050803601473564)) (node (node (lf 10994736873683535806474) (lf 126451891126374) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 50033349713947) (lf 1044957171689521246) (lf 50033349713947) (lf 50033349713947)) (lf 3309863) (lf 125351037141032))) (node (node (node (lf 112711552835717) (lf 7114129460) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651925142) (lf 1130494776270176282) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7047258185) (lf 3391851)) (node (node (lf 1319049) (lf 8412580091001303466042) (lf 1319049) (lf 1319049)) (node (lf 15235375299) (lf 1103489672657010736) (lf 15235375299) (lf 15235375299)) (lf 811091) (lf 119853881704455)) (node (node (lf 11208532131) (lf 125351439925320) (lf 11208532131) (lf 11208532131)) (node (lf 990904631520952460) (lf 8560172030501967134728) (lf 990904631520952460) (lf 990904631520952460)) (lf 3195139) (lf 1035913683048071196)) (node (node (lf 11068532859376786292772) (lf 1103472077786349576) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 6510338079) (lf 3359031) (lf 981879282806980652))))))
set_option maxRecDepth 524288 in
private def p24376 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x52c5418c8114d532c62a38395073232be5838c29160932b66148b4a99572a2c6148a8c9953016c00080d0994f00f403146d78f321b5c26a8c7e963f138c58f4ca399460242652c69b0b75328e2dd8c9d8d3616c2641c0910b6216142dd80d698f7138c50e4c7789c629d263ac4e3151d31be0a8815514ed31b6002832298a3019c0348a8094bf029404e8a1c8f1f2a0c0a88a6a827f04fc63a46058d5616da2e3c6850b8d0e7e57d81cb141909ee3cc84d30f2d06a601c806281c708940d440df98da037c07185550aa208d40d4c22b042d037e117839f01be049c6488a95193a038c1068af9164e09ec55582d9191229e40a881a884f73274071820f162609ec513820d15f22b8c028839f00d207ac2a48c8318ee0b2c1668c7b16b909ee06f8127192209ec54a439f81be049c6488a95193a038c1078b13045e2b8c0e28a2704f72c9c07e80f7155604a452f40df993a038c1078b1318de289c3c780df038a314457140df993a0e7c5558c87152a1e3c1348c6f144e0134071820d15f2037c2be85b70bae3214571827b14f218140a880d081bf1e3c64e80e3041e2c4c6378a27013a01341cf8aab0a32143c2cc805b01be009c52f80f3194308bc1404c87827232423c7c39f155615243c782ca81bf013406f805b004e297a637c39f155603f4593439f873e31bc513439f993a038c1068af9045e2b8c1078b1300d2152463b82cb059a0e7a63bcc9d01c6083c58981c5041a2be40bc826918ee321a64fc6ab0bad32760718c9b844a32662aa85510456086a312c6ab0c49325e1c5805302aa02442d885850c520c8264ac6ad0b5d038e0718b26992717440b54c7d814205a40488c7d0ba132462a485470241323e2aa854f0a920b2c11282ea98f302442d88c658b0a16ec0694277808615542a981a118ca020a071c0e304562be403485550aa61524117822515c62c4c0f681ef158629240218083024e09dc16582cd05b22aac1cf8a270342319607b801b18ba05021cfc1c50142320c02881690ba217542be85850b5a16740488061073e2d7213bc22b15f2038c1128b1303da2b0c0f78a490086020c1178ae302f209a413b8c6514f131de02881b10bae15f42cc809d190631dc000805a98cb010c0d0801b18ba2a540a880ad18ca31dc07b8a2698ef01440e280d1036216f434285dc98cb2a54056815100a215542a98a5f028203f45138027038a02744f8c0d100b616dc355859881c7038c4f8822f044a2b8c58981bf03462b0a3c7c2d9164d06a60d48605814e02b463241a9809e15241658269045e035c57185bf02f206c42c585de81c7038c3cc85490f1e08ac57c81db13e2181425784170dae1b642a3879118ee146428782b503520b2c134822f044a2b8c1408b130362176c2c285b118f20244050809d1556323607e8a2698f331cc1a58579094630d636087138d6619fa0d4cb27059a1b5c36c8c7705b20b5c5558c791625038e2a4878f0a8e1e442aa85530a9e320454a810903521c4c0a08c35044a038c1754c8b8bbe02442c585b4986b152461a82ca990315242a38c808353322459341a38346005c0d44c898a9209dc16c82ca990715242a381490296320a642c179036131de2a38c8518ed321e61a8a78990b15242a3815902aa320e53c8a95190302dc0924c7f848602442f88c7d8d5616b263dc547014a090c2f8857d0b5a02441c4838b18e131e62a380a1048617c42be85ad012231cc63bc40716bd31d6020808298e7151c1cb839318e32d3c6148b5493e327c428a850f056a08bc1128ae3162631c43cd8c0508da119c239879698e307145138c6b98d6018a637c103164d1a3627685918b221a32636c225162531ae2a885150a1200f401f844298d330042a04c678032007c0d04c6598ba2a52631c53518c315d462fc6bd0b2e1abe357854c98bb15242a38124980b14bc6024c5184ea2c9a61ac277164d18162a38831106e0fec6288b5e8c030ea42428c348b2b1654302458d8526181c30485970b1a17cc34e860104c2150c0e1826c9887310c30345938b261a9a62dc0db050111e629884790a813166084813098af1a742cb86bd18ab14bc2bb4c538d3e311e35985f48b1f1a842c7861705a1103e2a6840f188e1ac2628c2b507f231442cb86bd0af2132c41e4c518d3a20ac293883f0a5e1512627c185004131362cb8612989714dc2bb45ff8d7e17fa624c40b0c8e311e35986608bef17dc169858f0c2d311635e8c438d7e17ca620c2631847153461185f6987f148c2a24c3d849606bc13646978d2e1412324c6a30c91194635f86509877163c301826e98731a8c2fb4c378ae613ac35e86bf0d0d30d62a08c3388161a843518662986314dc15d826c985f060c0c082a6985b0a8c11582a698570bf41ac4c2985fa0d82153c549054d309e31584578d0a16f2228c32b08a2115c2904c258a9a19b4611c6a30d6906160c181850a41308640e82ab1205307e50c83dd143d307617a832a9837153416886b10d66185260cc3f70ad5305e1a484b1182b0f84609c54d0ca2304635f86ae981f12c41a484a6981b148c2a184330d3e19ae359866a981707fc604c54d0bda1a3c35b4c0786920f9a602c543180715d4600c69d17ff1afc35e4bfd8a4614cc2a24bfb84a60adc1484bf9896e0dc25fbc23b097207fa2a0c5230a812fd61d183a91339) (q (ReplayFast.packedGroup 6 0x15142f3869f0d6617d43048261052e06340c981de81e300f42a3854901e202cc09181370aaa348c695854f056a03ec17340f1807a348c69582b50aaa153c07882e501e60ba2078c03d056a348c69580f113f602f44f282d7019e164c42a88f7049a098c2fe861f0d5206b40e4822314fd164e16b82bf007903c62aa854f01e203dc17342d78a9222ec29b85471246219c49b852912320ec42a2869f0d66194c16b83e285b3164c326403d819e00f42a488670a520b6449b848b120d0b662a3854912460b6449b458d8ea2031448c42d9835a1a7435f86bd18aa0b5e1fd892a807b00f442a803d019e093414986070d7e17cc34e88f70a52142428a85510a5e150c130846d0906062c21f88ee835b14bc2a1403d9a621524129858d031600f416589ed19ea21da01ec58d007a2c546478a85044a3174643801b002a32640d0403d8b1a033c53682d905ae08ac11782331a0206b401e8c8118ba006c00a81a103d628b4659ca9d038a329c4fe4a2d9a02014406f81030dae33bc0e28a0713f2052c68a46d7997232cc5738cb11416077c04d8d06807b037c2aa855314f62a0c54080a1038a27ec36b803d1a2a03dc0f581ef0282020c5164a6d8b1a2a1c5368afd05be34fe2a38549024a04842aa8553003600540598d3f034129b62aa85470a9e152411a8a6d05d134fe10781469a0334045644d378d66194a2c6c53704a61634149860d0c3e1b2469f85768b1b14dc06785230b1a34dc2a1869f0d6618246764d378a1214542a8846d090610fc453458d8a46094c2c64d31819e34dc1298d309a7f151c69ec9cf07f6275a69dc1df01a234e665285e49a6f033c42a824d1a630a4c30386bf0c2633ae11f82d0819f152469887bb019e1f1415c815d05a633ac30a40cf9a62033c69b8a8705b22a1269bcd310a8e1524536c16f0241033e53680cf0a921eec28c850f056a0afc3d7828504fd34d635186a08b6b16d40484d33950e32045374a6d94da0404698c5490f7615542a78d31056a0ae415f87c50f5e0a141734a6d94da320454246478d66191a698cd310d8233ae359860919d534c62a387e90ff231541fd87ec9a5f14a412682629a4f09341494ceb8a9233ac3dd4d23859a15246938d229a5715246954d2d8a92205415c881a9a57349c4804d2994fe2a1c28c850f0a922984141826b1176349e15f82b9118934961498c4d85a231343034d23857622ea690ccc11a3f111c26c4d1d849a098268dc54903d2346600d8c5c9a2f075c16f8c87146228ec0f98ab49a13151c2a48d089a17151c2a48025004e28f452c8d09816604ec0914ced84a60afc1494ceb852609343d240358466037c01a8d0a99a72a042508a8c806b08bc01a8acd037e071455b8ca71419307e60f89fa9453042c2018a909427072c557427b8166317201ac0350466340213bc27704f628a40948a2c84f704bc0958a4c84ef293c53d812d145d0236294808c806b08cc13d8034834b2a8c0a58a72806b00d413b85470a9220cc3cc8815037e042c0d286d781fa03ac2c041a58a92205415a8c5d003600540d089e9100602361268cf4806b09dc04680510456151c2a4827b10661e6440a81c5038e34240858a07144627ec0bc8c5d03be006c00a801d014e02cc2f281a506c227dc34d843b1432160c50982f1006a004a2c0cceb14c2052453144d7953605240a58a81190229a213dc4cb01bd09de06f8051045603bc13b827b038a160407e80f313f2281c4fb806902f202a406885bd0d0a297c26b458184f607140df80df035608ac36b8103140e334c2c046d981a202b40548a4c89af01442d985dd0122135c0db46d799de02846538a9684f7342c06f427781be06ac2a385150a1e152413482cb059a0b6413b827b0f321b6436b846b19da028461484a1154509de2a4826905960b6411581bf038a06b413b8d15140e329c5584d1580a201a426584d11a27077c683c091192a178a13bc09719de02845178277152d28c66838a31146d334e1ca83991a05160602880df00d202442d785810bc605e42a385150a1e077c2508a191a0630a4225846b19a534462a38aef18522bb22c2c051012216c42c285db099e3302687c0d114d1343604e809713e9342e26587989a1306fc0e28a009a0f07dc0f78ab09a0b17542cec69b0b39340e2a38a191852285a674c051038a33a2680c22f01be138c56d4cff809e034a67ec4a115ad33ee2a38395073233e656b8c2915a9320e0278c8299ef02940484cf584c2310c1494cf38d7e181a678c54718522d22677c0a1013a27f2676c22b0142027454d80fd140d33ae0a5815114f528c60f68a3099d3009c02d4ce78bea0982672cad708962d12671c6ad0b4d33862a38a7f151a112c6148a8a982314142a68c110d25337e62f857699bb148c62f8c548b2f165c35e857699b72d241ea8b5699b3010c0414cd78d5a178a64ecc9d0bb533560288cc099a7132c4204cd18072020a667c549099624ca666c5550aa6039c070c0e1028131b62aa8553007200ec0a2458b872a0e645a2457d8bae177c2be858b0b3218b46364ccb8b0a33262d88090998f138c5784cc5812216b42d8857d0b0a16643148c6d98da017a661c69b0c513226028805315a92c8e5538c89164533060bc81b2997f2c1465ec44b19770bcc1934cb980d232de1158ae6996b321c54e4cb38292) (ReplayFast.packedGroup 6 0x2d0a078c2ed05ee03c41904c4d8ae22bca2c5c58b169e0e445aa4b338b5a0242588cc51150205e455a4ae18a8e0e4c1cb8caa95872c442298b04957332b45a94a638896298a55bc4a112452ad664581b2840f2ba41038ab69563040458a46958d661a542824aaf8302087a4f6c2bb13d9230e2a3854911860afc47d4aa9815a034a54bc04d038200a402d45d5824e1752536caf9040e2b0a529c025004e28d46848a5294c70cc419149f1809a298c32e85df0362003400189f094c701342d085bf195129461cd8c72949f32740da49ed8a8e152415c88b493cb013406a49e38ae22be236bc39301211af657e826b14d51a8665285c48c5f348c48046238026024464a857e8bd319742f446098c122a52103c181040d18261478af88beb1a6c31145e18c2218ba2a2c043041a0e7e0c081a0851716bc048427595ce0a3c57e425f81e60b52103c549040e07a2090cd0502d1038e2ce85a8819f01a40ee405580aa033c01e858104be0a2c071839f0c12278c14285e104ea151469f812103922b222a2c0cf007a097c2c0828b073e182402a89e3050a178413a852f0a4606ac35e848b0a8a1a7c35086b30d4617d430b89e505a2152415c89068d7b06b40e9c1d30b261a9213ac52303a2071457081ad155209d434f8b330d660b3c2fa89e48bc311b4090c58101c600f4067805505160e7c304852303d6320402685550aa6151c28c850f0a92048462e8d3f0166051c10685e105060ad460282331a0207146598ae702f21b5a2f0c28b01c6033c01e858104be0e7c2aa85470a9204842a98c5d0166051c10680a700aa278c14286090a4606b434f86b30bea2794352868f0bc207ac6408269009a06ac13a81d3013a1af45318a9b154201a40ab82b901a234e40f046bd835a1a7435f86bd0a460b3c6998aeb180a31540a580d100d20e6c65149e58a92240468e8876873f32042aa85190a1e15446438c9b073d06b629181ac81c70a2c2c080e3190e2792071c25f13d216046408a65051600f413480cf009a155428c850f0aa2182454b852f0136052c0718283035608a410e82171a1208d452880270152151406886a50b6e1a3c35585e10b32074c245805c81c715542a880e28a13089410b428b84be160401e80cf00aa27b42848a6d13c60a145278d1b156227a464085190a1e15241418ab91a5a088c55a81d1046e06b448088770d3e0a2c3598ce694db1604640825f13da346c067803d0a8e146428785490242321c55b816f149e0a0c55c8d2d1462088c55a4a4f844a09d455a81c5155d14262c086090a8e152409080cf02de259449b8509115d27b62c089ed1a3206824f6c5470a920054092439f850608a4111821a84bf27b429180cf039e072c2c0803d00aa15240d686a10d46185c1cf825f13c60a144338877145b0ae4168439f819e073c4f68523035a1a8435186170396062c2c08c81007a01540ae839f190e279468d8a2d03260b5443b8d1705be2b9a516c5810316321c4f2854900aa033c01e8c81073e200c40a8509050a206a4f6c0cf031616043048c87115e064c42289e58aaa154449dc21f04420872473c4fd0aed0e7e28c850f04fe08941cf4609915e00f42c0805513c60a14067854912ca24dc284c2b913c9097e0678193039e072c0c5803d0b0201544f182850a5232042aa85190a1e15442a481ad0a121a84126825f0d46240440a861705a20ad4141822913da08746848a548a13033c0e78529007a160402a89e3035a1a8435186630c2e1a7435f86bd0d4a1a3c319869f0d6618242fa852f0332064c0c681cb03160a140268c8104d214242a385190a2a143c2a8854904c6239c04d893b05a20ad40a682b91a5a0a0c49186ed125e110c180890713da28b404885b10d3616ec1148a690152343a516c4010ae60e3c1cc834093db15442aa89ec9277151c2a486f912aa240414b829303be05342f1893b0d5a16bc2e9809102da10041ce840a91cf1604640803d04d2152453182d501521be4480829711ce34ea4f6c1d713cf088c10b49e5849a023414981cb1899278e640827b0209239e0ac815718aa0a4c372c6c10dc71acc30445818b02293407d8a848b032a140808581150615542a980bd02822a1401e82850dc609dc16b8a7d0dca088c01e8a85050a033c53f8d29038203ac4fd46e58b020b02371c5490e621d843a886d9849a0ae46924581817a29ec050803d150a0a1413480cf0a8e03bc0818a610b0227ec02786d9004e07142db8a7f0d5609d42cc85d1150e0174167895512ca05b4329c52f07f6180216bc20f19b10b061128a8281e734d430b40f186622a2201ec2d7007a0afc2aa82c102ba154c07880f3028229343a08855018a2372079c54f0aaa00f46918d2b056a0b040ae82e901e20b5c06782bf044603cc52989e310aa34fc47b824d04c629442fe81c30c3e1aa40d640f3819e00f416b82c10ca60afc42a852901e5194e15f815d0ca6153c2aa8d231a560ad40ae8d3f05d1194e640854f0aaa348c69582b505d2299442a8193048a202a2a1c5430c0f153434f86b30d6117560b48c650ba9164e34785e0858300f416b82bf007a348c69585470a92239c160816f024223ac1fd840715210b060788a7b13ce293c64080f314c5048e00a8039028e048a079c0a9007a0b5c16086e50dc6033c06885bd10aa23dc342824d0a5e))) (q (ReplayFast.packedGroup 6 0x13419a832485db345408940ef80b2019c02685471966081c0778b31165605546148b2d044e2cd404885af0b621ab434d86370b76332c00783d301a629ba103c547071a0e2455c40ef9966089c6698cbd0a8e30a40338153009a02442d786ad0c6e01640778cc706aa054c03380590b5e1ab42e183d31a0d03be0338153009a02442d786ad0b860164176800f00220cac0898447051e2ad40f08a6d038215c410380ef14ed0d561aa8cf4998f331c5364ccf809a02442d686ab0b32017c0018ab499970d5464b4cc78ae208845794cbd95ba15c45714cb380ce01341c58335044e32f45988155196532f611383350716019c0268153196702442d8869b0c520c9618f8321064a0bb41798c7319ca2d5264bc22115d5323e026805d000b00141904c838896333a316c33507160134119822d15d62b3c57e8179038a18b419082ed05e631cc596462d8c5a19742ef8d1f036531ce2a3836098df138c5824c6589c62bf25a1ccc715cd05f62e185e30c6e05f253ac33b075927a6167890093c3078c26c435f99b629d20f1c04d088e2ad40e281c9158507860a9806706bd05f6147815300ce0f7c64584a106a2078c0f08363097e00340ba817d02f607ac2b7810d024e01cc60889e113d2010c044467f8cfe1acc36085729553013456a83d51552299a06ac04d0d7a0354535490780ce054c02680910b621a6c3148aef158a2d0c57683d5120d2d0e0268cbc80b3161402c4b2387122d72536c5ad0d56166457c822915c62a5c5364a29838a278e13589f0920f0d7c534459d845a2bb22c2c547080d0d7e056826b190501662a3859d06be01646148b4b1686278c2c28b31120e31bc0a48b22920f2d7c514839900ce01340bc82250896241c55a458593c6019c0a9858493c7027c5ab458596be278c2a38c290b0a2d7c5a58399009a02442d8869b0c52088c5af8b4b0732013456e844b06492d0e2ce835f16be151c02c8c2916960e640338af304522b742258c6504562cc40a98b4298cb0d7c579809d04422c325a1c22915ba16142a38c29169608846398907838a2c322c2c54718522d2c19a8b5680b316741af8b5f00ce2d4c2c2809d161a0894598822115e612841478223013a2c341108af316be2b740bc81e30bca1a6c2ed84cf009a15246608059120d2ca656e8b5f0a2a143c2a48b4b08d62b4e22589328b0b16741af8b5f16a60e545698b3104562bcc2508585145308bc56e45858b3a0d7c5af822b15e6019c0838549044a2c340e2858514521eea569c59d06be2d7c1ca8067009a054c04885af0d5a170c2f1863715a608a46478af295a716741af8b5f072a019c0a9804d012216bc35685e315ba2b4c57984a1051e05e40f14ad386be16745af822113c72c342718b568c83127c608435f8b3a332c4f1835f166a19041178a6395fa138c59746418446278a1afc15500ce088c68b857114a2013404885b10d3618a42d686ab0c82151c6148b4f06be2d724f1cccb0b3a31944f1809d013e2cbc1128b0a93c7167466589e318ca2cd42a3836105ee0bb46148a5102aa019c02680910b621a6c3148a63044a2d0c569844b1a01298e2ce8b35009a32e45678a63165131962a3836105ee0bb46148a5102aa019c0268c650122027c2b88b5c98cb15c42d8869b0c5229440268c65169d2d0e59a8ad5167a2c121afc04d066a151c1fd8321075a0bb41b1835e93c7278c5a18229045e2baa5a1c59d13c62cd46658a5102aa019c2a38b43045608841b08cb9159e2bf417b844b013a07146948b28966b037c59a4b439966332c2a3836105da2d0a4f1cccb0a8e0d8417689e3045232cc5a1cc9715e1278e4f182211686345e04e809f16152d0e2ce8547199630a41b082f714a20554033804d012216b435585990ae201345718b4f16262d0c0e2802b0662017a4f1c59d13c53426012807899970f742ce8a5102aa019c5aa8d1715de348c596822f044a34246654d2387ba167459d4d178b3a0f745aa822b0ae22cb2684c09d1a2d332e56b8b07167b07142c24b3b8ae22d522cec5471676332c614836116960bdc59e802b06622d5c033804d013e0e2c113823104662c3456e8b31038a054c2ce4ccb96762d4c033804d16ae027c1c48227046208cc1168b0d15ba2cc457981c502f2054c68c4ad3809a0e5c6658ad2960302740498a3a95a7013431485db06460cc45698b0102f207140d94b3b8462089c1ee815500ce151c6848d2318520d8417682f71a3e2cea2cec59d01212cee0aa80671a4a2b6c5858b491676071404e83971a530cc46394d2582aa019c026809f071a325c56a8b0502f2071455a4d23809a2d445838ad7013e0e340bc81c51a33347c55a4d09845a0f746844d17844a2c1a68ac00f0641342668883dd0a8e34241b082ed192e343e1168af0992f019c04f8335192d34261168aee8b3b16c42ce805e9a0f29e459a80ad051e044a682caeb13c62bca67ac57116a5323e14784a107ba0f7c64581e103c60d444f7856f191d339e53b83dd14e533665af83dd18e1334e5a785711695331634d85bb195931c62a38c709973151c5958b3118520f745964cb39a220f745794cad809a034a655c0551953334c54a435589420d5264ec31f1937143c28b83d6992b16743214c8f82fa05ec25f8c1099170a3c007801102260d340f14c73809a3312632c3210662) (q (ReplayFast.packedGroup 6 0x1af40e28a4b198201a40bc85df03c619742d085bf0f1e0bb6121838905d91af612186bd14d62b0c0e489f093c7278c5384a4b93c629a24f0c00515062a345458a7f013a07144f083d514c2055c4f149e1800a08b4540817900d62a0c04e805915222b844f04a41846229046408a770486295c1168a4b160e28a656b8a2914e529de002854714b7101c02c4a578136027465a8b0094970bcc1c8806b0a8e152409280a71902013404885ad0b5e16c435586ad0d3616642bf85bb0bb6295452580d314cd292e2a38549024a02cc0538c81009a05e4009802714ae292c0e2826b190929562a38549024a02cc5738a5519d22b12520c005151a08c412180051506151c203800514fe07141168a8102f20e44035809d009a016468c42ed840e2b6c52d8ce91615090e00280550a8e15241138243150e2cd4092801d05da12844e5c36116590bb664b8243844600142a3854904860bb461485dd86c22a2c00e812485db090c113800500aa0bb411085dd12f2272c25083cd1689272e6408aef14d2055c4834979879a2d3a2eec2210a8e152409280a71902001402a804d00b20e5c4838d1115ae29cc0bc826b036f03442de86850bba13240db49078a8e152409280a71902001402a804d00d60e542508ac514d209ac06885bd0d0a16cc048809b01262a6c6438a36872f001402c85470a9204940538c81009a2be45af863700d229442de86850b660e5c04842ed8442230a121c547080e143c113831f0a2e090c17643978136024c1cb48c3800a32aa3c7c5f114e518de0268a790be22b8a316c15714f229cc304c4a114d117c613580d08b3b320464e43979556321c524435f95f2112c56242ed800a2a542b88a90848732041eb4207800a026c049809f154a29046438a8e81ab18942cc405982ae056c53b8c8115210016002809d013e2c2c1128005013e016406a40ef959e2cd42a385150a1e11ac595844b139503565978b5d0ae22d2a02cc005013e02741138b0a800b016407780d5000a081c06f822f03d233ec0e28242840f08cc002c20705da035400280590a8e14642878549165e08c41478adb072e2d246148b5107260d7c66d826b050622d21cbc0d5000a0e5c5a5435393da230a176c2ed040d0c9616788c284eb151c55c420781aa29440028b4a83d332c458940d581de016410380d503d2037c11782750487151c26587e883d308cc06ac005165e03540f4800500b20a3c2a485471246132c5ae40d581aa08a40028af083d308c406ac00506a6081c033804d01aa02442d685af0d561ab42cc85c30b3a07a45978059000a151c2a4828f124633c41218cfd15c5090e002835300ce01641478113000201340e2805a83d30014597859d000a0d4c033804d01aa02442d8869b0b7607a45718aa90c1107a62ce800506a6019c02680d5040e01640e2824303d2133c1928b4e8487167406a805915f234441a28907156d07a604885ad0d5617c42a48a4f156a09a40b889ed03d207ac121459d800a035402c859c8c1315c456e459d8a1e145418f846b0a8e2b6c6598b5c86a7054c59740d585da081c00280590a8e152456d80d5165d0bb60028d0e840f00140778b0a800b00141c58585040d03560e28cd2801b151c6574005801a035406f84e3000909d60e28d00800b0014077800d01aa037c6378067020e013413a809102aa1e3c1ea8b0c84eb16bc3568637196e151c6148b0700b2019c2508353074625e206ac0d509c6003413a822900ce013402c800501aa341c0a980910b5e1ab431b85e30b8616b43558599020e0bb213ac00d01aa341c06a84e3001a001406a827515c60c961e981e114f10bb66388af90c12322c67a83a3069d09d62718b4e81ab03bc006800500b2019c0268afd160a2c4c66581530452024456485b10d3616ec13a83d501a900361198231000a00340a98151198e2cac1ea8a6e801b00140778067001a2b3c11682ed15d50036033804d000a0c9404885af0d5a18dc2f185c30b5a1aac2cc80ef00b2151c26c859d051e33d4089800f001a0e8c0f1834f19f11676002832509b208b42ce8d2308a60cfc57b432581de019c57e8153045a08c45738ac905db05e44f0400581de01642a385150a1e0c7c00282ed045e037c23584e319662b22176c0ef000a016417682291996345400282ed045201640778ce485db03bc0028067009a0bb4048815318ca2cd2176c5b10d3618a419242758ae22c32002c23301de08c400281530c59001619a8067009a345c04885ad0b5e16c435586ad0d3616642e185e30c5209d467a828f159e0714002805e84eb019c02680ef012216c434d86290b5e1ab42e181d700b209d41764d179a2e0cd41168d2380ce2b140e28d1f199d345e077822d15cd34560a98d0699cb332c19a8067009a02442d685af0d561ab42cc85c30bc6339467a828f1a0f138c59a4cf580b2019c02681130002003402f823903b9332e2a3854904ea332c5894ce595ce138c57c4b4396862be2669c28f0f6903be11180ee9697151c2038b56956f15c42a3854916962bcc5af8c29051e2adc5a94ccb8996248a663c15302aa2cc2077c22501dd293e527809081df03bc6638b2e997b2cd465e8ace998f1614077822716ba15c45ab4cb3889632ca65ec5470a2a143c18f844b08d632ce26589ca94db189c1aac6ad0c6d03be2c280ee864b) (ReplayFast.packedGroup 6 0x59451740e195ce28dc54d8af315e20d9c16784091281023e0a98067000a281450e8a07141601440528389051e05e404885af0d5a170c2f181dd03d607bc0f689f51402010c047813f13ee020c05581270219023e1478547080e023a06fc0fd1629035e250862e816315245218aa716ae04ac1b38746811f00142a38549183e287c50e89fd08122472037c5470a9222ec45a8349116101660028a270ae2287a006c2210a2a143c2a4800d044e029c0a98151198e2cb45678aeb166a29bc1ea84a108d62cac077844b021624ca006cc51000a151c0068227014e0164047806f141e2cb459a84a1162a03f42038005141e0c7c2a38cb900c600ec01c8c6d04ee1de2037c5190a1e0a0c2a4828f00de2b5c5398b5500a205e4056826b036e22ea037c28f0a32143c14185470a9201bc05889230b4212841358ae2816301bc2a3840707ba339c1358adc80df0a3c2a385490dc222d445d834b0b4212841a680ad15c605e40f080d70b7a16ec342869b0b0e179c2e2801303ba0434011806f03d6049c0418a48811f00342c28c9a80b3089c05385190a1e00341418aeb15de2b145348af904d601641e68c4c80b32be44f585470a2a143c2a48aed08d60d7c45c88e511e6015614683df0ade127c24a8c10801b003411380a700aa039c0068227014e01641ea831f00aa151c0478b2d154232e459a84a1199a06a43bc812b1479023e1ea831f014e314404780b10ae209d2058c28f07aa151c2a4839509421bac49183dd02fa2a9c35685af012202540d48a42811f0a3c1ea831f0a8e15245558cd9199a06a43a5812b1491016602a80e70a1e145423580550aaa154c2a48059165a2b3c5958b35197a112c2508933021203843c440598a1e1454235828f00b22b5c5a28c8316a901662a38407051e0164250857116510166287851508d62d3c5af83dd00b2023a053cca90b01023e2a38549051e15c44908ae308922d8a02ccc6b091d015600285470a2a143c2a48a05141e2864513828f0942248c60f83d508d62b4c50b400d800a281c0738aef044e2be41ca8ac500a200145038c51153600340488095035228da006caf9072a2b1402885b10d3618a468283d515da0bcc1af8326801310242024005801208bc2a3854900aa06d40048005001a08ac540400d801a00145418a7f038a151c02a8c2915160d14053808f0116002402680f101be3384660857d066a2a3a02ac0090456151c2a48059024a005400d8c81001a0024002805501e2037c2ce80b1190e326401a81a1146102c6053800500aa135c25081a4814f0024103822f014e151c2a481b5014e00342a38c29001200140268a7f15162a0c0e280b101be0e64225822b1621029e004822f0012029c121822514ad090e04e8009000a0b02053c0a70012001402a80f1099a037a078c2330011029e004822b014e01a40358aee814f001402a800d0012016411582330b3a037c02680910b5a1aac2cc8a5509422cf456b4059801208ac11988c2801b0894004c0050a8e15240048a87024a00744e58005001201540068acf04522bac2508231166900360358005001234cc54385470a9204940598a591922049c1218a571a162bf4674859b0d5a169c006814b15422cbc6438a3d06ce01da006c24300122bf40028d33150e151c2a481250166296452b8ce90b321aac2db80a71959002612180050a8e016400482290462296c2a38c29000a15242ee85470a9206d4002804d1506314454a809d073202442d8869b0c5203c4639400994ee090c2a3805918520d140028009001a2a2c56a809d190207144f14009848601642a38549001206d609280d3803a0d82004c0b1068a00140268a95150629fc6708399013a071463982f715120cc4667857d001206ca058c54718520014026822d18e6007417b8c5d15122a0c5458a7f150200ac198809d038a017c2cc86ab0bae348202cc00500aa034c02c82291186320431680d300b208a446185470a920494053824314ae3204176804d036a2d145398aef00d202c40488a51079a2d4a0dac0d300b208a446185470a920494053824314ae3204026806b036a02442c58393072a0f345af41b5800a015411485be816333142d8405985da034c1218059190202c40ab8a6b18ee29e2058c24301a60bb402c8a57190202c4514800c8163034c12182ed00b2320428c850f050602c40da8395164506d668d81eb00d6151c2a48125014e32440938a571902013404885ad0b621aac34d85a50b3216ec31b8397036a294c03a8a3500b6083450941b580d6013404885b10d36176c2d686ab0b4a07ac0028055038a31fc26489ed156a06d41a4800302e609ac03c8a65041a28aa1cbc04d14d617c456440b1920e25e41cb4059800a2a544618a83151a2a2c53f806b072a02c40ab805907aa2982058c1c5013a001402a804d012216b435585990162298413584c9149d02c60e2809d000a177c0588ce91499177e002804d152e016c53e80230056060401082f5151116fe2d8869b0b7632b42d0c60914f116765838ae709422c4a176c547080e034c121859d000a078e54a8c751505034e1188a77048629044f08c8114ae151c2a48125016608b4053804d03c62b145338ad700d2034c2db85bd0d561a142cc85b305da02420f1c4d90a8e090c52089e11902295c2a48125016608b4053804d088e)))) (q (q (ReplayFast.packedGroup 6 0x14a413242638a52098a133c52904cd0f2629383c8878f149c1e343c58a4e0f12130c52904c10f0e29383c28863149421844338a4a10ca2cec6a30d2d162e35186788b131a8c31845878d46180a2c2c6a30cd90d4e35983528b071acc31d457f8d6617aa2b7c6b30b910a9634d82a48a9b1aac59945058c3e187226bc61f0c19133630f85fc892b187c2f7444b8c3e173a224c6670cc9111633386588887199c32644418cce18fa21fc6670c6910f633385cc880f1a3c34143f18d1e19ea1f7c68f0c790fb6347863287d71a3c33742df8d7e0b7a1f4c6bf0cf90f7e35f867487ab184432f42a38d5a0a8a1ccc6ad0c410e5e35d854c86bf1ae42a643538d6215321a6c6b70a990c9635a854c85db1a6428242df8d261412009c58900250b062c38012854b160c00942a38afe004a02dc09b009a016a053c149014d0a862948d1c851b14ac21f427b8a920a8a13bc54707d509d62a383ec84d7151c1f742438a8e0fa2103c52b087907a6295844483c714ac22041e18a56110a0eec549054906de2a482a0834b151c1f8400d868a0032002c0051a0504fe0028a26824b001450e4123800a2862090c0051415042e0028a0681fb001450240f1800a27f2077c00513f103ae00289f681cf00144fa40df800a27ea06bc005141d03460028a22816313042b5405b8242016a053c067015604a408640918af615aa047c5f900df1a3c2f64059898a085a02ac65d0c1d0036112800980aa2c6c004805516290026004800d00de03fc02c406f80aa023c037800880ab0034004800500aa03f450c8a0f00b301ac6488137024e321c6408005141627e468689f513ee013c0ab802d00b201d42d386ad0b5e03bc50e4059800a07ac0f78d1b140d01560028055001a00240818c81000a282c67789f913fa055c167827b13ee02a40028c8113f2013c2ea8c9080ab040c507403d81520342006c2230012003464085190a1e0a0c00280590a8e15240928015190e041c01e8c8100aa018c047c0051419015616f80fd06a600142a98551140a28644fc826b06920e0c02a400d8012320428c850f05060034037c063007615542a985470a92048a02ac06f117d0036083803d000a28641138a27094208845034009801a00241148231014d00360068b15001a023c02a405981be283a006c05900aa002428c850f0162003407e80e704fe08c40488b26801b0154058800d01e102c60068009046200145058111144d024606b8b1a80b3002402a80050452281c07e8ae880ab0154004800d0462016202ac54f0aaa003417480090452152402a8b0715462bbc167828f120208c42658b5480ab0024006854f0aaa0ba402a822901222d0c14780630aa6151c2a88549007600e4636803f04ee0e143a5875106921d1a048c231001101561148005141608c4085400d844600260068009150a001407e89fa801b0024546800d150615542a782e914f601540f18a8714fe160428c850f01220e441a58a8b01d60c92048c0a1029a014403580910b621a6c3148a8f09d21364549844708a632ec5454055801a00245438a7f150629ec0508a8d00d605340288a9115c202442d686ab0ba20b3c5488a7b01422a3c204816c801301545588008811f001407e8a0e801301540068009165901665318b3480132b3c2c28aa10292019c57e80a100a22cc41c980910b661a1432d83dd00122cba02ac08f001a015402c80b1163e0034047813f00a902c60588afa80df0ae403740d78a920a3c06b405980b22c9a09fc059027e02c20bec3df182104fe07e8111800a31ea058c00501fa282a02cc005191901560478055167616145a94055801a023c0888585001a023c02a81a900b101562a7855505d2154c0a1805900aa2aac2b88aa680ab151c2a482cf027e02c44f78a4302561d643a280550ec104fe2a38b5f14920f7409587588223153c2aa82e9000a282c5648a9d03d22c4c0588b0d022200e4002806314150446028815300ce28ec04a80910b621a6c31481e114d60f5465f40b18a32143c058410b800a15245138a0713fa128414789e8811f08b40068005011e286408580fd1635042e577828f160e15542a3854f05d22a8c16784070a8e152447d8b5307f623f2078c5550a9e03f417240eb87aa0a0a070c5b3012102c61ee80f106a603ac141408f801a023c05880e101fa2b32070c0b1158a0a3c0068ac90aaa151c2a7854905d22a6416788fb07ba101c56e40b1801a023c2a380b1080e0382077c38919ed0386028815301c203bc147817902162d5c1c48067161a029404885af0d5a170c2f181dd03d6334409f812714ba02ac08640ef82162bca070c5550aa6151c2a8854904360e0c070828f022203bc5858b5703de0f7440841119486042e1ee80fd01e3155428c850f0a9e09f4172835281df151c2a48367101e24340f783dd161903862a385190a1e152451b8af315e20f741b3890d057e03f413e88d28163003404785550a8e153c17480b1080e01440a9806701c20a3c0bc80f10b5e1ab42e185e303ba07ac66880ef024e044408680ad19cd03c60788b0b154a2d5c05086d681e30e2404880a501462a72077cccd19a103862a38ae715362bcc57882cf07ba10244a940b18a9e155400682e90aa6151c2a883830286101c2aa85510436151c2a480e1051e02c41ee874b121a247447d881100e6) (q (ReplayFast.packedGroup 6 0x464574c25504f50b7e2a082df0d39001e3158cc308ae33240038cfe865f0cbc5be4ae7882e12bc2194ae3883e0a3255bcab716e110fe21f86a695c3124c248841f03c12b7661981ac95b714bc2b94ad7898a02041c34ad5857231521a7c2f3069d035634f8011988e0982001c0110006035255ac2ad15692b4e015805d061e0e642cd4acf898615aa564c23f05a917e62fc82608b87170c2bb4ac5899e15ca2e1c5c30d8d2b0e1688ab98a0a1b2255bc1bf16e52476159891c956b0fd408c81409563311c1314aab815227aa554c2a905d12a9e1fa856a954b193c6974aa3898607a2543c41f08d11ab654386ac9543167c3158335191d15f62be81b2953b095454dc2ab04f52a661fa814686b30bdc1ac4a97855a3062089c3dd022517760a880ad0252177254ac34d080e128a549c4070cad24861548920952314c42a04a8f897e0dc2546c53f0a412a2e20b84309513036c29f8978946f13ec27e8a3692f30ee412188f307ad19fe25683fb12f213fc27d867f094525e61fd84ad12f22a0a543c4b508fe0c2c40840418ace15940a181410082021a542c34d07de0dd2472c4b50996105c47284a295070fec1f045bf8b7e1682540c4c90832128a53fc2b3098a020410d4a7d85760b4a529c52914a529ee5dc8bc509422f3253cc4c9179929ce1298a7294ef0e8c2754a7593e21032539c2bf0a9d0bb61768a7188860f0a537c3f7070529ae25c864c94d312e41a94a6786a61a7c0d64a658a66298e291864c94c3098c26686a9187d1a0e05e868294bb14bc5254a5b895a292a2fcc3eb0bf12966125826294af02f40a24a558a460afc6024a5398460a82528c69f188e0a82527c5331497148c5254a4d882e10ca525c6071493121c2a046838a460d7c19284430d05290e1a484a2948312042194a3d86920f8251dc3b1078928de1e282630c9f13343274a35869a1644275468d8d1a0d32518c34d07d610c2517c41f0a4128ae32f84a484df14cc1374a2998761b0a513c4b706bd1f7e26687de84df09bc61f85958b2a1aa2511c6a717f9287e1268c40943b0fec1f14a19877209aa2d3c02500ba038c2d34a1782de0b9a509c59d0d85283e2c8834c8d271a4c19248b991720f0a2a1c5230a851f7e35485408fab1f7c3ea83090f9507f62948c4706a607f41334a0d8966134c631454f896607643578cf3052106262ab854f030f061c0c48520941701a42da4a0787e619d2502c5350ae928061d883e2886b105c21a49fd8c0e2ff24fdc23b183527e627689f78b221a92317c62f064127d6012836700ed27c6224835e93df027c1c489ea93db185416949eb809e31e24f4c04b0041278e0ba81f3019d02260f084c1098602224f0c4a513970ad40eb81b692f311143638657080e132c251894189f215ca499cc390c2d24861638255036d24761fb8081028d1e8e3d187a7090222a23d1c48708fa1e8a483c4490d8d2406265857491f7149c1a648f385fa0caa472c4310b0a1a02469c8b907910c76294834c862f0c5c00c831c91870d342c884f2917f01141bb82f7063122ee12584cd04c122e6221835e916b0fec20648b18a460d4a408c6470cd610c427f83c28d6b12b435a429585720a52407c4b706491e3e08c8144894f12cc35783e9094d1bae06d86e18a7e0f5a36bc53f04fd1afe12582bb04dd1af61a6840709510be628d828d040e012c17c83188d77182c61c8d2e8d7314fc06d827e8d6f0fe413b46b58996129a359c2b504f51aae1fa86aa8d6310f41af46ad8cc2102a355c11904ed1a8e21180208d430fec1f2469b88861a9c61f469987621a5e32a86938c920f12347c52f187d1a1634f8c3e81630fcc29580b08cc7198433186470d0734d41e284fb187d19f62118421004119ee1e18301070d19e608c8675877209da337c2ab0ad519b607982d28ccf08ec1004665818a04ca32fc40706991976357824d19e60a5a32dc3ef0cad196612682968c9b181c61f463f8c76195231ec60b0c7734d461f43e787620f9a31bc0150341174e2b3856906f905a61f9826a80eb05a42e980748c6701140424323808e069a06ac32301aa017a01ec02d009e0254319803d0c6b18142d24633825e01d2318c52b034d0b3e16785b500aa0b12317c0d500b900e601c80848c5b02dc08e4629898a0e12310c0750ba605aa30fc03f00c5117e04c803106de01e222dc45b08be148230ec2fb063118461d883e08c1f009419d836f00ba183607180768c131814649460385de0c822fec04b0631174e67185d28be3093414845ef86de01da2f6c4570581084e10982110ad517ae67986ae8bcf0bd418c45e38a9a324a2efcc2f0341177667f86a1021d176e1778322843305440568cfe842b08642b382148baf12d41a945d588ae33fa2e7c2f5063517361cb850505a50bee17d82f90a41172662f85728b8b0d7c2e1c449081516fe220835e8b7b0ec418383c28b7714fc14145b780a22ad22bec0530af916ce17e84508b63027c53a45af8a9230b201ec14b007916b60a58cac8b4f0194684405f809a017a02ec04d00b901860268060886b149421a410d80ce04320d8c051036101e6032807883bf01a40ef410f80ce043a089c06702250c8e029832280eb019403a435180d60d42190c05306410c9e0298326836701440d9434f80d60d3a03bc06500ed16861d28bf884cb) (ReplayFast.packedGroup 6 0x26d26b9c3c7136935c60d481049adf09740db4d1d8a5634726b6c3a509d51e7624284870f3935ae242887e9ad3121443e4d67897e22226b2c25d04f5358e156825d004204542d74a05940a271212ec25b04ba00824f7c06b13dd31062948c409ac30d841c24d5f84760b426aec1d703b9356e6908529134e35661d285c49aaf31141314d5589962b6a6a9c34915052a3e295854904b6108c2904a058a52267441d8a8f12f919fe1a4867e93c3106426989e11409354625684b9106534862568d209a9f353c25884b31051353e42284bf134d353627d82b5094a0f8c67cc1d719f1209e25688269a9712e44054d4998be2b6a6a3c53f04f92a3e1a6834907de0e8c5474d45958615d26a1c19304c135064fc81ac983302f460c4405880a06b269fc52b09822a5a69dcc8f05762b0a685c46d09d92a0e3578651069a101c1fd86a11506041c27f84fb0952337c0eb8d0a9a73132c25184f90ae934ce23e8d0499d303146744a57818a2f8a037c529064a0d3461c806f04ca080c0368a569a6315cc26f840a94cf12145334d2d83262cd265ec533197934ae29584c10af62a5a694c3531a4b185416a4d2382ca345409a4ae9856a2ba2690c4b9108934762a4802104b62c9a606c1f704cd00462978010904f12dc25c8826907b12e425a883c802306b4606869f0a02004268dc44509760d7a68cc3fb19bd345e0b2840c9a2b14a43584d11906a2d8c4744d0f833606643cd4d0d845206da61dc5231875342e15a81dc98c705946314d09817a296261dccbd064a13f461d4c5582ca29f2359cc55020e1aca45dc5291175341e15d8c1a9503134c5408c351409339e29483528b1f163c2a04c25846a339a538ca81186a340a338ca710ce12a2e6128a8a99f7133467d4d058a5e150a54bc549152d340e26985350ae534061d888b88d0b092c34a868499fb30e467dc4fd04c131ee0b28c7a99f3041c0ee4cf78a0e142c2324cf587be1a72400c4af09662002351c1e9051a0c543514cf18a5e32f2677cac3191d28be29f8a2e9173149c45c40d581aa2ff2674c527064a30e43248c8304c9339e0ae82d488e314c42384b6383362cd612582608b0b0c34258852706be0c945b184410b0a0dcc0f98b34969f0fd41568b4e95e32bc41cb47fd896612c43fe48bb91760e5a672c2a904aa0b1c13d4ce1818a321266dc1650b99336615d85cc99a708d410b4c85946e321243ac4d310e931ee15d8c7a999f0d7c61182630886140c1e34ccd896212bc4d04ccb833e0082663c18b04c133161e0811b04ed3306036821e88e311c42a04cbf818a2dc65b883c6997b14a43264cbb818a1a4a65cc2fd06b5035612580d4996f01fc10d4a95882e12bc54a4cb5883e32ce29d85208cdf15243374cb18492320231dc60b0a5e18ea657c5230a4a22a2656c16519570aec3364ca995c207a264ec0bd1a5d326e0838658980b12d46024c978cf606b2649c3a9091213aa12fc25f187d323e29b82bb0ae919ee1fb869f0c8e19ea16fc4190a620b7a621cc430be1287e2948a1e98a734bc62981ac991b0bfc17b820698e3223463888908c7f14bc31f8c6a968711cc5628b430d85322e6228574990f12142a0411f816e047a642cc3f16e71a7c623864716e5320e28183c4990303540d64c7b8bee296263cca5911ed31de0b2813498eb041c15a859d04922a6a562c535158931c633f888e98df133c4dd4c6d9872099a635c3b1150531a6010825d18cb0ef429040dd81ba0ef405d4c6385aa03cc2a04c5798ae30fa62ec2b912612df62568b7c8cdb19b45fe4c51862a067c0f04c4d8c1630ee61c8262985f148c2938892985b133c5024c1f862a0e1a60cc18b04cd301623e8a6698030ae4046465f8d6a12b432f4bf98d3e15025f2c52516c52f8e0b2813096fb0ea4461492989a624a25b1c4af16c52dce1e28b718a06098a5b1c4170d792d7e297864c96bb12d44ee4b578c5a0f5a5aac4b5095a229a4f8c16513e1188604a8620887f14d421f4aa1813e2a82520c4b514812cd62578b3480f300bc03c432f866e0cba33fc4cb0cfd044e0aa81128bdf02642f7460f8132183a2e0c02d0b812b5e1fb8ad6886b12bc21a4b53895a2a025a8c2bb189519e61fa8678969f046413b851f054d2d2e03380690cb12d261d2840a840330241004b4580d601a435a427d84aa09f2520c19914812d0e69a81ac967b006c00a81a6837b05fc0de457d89e627dc0d64003813a000c2be4b3b808e033259ac30d08692cce25684b7096a267a598c4b910592cae23f8b2a965f0cd457947cf88e6121c3e74b2d9656260424387cc9657122424287f48f930c3418587c8965326f418689a4964f148417d8427884e0082591c52f18d215ca58fc45306552c6e29d8464886312ec2184b1587ee051a589c13901092c461d883c2961b0ebc1e14b0b8ae6300461f45b782e616da0d8c5d903612c1e2c781ac93e327c4208450d8a1a141c1eb4a0b819e17a45054b05825e01d604a807496030d8c18c4afd82962bee0548cfe95f303cc0d64af784760b52579caf306760cf45f64af397c60cfc5f245c1825e025403b432f86660cba202c9f709d501e60fb807887ab10141ea85c0887f133c2264341887e0d02578c4cd04cd0b6616c83c295df1504629826295db315c0d645b7837e16da091c7df14b10036006812295d7))) (q (q (ReplayFast.packedGroup 6 0x224c1568119105e066c63888bb0e12237a58dc51d163533e64578b6311ed33be25e8525113a308c6884cbd91162d8c46c46858a661a12641ccfd064931c625e84af105919a6334843498d70aec2658cee98930954686827c80fb0fd408c82ad06ae01f2622c107028130ce46a8c350af116161a48584980713ec1f14a23899625061fd852706a6288c360894095d314941a986af0d8219441f48a9387f6105c26585791a9a15ca526c325188219246414a05847e2812511c3fb06a61abc360865107d215e441284a5056a33e2502c48109d927f61a9861515ed20f6256883c80df066c037496f988a2cd246ac417094923362948cdf09fa310203ec25d019601f40a245f98bf2293230cc61905a11ab61d486ac912324cc1314885883214e4264887b835e113a428c3e71526128a1b8c34906e119a632886688343081c02581a0909f300c61f46198b2218622bec487047e15f2426c4870f51208e2918b5e8f8308ec11c87c08ffb13b434486830d0d1e4611c84ec8e0f0c0457046e987761482373c4cb1a811a0e3898bff13c1192e11d868c8c0f19441f1449f860e0e846248b10881f1124348425b847e1e4211ec045028901c62658c8e808301c408c825b047a103c452888b074a22bc40288270cf2132c1fc804119ca215c16786c50b2213bc11c87a6808308f420788a5185e0102207c40f055a01c408c825b047a30bc1fa867907f2209c341849e85d71564175449f893e2242207c25b047a30bc41383530d8201c411e8607114508f612d80710232192c672867907f235843838529104e0a241a986c11ab608f4167c4cb0a6e15ca11ec6af07d20d4c360868911b21b9c40686e9074a132c20785790ae613bc0a684f9047a0b3c1a384a28e0f14a441389d711da14dc26585c88d0729d40ae86830281192e2948d610c96010612d8d4f00e219e41fc83530cc201045a48944808314ac156854907ea15ec2b5811907f2353c3fe8707074a103c0ae80408e0f236415d87068ffb0ab408c870984aa16ba383c9a709961c0e1a986c10af11a6e34484ee8c97358412d8d4f0a5225741a986c100e2275c08c82ad0cf20fe42658b510af22ba447646078cf20fe46aa45df8d4a0fc4227449f8996352223cc24b18810dce422825504f60ad42bb84fd04c2064c3fc42dd83261fa20f1c41f03c5064614286b882fb0d9c277407184b601c43fe847902fa064444588811126227416e88ae832301c412d847902fa1ff46178373032227f442841918ffa30bc24f819113fa212a0c8c3b1060e064458883490886288c42a449f8ffa27f4426437380e2096c23c87fd185e181c5fe884e82fb221c43e8853114a223c0be889480e311e412d807085bb0ec41a48191860e0e841e1837107de192a0bec307021b14cc1b94071855a0b740868529055a34fc6a7835f072e11042218449099a05f44bd88e90e021c0c41a8997060e0e8412588b907922a14205837107660ed4063807107260ffc13081910c4505f629486af17fe0d7c222882502fa31c443d898482fb14a44d388d9150614dc1fd824b02fa127c2b9410d855a0b7409385df02190dce34d8b10821b14a4144835f0882110c222882311da26744be87090e0e35d44e289d71afe092c1838537182e30441a483731ae6055420e841b005a030408685c70581208e294835f088632f446a88cd0b7a238216ec52905ba208c442896f14ce26b2442c823110922666198c3e910b14a46788d529047208c25f84b11059208e4c584b310450b7629489b511b60b744fe48839826280223cca0504b6220c6c08c2f08f121ee1a48c6a88f31ff412a854906be0d4c222869f10f611e444e487b855a209408385ae88f3221443d830708f222e46b188988ffb1ff46b388029b03221c43e88950bbe31c61838d009107220c4468891069231c2502c25b1ac228126bfc99d1aea271460389d6941b0a146bf4a059b0209541568a05141a08a46c185ae9b0b021c0a24d8384aa0a742ddc0db0b7528366a7852906be111412a8549054e06dc08382b5104a265c4bd8a0d060e28bc1d788b8940b353c4ce897d13ae0c1c5024d819a9e14a415689ad136a354e4df8d53131935fe49082291a8f0b1c6a34d7b8762301a6bcc4cb09d535de00b801f0631358e1d78a2f8a5628ba6b0c25b1a7d19361cb84cd04c213f43264d3f904e33c2412c3b11439177e2ef84b1096620922efc99b097e20e216ec989096226ca16cc31303c1096e695825b055a35e41fb84c11a7e0b641dc826b06ae307c2ef8d7703c20b7445f8142983f0fdc260807d183d347629b857485b31304156825b1af20e7c2ef81e11a560c4c1cf82c91aed096e69584c102320e7c16c8d63051a0ab4164825a873f0fdc260801900fa0c546b042d99af6358c1cf8313060211b408a8119092214ec68e83af05b235fc1e1864b0886164435381ad1a4222043d388a5115e132c6494d7f911a2244449888f09960fec59142d9862614ec08a8d1d075e0c0416c8d21117214a43f189b512ea20bc1d4823911850b66189853b022a34741d7830105b214a45af8b31895a2cc21cfc4c1055a078412dc39f0342096c0db4a0d8a52273c41a8a0d13990b6616c81ac9afb092c299826c9ac7108c2108d629af70b246954d798a3a16ba6bbc2ad04f6096c6b14237846e0b426bac9c50762) (ReplayFast.packedGroup 6 0x2006249880090f714dc15f8c608a7314e443d43df87be17ca657c2b717f60b445fcc1d719a52ef611a8cae976320445fc4011833200425b5c4c3051916566c1802088f70afc299847b16d616540d64b6b835e349255bcbb1156e2daa5d8cbb1038a07045d94bb19762072c5de404f809a013a5b2c24f04c5013e027805316c936c600f8017055a35ba6d7c3fb15b5354e6a982f7001136ae15f82530521300e2998a488d8b13040f444f7895a1b1420384a31a7213dc62f46c58d8a0d3427a857495730fec5ff8651180615ca53ecab914f911ce293835288df11cc6d587f508de1fda6d6c7f50f4e066c3cd49f78326065445447f193ee13ca239c48708fa11cc3f84dab890211dc4ed4323830a0c8a06fcc9101bd36a6012805c8257094c149402f825600bc03b4ac38986081a2f6cc2d047e2b0a138c39b071e102a136c27104da013c2f64da789a20ff42b94c43855209ac17b82c91ac91a1629486849427146c65e8c428a371094194846885ff146c13582ff06b509b6136827102ae33fa2bbca130aed2956267847314a936961f886c486830d042a04c7f814a0e3463f4caf882e0fac2038caf0865368e0258d5a9a6319843608d308fb312b425b87d8945314dc5148c4a9b4333344ee8d9f8976269a6cec2f1006e0b026cdc15915f505261c882f3064102ae0558149021d36466c886149b33027402f4d978dc618546a64d95856e349a6c9c0a505a909ee156827a9b231b8c6934d81818a2962692c25304d92fa60838cec86630cc45f449f793ee1502657c8d50316075c10b4c51890e08e425c8d4095430e2c55048d5895e235204bc4c518a101e604b807892d30fd44b44c0d898636021c0c529195d001e027800686ff0e042b2837e8c5f0cec015805c80032a8419a84570b5a003c000862e83fb30340fdc1fb03fa3492606c353064a185461c8c0d05a9234e29388d28f5f14941a9457d8afa1eba6c7c23f183536360628d2e912322446a64d8b895a12dc4d34d89848a087a6c3c3fb1895361615c8d449b0732f467745f7857217da6c0c423033a0a326bfc021022a3592374c53f0dd1322e15c8c8b054107fe0ec81fe806b048401a80e69aeb09346ae4d49832635226b9c1ed05a1359e0f685f09ac7075c2f84c658a7631926b0c2b9046d2a362a38a8c9abb0ae41494a8d997a17ba4b4c11712d117be1dc8a8c83df012c1034035845600d40f7810a806300c42f741a18a3a060c0d04637803618da6adc2f7004133e667c88049aa731cc00445f78bee0982617c529185d353e06d8c430daf08bc36b46bf8a6e1afa6a6c2b905a5352611b893305412d7e1ab837c92572d7c4954d3f897e0812699c24d0a9d34460c982a099fb254415c891a99f321a40ec88ae99df14fc6324cbd84ae32f216fc52305bd2ba61dc8ae8997b0964010484f8a5e213a62dc5730af214d449a82b912c52c2e2978b0a9257240c15f88c690eb21d443b4929925224aa62bc53f077a09642904c438a7e316a608c08114dd1976294865c96c70ae41484b5f85760ae445e46e585720a4437285789647255c1fd895c95d30fd41214a9385420ae462148b7849a092c45b4a8394a206b24b7c96f191d288e1fd849e92d30f0413b48c3896e230a4a0c4b7149520de1d483a512d11a3611f868c905711b45914809899630da400c53b08cd1c264d28349139919a63348c068d2f11fc44046558a7a119a31fc2bb05a10f8e1d8869707c5167630386ae8b2f2ae42ba44998576317c616406f87f2165a020c59d008201bc4e888370966208c4e9406f8082167403789dd00fb148c41e8b5e80df01bc2ce80410caa095403e8523104612cc400882b101220c41d8863f09321a1232ac06f0b3a01041568d11104612cc4158831076214bc1fd86548d8714ec2908427884a109a359c50307c5195661f869f0d3a34dc5ff86b307c5167603785858a4a3012250c52f18ad10d625e8d32810f12043f5406f80820ab403789d3107e26e44ee84b30a4e021c28f824904aa23c429b83530d8210d44e483b1150619044a0443591e2277435583f9059d021e037804113a626e44ee883f09660ab46888a23139101be037883b114a066c4eb8c7115d214941a683eb086a0c2c4be406f98e22ba429282ad010e01bc4028845082e195428f8255101a128441a83b10b3a1612250c4a11089195642282ad1a2220d41d883fb0d86041c41286550cae111420386c713c2210c2ce880d058e0a1429e8c488b3b092c29b859c8d87339413d880d056a092c29b8a131895161632a86810d862a4a250c41718e2046435583f9055a0b246ae8c3486e7132c252408795d231c429282ad010e01bc40e883507f60d4c35786c10ca22d44412880d020e1c22037c08715d231c42928397099a0dcc124825519f233bc29286af0ca2209408383b1072e133415684170b0a30441fb8a83128214dc250806f10ad0dce638852515d21abc3288397099a0d4c3608087055a32f445789cf16c60fec41288f7020e0dca65ecae918e2021c29286af069a0fac3288cfd020e209444e819b086a0c2c4bd458599de161465e40879a2201f61fa8119055a147c135807d06b600646c2808701ea050a688c11919fb0ab42d74cb3877610946594c71897a12bc4224c3589960b3c61a84a495d326fc63889b5055a33f457489ac99fb)) (q (ReplayFast.packedGroup 6 0x1b2c15d826f109e1284655815915fa13540b38ca2955f12b42c681868bbb0adc12985dd16a12a46256818694d3355c6254a6788ba0a02444c88b0ede244c4a28889133927962698b0a915f062c60048ab8f1614d464548a782523532451c2b90941226e4318ad510e11d763ae80c5129522260b2889090ff0f3c316867490ef1e140c389dd19c226da35bc1070d6d219e08e826a868312141a0444f8a6a113a42ac14b13c9200e1998b7e82d30d5c0b44373895a0dca0ffc4b303fd00be04a802e869f0e441a747af8716350a212c53b084900d664c80348f4b024c6d4451b8a76146a055c12901551cc656d8c5a85db149c176466b855a35fa326c2af1b1117e625785f88bdf12bc61945bf8a5219322c0c4ad186915b62568d388aaf0fcc5af44f18a8e17ba1eac3d515f510ce291852911390f860238c4e86470c345d842e387620d7c68084451bb20f820c3c2e31be2228c0c3887706461a9435386a90b221124282840b0f4a08fc278857105a10c8e6f88df685c7228c1d4887e853f0a7c02042e1920e345a14fc4c5152d061e45188af1ad6061c2a3889b0a5e0b820c3c187115e148c0d6869f053e29a4401429f915e37ec14f8731056215b40d6869f05c6226c1dc8ae906ae0fdc13b866b098a02041228aaf14fe087c11682290316067c40088a716aa104c21942e38a5e228c170c3fb1bf1061e457829f0e62228c4558a910d3a2ffc0c38dfb099e19e46d7889a830f219c3d28581030e22ac26c84cf09222f820c3c53f115e228c4558a910d3a2ffc2b6829f0e620ac42df85590aae0b8c1708dfb099e31446d788031136020448e8a7f15d20ee44b4821f030e0d5c66583228b7f22bc455829f0e6215b41fb82b109b2133c6288803098a15ac295848d16c1160645788ab08f621522b6ca6711110dfe29383070b7d0a7e1bf84cf115614ec53388891c02226c1dc83f3190e37fc33a8243115e15b42b8810706ae148c6b585410d3e34d46f6858110050976262829f196e09722c0c6e3024e16043d7852b083e148404b824904ba0a4c4334e0191460fec6ffc8a3115e14bc6fc4c879bf622ba533c4b7115e148c533437f915e148c1bf8889096e299e533887e86ff14bc6fd85231146321c34f869d1a6a2ffc6f68daf0aea200c44d82b507720fcc12183570f5e0dfc43382bf10aa2a2420f8adc86ff0dfc08d4dfb87f214bc6fd4c87990e21fa50bc2b1142d35b625b8d6c9bf737ec4574dfd883e2a1c11884649bf7228c6fcc60110fd37de0d688ae8f5f229c5aa87ae9beb04242ce49f993f21502622c0bd188937ce25c8d049be335ac4574def89ba0b42337c4c50cdd37b625c8324959f14ac56745818e6215242a38c910b02219c084889a81e703cc6a64deb895a1b9a6f4c0c50261379e26584cf13bd37961f984c106ae0c4c1c2444f8832134c2274d13829e05345764c0980e630241024ca180d2344a616c4cf185a3694227488588ee2212132c24d04c909fe650827e9bc708fc6944de18a4e1a4a6efc5330a85230e1d288c29bbb06645144ddb87e62a226dfc68b0b1614e2514c529069a0e5c1f584cd1b7e10ca2eeca290d821b2462386e30a0a34bc6a685dd1ab92946528868e80030e2c000437f862a130403f837e95bb14ac04b8a8c8faf0e741fe8adc8f9b1b04359c6e31a6e1acc14947c98f921f343eb47d58036007c6bb86a306351f363ea87c9060e1f323e4c7c90fa90dfe1c383f306c20dfa46ac4cb11a9285e1428a169bb30d941b485c4905711ac23484c71055354e2948c1a83a7121c524823f03a533be1598140884b1094194846485f709cc0dc822f1aa633bc17d46198c3213b26ebc45911e50b962ac856705c9375625b84b513210b9e2b482e69ba7031455283c89ba3130c0f04c23984634b2441c527110530462628c108a9b0e340ad854c86b30ddc1ac4b6982fe0bea02fc02b0676017a247c429091d2c7e5b480628bb70e2c19685da88c70bd458f445d88ba118c2904d99838a3662003c0070641350e196860293d301a466442fb85f627a202fc09f00bd1aee35d8d26846f08dc4998d4298bb31744b04d8387a20f2c2904bad92a21d8c062887896db16a46528afc96d3006419545a78126169a5b3c049019917560a885d4956f01146c141cf93d6001c0078320817302e408e41c3956e070c5d68b67156e070c5d68b6883872adc0e681cf03862db25b3c1c716cd2dfe19a832d16fd373e0b28c589b9b148c60d4dcb874a10426e4c0c51881371e1af843d026137162978c6094fb29f45a84a958a4a2a524fdc4b913f52246126889095e711b419b8af2975b07240e881cf175934a60b28d28834b0ee40d246a389821a8a6b7c4c1040d3596258835282d300741df811d02d10046241801091cb0e1c1c18301068a2392557c2b30102131408b8021048a2abc53f411b8556046c0f38d6e8237008408d8d64810b021410e4dc3895a298a2cbc2b90b2e3532128c251017e098a6e0c2b91b2336446a64db9944237045ac4b4d866a0cec6dc8b4c9b830cd45a6409d813e027458447df8a661f7c59a4dbf8a0209826dec52b092536ee08c8ce49b732cfc0258d8282e705cc0d94db792e203143b3415782ae2bea317c09f0c5d2a2e2578a8a9b6b1e0c06289b49b6700fc2e74d838a56173a692c4bb1509076612681d9052d) (ReplayFast.packedGroup 6 0x1e0a055c06706a6198453a8d1704e205840b386d30eea038434985c7015502e66178325187202e208ec5690772005413b83f90032148c297811d06a634c4682411d823a0abc15582b30032159c47e88710eb6148c4a483251a0a031461c864908da0f241328301085a062c0f48958823b148c2b483b9002a09dc1fc82af0556006408e82cb18be226a165c11d0ad20ee400a827707f20aac159801905960ae466e42cb8a461c9c0b28a74823b00646784015802a0064411401585560acc00a83f9020e0abc00c81eb02390a1e15c86af19be33cc27e8d5c825724b4610875310d20594095411d985e0d4c19286af06be1b0461c8cf3087a04744968c210ea621a452b891a823b02e415c88e71ab902e65d68d2f10f100561dc856904860acc155862d07ae158c2aa82870ad20acc155862d12f200541dc824307ae0d1400c85630aaa02e422e8a2f0bba0b2c15a8225023a040c59e81c3073a208c26587f8873b213c27b87f881730acc15580b885fb208c39942cb8ac61554533428785fa02e4228426f97422e642168b9c8427208c10988bd1256349a109cced184231543a94015877215a412182b3055618b41eb82fd055e158c2aa80b9023a148400a821312f216cc20f845b04de12bc432426f873a09bc1438be10ae22f7a137c2cb06360a1c137439d88fa1a5a137cbd517a611f4440830b1125084e1dc856904860aac15982130ac6155405c852108260d1400c85290d5e0fa441189bf0996128a109c5290ac615541dc82ab056602e429085690c5a041c157801904260c9469a8979083e09bc5268529018a30143a942138a5209346e4821304a70ae42f58d2684271d8c26a873683bf11cc3308527060e0e844698411025e2a120cbc1651a9904ae2948a74809f06642fc401f818a287a00ec4ad1315006e24b81de8033094c00d83cd0ad20aac159887f07f204ac29f83b9055e15542fb8103009e006400e8a2f083e09cc415401d803a007c2508b0b05721d44269874e803f1d844f2875e803b0074585887519c22534269894e803b1284585868f05721a9c2248d171251006615782ab056612dc095801b003200741fc854b03d62b74209841f003e061c434873310f2229431d88ac803f007c3c187630ea61e343c5876b0e3e1b543ba824d0a6a134c15c86e51156165c2bb85c303b6065c0b08167076a0ecc1ce8622803f007c1098d2f175a03144de89b5137e18ee29a84d302ca165a109c92d184224dc49a8d17120e340a00fc5f30bf62ffc224801f1a2e258c6818964803f275468189d6803b00743b7898d11160314444401d8d7e18ec336885c803304ac1dc82b3055615a42b1801f003a006421088671ab6084c278463b87f2228a2fbc01b0ad20aac159887f07f204ac29f84b7055e159c13f851d0172095c12c8a1904260c0417b8b671b46356c56e828d007e11b4082815d0c7617dc489876f1ba626322fbc5f701e619b64858ce10e8d17de336893e8427147400d83f905560acc09584b70ad20abc2b185550aba159c0f0818b0426067c65e82071bca11b42fb863b90d6217444582b915d917de1248cb1133a244c3b7894502ca17da00dc25300360ee42b4824302560acc15586750c5a1b8429f863b1bae02e414146bf927e21ac336cce10ea918ee1dc856904860acc15586750c5a1b8417e85550ace18ec5178ae3033e32f231dc5691511182e31d8d7484a70acc12945dd8ac6155422e8282895f22a444f872f10e60b860b280f284a712d42568876803704ac1dc82b3055615a433a862d0dc2041c121853f0ac6155415a8225045e02e408e82810036005412985b316aa040c0d381c305c2349c3058d350d1e2d7425787f48b1b1a3c5d642e18f7212bc3dd426f8d1e24c2129c563055615a433a82b3017213c420f8a8882570acc15582af03d609bc09582b903d60abc15582b304de094c17088db0b1a26d2170c2b302560b8412981eb055e0aac13781650e7616343ba425385c2094c09581eb055e0aac159826f07720f642b4866d02ca1afc693810704ee0fe42ee84a10e851afe159812b0c1634d435f868f0e851afe371861509ae1b2435bcdef191d19b612683d90cda17741fc814f0cea041c6ca860b09ae30e42c386c904c61afc647839b07a919b639f80c5190a23b2170c1eb055e0aac159826f04a6093409583b907b215a416986150c36311c371844904c6349c083827707f2103417080c50bba1cfa170c5dd11b5094e09581eb055e0aac159826f04a61c94429816510ae03ce079868e84a707ac15782ab056609bc2c6812b03d60abc15582b304de094c2b488a50e66059417083f90cea041c6cb8d5c85c30b845a8412b855e04ac43c82af025621240f582ab056609bc2c6c537057e15a42508c3f07f21a7c33a86e317d104ae0f582af05560acc137824d0b1a231c5d6892b02560fe4534412b855e0acc5d688c7049a15a433a8107189a04aa2c6c2af03d60aac159826f0ad20ee426a873719c2230226ac533187e1a7c34e86e317fe0afc67686b7189509be13788f910b21d140628c85184109be137872710c6211c15d81650cda21a2137c4d50b1a0314137458d990a1b2c49644d589aa22ca137c7490e6a09bc2c646cb8d96092c29b8c7b14c21d4a365c8b3190a22f226ac91b0e9232b448b426f84960314366874d0ea6))))) (q (q (q (ReplayFast.packedGroup 6 0x134e1568aa689930ab43c7440f881e35b20f3cb4f0d56079c1b544af8372195224ec4b11485125e0df8a0289170ab4575448387160c82234c2b71ae62fea20ac487047e2c1a1fec2b30102131410f408b81160172191c4bb06450f9620a85de87b712b426484ea847b012411e433187b62e1c1988bec87c71474289846904622c6a1edcb2f10062e0a1e3c4b714ed0f062958549151e31a21cac1090cb90b7e5c6812f1751002e0818461194e002c16f81e304460b2c5ee8be109c62f421c7c49503fd0b2e1658b2b165a12043e9432b93920fec4e941cf871e0e6c1ca8bee80170bd4195803f05be329c17a831b063213045714007839e002c00343bf899613da1dbc2ab036d0e761868d24870b1ba42ca436b87820efc010434f8f3608ec3e3434b96762d9c0f042ed8086069a170c3c101750b7e22c8b1e80070cd40014297855206da12fc14f02b22e5a108c34f14da05220edc6b117c5058e638883f096627720b0c18b054104ce25b86ae823b041c6c840b98c9e28ea00dc5250bad00562928a8a8023004400a80b9114a22741fd8011055602e4434801b002a227408482af10f222940b2811d0d6627b208ec869057221e205cc0110566005400d82af03d602e4610895702122eb44a88b2307c502e605c8011002a006c155811d125a249448d81650266185416a823f0f7904ce3238a3a823b34bc2f98c4719e618546ba8109032e271205cc0110566005400d82ab018a26d40b280b9073a3702079c2b91b1d006e00882b30f060abc15980110ec61ccc294876b0e3e10b42448b7d0f190046079811d0022314c24280f30022047400d8d2f0bf610f409980150566058c6e7816082c7004407982b3190a1d920b0cc851a5e311c30a81970ee1057e1d284f28037005415782b3026603cc08e8011190a34bc2f98cf30ca2093462089470eae042400d4133855e24e408e80150266057c084897682bf0acc3b3413381e6004408e8d2f0be633cc6ba411d81e60aac08e8011190a245a08ec0f3002204cc15982ab190a1d240b2811c82670aac0798011055e321447c411d823a0b5412f861509fa2ac208ecc3b09ca059461d81ad0d4e112426940f38022005415582af01e60474431885910c2217c0b286631169047600a8011023a225444781330c8a28ea099c569002a0044079811d02c2225444781090a4619441f3834502be1a7c2b78353026601b41b58629110d058644a888f07620c041e384430d4e057e6b481ac823b03cc00a82af023a0b84437411d81e60abc0088109023a05941fd83e310d9047662c85cb087a192430d8a3b032e21b2079c2b3002a1cac39682ab0e4e0abc0af4011802200541598497055e04740b080f3111d0476437811d1129058600882b3055e125c0b087290a5a1cb20b0c011092e15a42b3810902c221f43d0848b1a0a06b434f86471a6e2c441f3830106d20c2c1a28887113e0e141088ca882c3125c08480110f3a06b434f8d371049057e2968728823b0b8439540f3911a14b4436401b852e04743504011855e03cc008894f092e03cc00a82af056600444a489470eae030c05f816102be0edc27d81eb0c7a042405f80c30de21bcc1268523052e076c1fd82a507ca17942228c1300361b1c56d415f876e13ec15782b30eae042437886f3049a148c1ed894f069618f414b849d03b629d4152815f02c627a20b0c2af01e60acc0088497002a251c3ab81091292058434f82b3055e16320b0cd371439043e20984ae80230abc00a82b301e603143ac83b10022125c1268567021e062c0b0846d035a1a7c3238b110602374420f876105be1d7a0b0c1e915c60a34180875f082614c4176410f94a2125a008c0f3092e0acc1578011018a1d7438b848303322a0a008c2af01e6252c25a80110f7d02860508ca081e7125c00a82b309aa139c06280c101e6228c1fe860b0a5a05840b38067021e1b3c2e380e08a7f107c6e844e789aa125c00a82b309ce1dc4296c3fb1145139e26a82e1092d135624b80150566135427389a902121dca273c2b31b6e005424b824d018a1ddc1d884e7035a341434f864716223204180818b085e1df46e88781083e0b7c3bf44e789161c6a26ac60b092d134e2738410895f0c046e844a1895a341224bc2ab09420acc3938863055e125c29184af13e20ea442d44af85560acc55744a185560acc25080c50e2a121c68284ad0ea1128615582b3055e125c15582b30e92245c0b287b3090e2be456444978e8a216406288f888f70c040c58dd0817321a405c875288bb04246e0445b895a11ca228c23f145910b611f871e8743132c3c6439d821226b4062889c85fb2be416942cb88fa2cb2132c4ad1881084e25a8ddc82573414256894e823b12744a740b9818a246a055caa51475006668a8de8802b005429f852d055e0aac159801903d602ac61780b90ad20d4c357861519e6047466f83f90cea041c10940b9985e02e417e8cdb023b208c49540b9904621e2055c2ab002a14ec29f80ab114a22844318a5510a502ae00a853f05560acc00c88b701561d346e489168157005429f82ab116e0acc00c853b015637243c1877f0e7e11ec38d40ab802a14fc29d89b51362236c23d87dc802b005408e8569077209dc15782ab056600641fc81eb07b230bc09580b9050e0ae43818cdf09f602ac4da88a51976) (q (ReplayFast.packedGroup 6 0xc3433445c3999a367a2c6c9890bf6261a2bec98512da0d244bd430b899631ba184c30913720c1c18589a086130c24185898c88572fd421544bb82b22e92234c9af060e266221ac30906162622217c32907c5109e29d842708d501ce0398d3e877731941dd8020885725b41d2897c86632dbc5e18335178d07ce5d78b8b03e62ee214bc1d7052d0cbe1978330867b0cf4215833f06722dd2215cb7906762f6219ecbdd16ee0cf45eb43e79b7e35b21b6c54707ea2b3a1b4c25502d232f2191c1170041034e1fe8a7f15ae30440c08da312d2034a182c4b711ad0b066ba88a71a5d029e0df80a703ce1d040c38ce111b9079e05381bf0176079c6f9880a83cf06fc05381e711ae0b0426088dd118a02ec0c381ad0cc632143548503017a14142c68c808583029c0df88dd03ce235c47782c1086a202a160c0bb035a1aac34f41e7814e06fc47588c5096e0e942be41bf81761282086c3011509029e0868469014e061c29980bb0a821a7c62386a90a0a1a742ff86e3037e206c69687c4821b11a405381870a6602ec2a0869f188e2cd4020817714ca043469681f90e3a360463189b282ef1d84670894e821b1c84670882c814f14cc05d80a70a821a743548bff0a0a18fa053c469030e029c125853301761d842e1894e814f11a429980bb0cf6150434f86a9188e14140538595030d029e234867b0a6602ec2a0869f0d52141437182b3014e130c351898b030e1f7c0c58caf0d6624443498994814f11a433d85330176150434f8c470caa029c4c58a65030e12ac4cd899f0a6602ec2a086a90a0a1a9c224869f0dc60acc12587df0856062c0868caf0d71029e23485330176150469a80a713a212ec2ea40a78cf611a453285330176150434f8c470caa10bc0c384bb0e161c3425585330176150435485050d4e112434f8d370dc6311c15987df14b20304063818b195e24bc0f3832307620434342830506da0da40bb82c108220f9c2e380a68d7f0fd408c82fe8d730c8c0f389108d4712dc532467b88d202ec4a7895b0a66150434f86a50b22049c37b86f90d4e11241388943098a020433d86ab12be0ec435189548d5712d4355881084e30e9425b8d6d1b962d242798271029e31f2359c3b1021a1a14180841303c11ac60d48b6e8d570c0456b46a387ee00442a386978af62b3a349c4c30a56134a33ac4cb078d19ce180866c8ce312b42a1466d89822b8436246638102325a31fcc8f0c7e137468246559a12061a234c0bb095a377a15bcd81030d06fe59a80bb08d206fc69682b688d31e6423487ba8c9f12d43f9442f885e26da2abc4c10626155a322c5230b1f12b41a941bf8a662cd42c781bf1af908861fe822109ed134e2bd84d2864702ec4e38323132918f6256832487b70ea41ed42798a2609e2269c54909a5000604d80008c771a8c141c421050507f629481fc8bab149419242998a9231a212ec29904b902b605685d4802f005c3ea4637867e2d32314c06b1b390ade15b88148abb2f645ed832d17b91326260828c881b08ec51641e787ea2ad4264815d00f610341fc81e68a3715642ae82168a2326dc6708784895f059466c442f8976262a0f1c3b1147902ee0f180ba877b132c0c3432f95e60cbc5bd833917010bee297857483c70b2c20f81e308da1e7424282fb16d5078e0f18485090e1f2a170c4ad0972207a0f1c1e3031600f424282e105f6061c259882285f7062c01e80d51099078e165846d03c62b8c2558301085d0b8640380d50ff50a0e1898d6e84e708a44f3401d896e0072023c043008e051a107c0210cfa1ba2103c0d901920b82078c25513c103be25684b9108103ae25684b7134500f601e80ba81cf209c41140bb890a1f3a01ec0db05060b2c236841f16d6067c2618207181a07ac29e852b04d20ef408180fb020209cc28b80ef01d603c4257803d0dd6039c194820f041a17f453f80ba84e711b420f8b6b033e130c1038c0d0a56315c17d802104e6146a1dec0db05060b2c236841f16d6067c29e8a13077a146436b44af879a37f21dec46d0596107c1418b6b033e130c1038c0d0a56315c17d80210a3e0bd421286eb098e0fe45854283850612ac4114283859611b4571841f040e0a0c63385fc85070b2c2368ae30c6e0b2c295846d083e081c571804b062632f41418021095e131c15a884e84ff147413f41a18a3a068213fc51104fd06860d0828c817732f40108385077a324405d42fb883e14f4295846d18ae360c5b48a868507036c29e86b905f60a0a305c0c51bc116ee12a8d0d0b750f5e1588a9885db01140a34035801a00d213cc51f04f20f5a10dc21705da086a2fdc52f07f6226225fc4bf181117e61508933145917de15c85f685c3045c17045f78d1e1aa4282884f09c20b422f5c2b503ae0eda1ddc3bb0d85135626a89668bcb08d43f845df899635b22cbc2cb0b2e3412272c4e509b634ea2eec2bf1b0e0fec08487cc8baf0acc0a1c08107ee050a2e1c0c515dd16ce2928a308b2f12d4256897e8b1b062c2c64595966a29640c580bd0b1b247461283fc89ef0acc27b4265849609922a5c2b51aa514b61a48a9484271204109443185a2075c11a8a7e885f22e427d8a6286470c3419184f909f619c4218442b885e10ac640438f871e2b9a27bc4c501020872273c591096a2ef4276438f871e19ca26ac3a512e1) (ReplayFast.packedGroup 6 0x50c49a87251a550db611f87f685a30d241df42158a5217346a9839702ba08d4266891d18320ff20b0c2b30a5212dc09985cd072e33cc0ae872c823b047405e8d2f0be6311c6798615086217c208ec3f701020acc48e814502ba04720a1c8ad02c20a842668c47028505863928963057205842f884d70dc6050e30a814313a905860c58161046a075c0f688430e6a085415984f700da085c4d289df1b16130c4ed8b29082e26f41b684e90b650586392896305720b44282816083e305742e141618a521c944b182b905a217e430a818b0dc617c40eb839703ea210c0f884f70e69050e39289630a5228b40cb878b072e058454981f910860acc0a181f1896e26920b0c4ab0e4a258c516823503ae07c442182b30286085c0b089a5115a14a426683970962277a3a2c529101d1cd63928963115a1e2c355889102ca27520a1cd4d145a057411a814307fa041c457472f8a4e333a396c4cd0b851c96456872f0f161cb447a824b0e7e1c92397c7450e5e09144ea8735126a079453f89a5055e077408c89cd0cfe277a3a3c4ad0a6e0fec4044745856a277c6f384ad0e5a23d429b88ad0a52318239fc4ad13bd1cd645685290e5a23d44ef84ad0e691cee29b82bf1a311cde29488ac8e5f22b439786ab108612e4396847911e91cd629b82bf1bce3182397c84313be010449a88ad0a521cb453988f48e5b0a143fb89d5130612441d4848917b91ca64ed82130fed1c9e0c987f68e4b37244de44e58a5228ac2808c40847b00f43d682bb09ca08f2327c64f104508f66e684e10479154604d85e28a4314ac0f085510a411c8625684b712d514c63a180c511bd11c63ed888b032620a21f2c53107ca11c21cfc7211b590b661cf82d88e431c844fb8d0f10091c863fa89f7107d1c6e33d80e6885f10bc1dd47178a46320c525420f8a56083a16cc4c10cfa0b643354715872e33ec2a1470b83160daa047c239011d1c1e29e852b0a92095430e46e7890e1f7a264c4c901cd07fe25680bb0dcd023e0c981ff011e3442160c505099a135c16046f9927a0ae448446f7833e067401046f380a601ac1c88cc8891f0cb42d485f519860bbc2ed830f088e123a378c04b008a24ea1eec529095a132c1df83530d5e1b04679857907ba35d22d8c52915e10f7e44283df14b10e261c483650b611bae2948d32886f130c49d4423845208bc0db40dd8a560c4c18a843701b90e166bb842281bb32f4010838519220372374cc0d0042067c31d464d8986067c03f864c8847130c211819d03c11b9625683a913091b8629a8c2c81bb096406e46d78972201234cc4191455157606286990ab91b4e25c8477099e1b4a2e9c3010ba51b5625c86d3941e1e42367c4ad0972206a366c4b9095a1e62361c313062a32f2123c2470596124c5d946b98f1a03144df46ab937a03143c54695818a1f8a342c82f018a1c8a338c3f91bb50b9e2ad82e68cab311c37185c28bcb040407d891c89770454064814082ab055425d8b9482ab05440aa8b9e8b8734bc6228d268b1b068c1b5455d8212209226ac7210d9620b2252c83d1a090cbe01e832e88d31a7c3548c470dc6141416044358852170a001c1c500050e7625b8d5886db149c1ce40038716000a1b5c0bb01ce0cbe2978b330a850bb60eb88d4837700f46824123886a11a2075c32f02061572073c0eb083e039c6e884c30246004429e893b008a0dac18c821705ea089c0dd846a84f30acc1b641e788b209e2075c1e7017612942bd82ed05660db40d6869f0c8e130c68280eb0a6213541808ca889ab00745888dc3096e2652176c8271a09032e06582ec894b02ec682801d152203ac3658531096e370c3b642eb904e0d4a0f3c1e7048a039a13ec2c7050a09f20f3c12303ce107c17582b101ce130c10b821f1ba201ec1b5c53d06320bd4114822d08d50bae0f3841f01ce130c3428dd083cf048c25281e709220ac406d816f05d60daa252c0e709861a14654436b84fe0a3211ec5231b89041606d810483cf0a14091c1230d85070e256836a8247048c29980bb0fb2150a091c6cd0386374420f8413017614cc2a086a507e21a7c38984c30d720acc091801d094a0c2c0eb8cd313f1048e05d85330a821a7c291867104961b340e18dd108261a5420f8123076217944ca86551325070e09186cd0a6602ec2a0869f0b06130c35c82b303ce00740e1896713120ea42c641c383861aac26a41e7860202ec2a0869f0e26191c26186b905660f0c58884ff128226546f58bf906e5048e33880bb0d721b341fa81e7047a05bc29985410d3e1b8c09180bd19de041c6768a4b1b860dae25b8910847b0fd426182b3023232a46bb823d06d6310a366c827149d1b2e0628a3716e6150235cc6b90d87208c182c4ad06091ae605d85330d7200742a146b9817614cc2a0869f188e19c46c08a650d6712b425b876c8d570e8c0e146718a6602ec338818682bf12dc0af46a38942061a349c8b10d3d179625b8a4e8387179410f821700da06a411483750e0e070a14cc53b05311296185801d094a23744dd85390fc11a16319864c8cc712b46a543d582b20f521a7c663069d193e256864e8cc708fc331467b862619b2334c4810fb5198e11c881c8cab300c67a88848c97274c3c3816512c1103e2078dca8c7f12e432545fb895a2d722eac2351981137e26f84a2861b))) (q (ReplayFast.packedGroup 6 0xd945c58bc1008a2c4c5d18017013e00b200bc1511786001c5e28017194a1bca00bc15100022bec5c7400f801e2e2c00b804d0d61005e00b8bc70812028c0038bc50726053c0358001171e332414585e319ae049c0948ba3005600bc024402b80562f045e380a3000e2f1400b8393029e01ac0008b8f05ea00e4024caab173500e60078b8b00562f04022808303d602dc08f862d0042046c144829d02e2033c5dc402f978600bc0768330805f001c5e282f31986120c5e3402b801e2e2c00b8bc70812001c5e280490d61005e5e483cd002e003c19881a91715005e5e483cd1786001c5e28001171e0f3c0a480771735001e0178ba7000e2e2c007c001171e04bc0154007805e2e9c0038bc9029e00e45e3802f174e001c5e4840900ba028c1bd8379001e2f045658acd0126049c0b682cd002e16643178b6f19a200440484007800e0482049c02f174e028c5e4805d081205aa003c093178e003c5e0832d071600bc5d380a3079e2e6c0a58006812700e45e3800f17820cb41c5802f174e028c1b18bc90812044201ccbc7005e2e9c0078bc100022e3c01c83cd079e2f0c5cd838b065a180c03bcc2715f900e60178ba7178e028c0078bc11792053c204805d02d6049c01c8b6f0c5e005c2cc405d802e1742017cbc7001e2f0400b85990c5e00b607f8b6e802f003c5e086250c0a1ebc00b8bc2801f22fc0078b8a80572f1c04c8001171e00b40178b6f00ba2f141b389f5005616a41988ca5002f0f3400b8bc880bb003c02e402f80ba2f1c0008b8f01fe2e9c0768b9b005e0264016807680bb2f1c5e0860f16de024c02e8bc28127042c018407786ce2bf431a807680bb02640008b8f005a0f345e480170b72338c018807717820d8c01f85e6805f003c5e2401780022e3c1e98092801f0bdc0008b8f001e005c1e683d317922e6c0ac8afb0b72115c671859f0f4a2dbc01f80ff174e2c042e0400f978e00bc0078b6e805f2f0c017809900022e3c016805d0b32026c5cd83cf1792014c03280ad046602ba056cbc300022e3c016809900ba16640298065179a02b4057c54d177d02b611280d681372a8422b8001171e055c5df8233044a03f2007c8bf171600bc17b8bc3071600fc18c836300022e3c07f80ed174e2e6c2e0814b001e1692017c2f700022e3c198803f117e03fc18c8b8b174e03b41b185c116da2e6a00bc3cd179200bc30f8016805f00bc61583d9178e00045c7838d07a62e6c1ea83ab0812026c5d38b8b027218ca017c377178e2e2c04c838d01362e6c30f802e813701940008b8f015205644f5401796de00045c780271746026c1b18377178e00bc5c58099173604b400b807681370bdc18c8317178e012c073842a8127366c5cd40498c5e32541c4402f87a60cc2015c7a501261832007c6250c0a0c840078cfe802f18d410c400180022f0407c8b6f005603d45d3809b01ca2e6c05e802f00ba16642cd8605073221542d6800f015e005c2148ad306220d8c1e28443178e1a9c5fe842a805f00045e08125178d005e24982cb1795000600b8bc301f22dbc07a80e5174e2e6c0008bc6802f01245658acd0b9e005c5b380b5183a107c6324017819201242e782f5004219f402482f5063202cc5d18acb159a0f3407c80e501ea05545b78b9b174e02b400b81831b05005e2d5809b009a019c1b18baf002e00bc2318b8b179a22fc0e780e0816701242e782f5063213045658acd0166008433e8137174e0f3407c8bc916de053c066812707ee04ec09e8b8b0ad600941e583d103120f840f9862108122f1a09bc0b3026e0d2a092c33b01f22dba071c0e308bd04861e68bc2822304441d6410b821616a2088c6430217330c3d740fd9776138c5e640df825e182457e40d789c62eea044c08111c900d611c819509020e3a006c14503ae326a004c2b907b9001628a8097036a00141418b6b00120b5c0d48121024a13a4068400980c6151c1b08035001100162a984c3000a003421d820d070d003600285550a321454287851709861484189861f0112087c639800c8113151c1ac82090012049409084e3046604fa002c515012e15542a381b50986001410e808900b20d6430f800c800b154c261843b070e06d416b84c30aa610ec0f5837d022208840d48547185232241a280df02160484092800514be03f409f838b02f208cc06b828f02a6282a088c1b5022108861188ca7027d044616b8221194e0442110cca7024106d604083f70566130c60f8ad714de0c4c19181450442067437b811503690c8e56b831301921bdc11041b5836a3794191414382ca141422582d50baa31da087c8ad0e7e043c355878b137a149c1b68143126a0d4c6e489df1bce1b0412484fd09ca17ac2ba436d9086043c3c589bd115a277c259872719d1043e456872913aa0ff44d283a50862050c49a804106da075c39b84c313be12b42958725021e134c4e6410f86be11041a48371021e1af2218c72512c6050c49a80410fee08fc456818b06da075c39b89df095a354c1a983970d5e0ad430a84cd07d20b5459a826704c2057447a80bd0a02122c48e870909510db60a189350e4a34ac39288ad06da277c25689630a9610c21b6c72506da258a218c9a5028624d4020873713be12b44ea82ad036e0774456851d04aa0464513839711ea273422084cd166a0d2423d85a087fb) (q (ReplayFast.packedGroup 6 0x14a449e820f0ed6047c1cb84950a0a088448482ad01ea08ac410812103362bdc2d8820502ba02f40368b14845703d4294820f0ed6047c027893d069a101c1cb84cd0a0a088448482150b2a0ad44688255130a0bb41db4221841e1dac027893d0572047411588208433086407a420f841e14a4027893d024a378c4be404f930a013c3b588810a5212b41cb84cd044224246c689748443013c3b588810a5212b41cb84cd141a23446c08974809f013c484823101ea2614020822105960222110c04f121201041108984846326140278909008206d402789090082088611882210cf108c64be896d0cfe25ea027c97d110204941188985009e06d44b684cb02f908c60aa8820809f049412680f50596013a115cd490249047e25a811f01e9088644085290a8e0fe41dc820f044a1dac1a982210d8203d4562810f012609246e48974844b046403b4221910208661098124841f12b44c2420d8a22061a104c0bb19c21a8a101c0e10be202da100c4b9095a20520fbc18b06a6070e54882a1038506de2488b6a832b35445888b3082b30564070413d801e2a4407782e1027a135206aca9101aa198a010c421181a130c37b80210de207a2000c7f9000223da07ec0fd109504ae0db8951007a04aa052c0a5071a06520dbc0a712a1037e0cd80de82ab12e40aa41b18f3e05240c340f1836e06c202ec05d01e107ce02e855083df017413841e780ba178a0e7c05d04d9073602e8622837b017463f41b780ba0a8a0cac05d0b69004e02e801282fb12dc29483a502f9063e0de8272811706bc04541898f0e274c2ee893080e7064c03940df897a28a2054c9c51a52255a04ac77919c226aa029c7c104b6206201dc4b902ca27f2018c03117be018c01d8b9303522e3407680ff1742097c5d4809501be10245ee40318352018c01d8031172603fc16f403180620f345ed403197ba017430f8bd905de014c031803b1726329c5da802303522e341b78031065a16a409285f5061e03b4137818f01520a920c1c6950f4d05f65298ce7146a1a240e684ee82f311b404d411184920442035c0bd001901a6293839680cf11dc3fe4065840223ec253859102f90176035805d187e14bc035405d8d3e01a403585850e1a017434f8069030e1a7c0c1856f00ce019425b81790da2199437e4179836a1bea02ec69f00ba01a63898b4480bb01ac2c2869f0afe0194034870d0dba12e4101818b01ce1bf403386e30ade01940c381790cca017436841838d2601aa0bcc18716961bb2035c6df0a5201ac034865f0e2105d647889d313921cec498416d97d62fc419d8b8882d7095c12c8021065210940f3842682cf0e5c62084cd049a099c3de8193102d057e2fd8d8b036a3482039c23900e5056615080b682af08fc0af41558326294a0a9c4b9005505462948d5314a60e5c11a818b09ae358c10b414b87f61c0a0a4c23f03fd051615f8d1c81e30d4c3608615064a161c15d8d0705a6090407840b98172296209fc2ad097504f623a83da827711dc1f3413989620dc209bc4b90ccd04be0fb81f91a45026e2a4841f0a56130c606809b085e0a62096c5f3188e2ffc30a86b68253148c38a41258fa602ec3e981ad1a6a148c31e87d0824324f411d8820823f12e425b8821036a25b2088c2ad036d03f607a80fd08da044446488d1035a34d43a2411181ea047c39c846d11a206b434f8c470c8e04440c5866d060232fc46541118e720444133411f82421ea207ec7a9023e232c07e8121836a201c25c81930e2e234207ec73901fa0314674872f03160c04362411f91921ea425b8a5d11a1044606288ca821714a46f6819318d903f625688ce81f300f40d640f58b2e2602078c24b191e2d4445d8c310736053c2db40e988321272070c18701d2038445240e98f422294429853314b5039627a8d4481c32a440dd40d7952222c2067ca95146a0d942d940b5816a14742ac834a819b159426282fe81930a0c37440b7805a02dc48280c9125a121443186cb0e9a16fc25b84b9121e06d440940c990c603240c580b70f6e064c40981b501ce24b2064c74d125a00b405d86cb10c502de493886304261eda059c2130fd502be1fd85c4815b116c0c340a3855603c204fc0c50e5d026e0f7828c813314c442b40938a5632d2045cd031b4a113a044c3f7098a0222041c1671b26104203bc2a903ca0b240ee405d836a0102026c10700930ad454e4039895a132c2024001835e0002006c3f70566020400684f68067067c107402d936a02ec016402f807a1282016c4a1136500ae2948c22804f0aec6a24017802e129400b848708fa1f0c23e84870479005e0d1834f073e091a007c4ad097220e2003c7c710f2084c4b0400180022e3c0158b6f001e001c5e28bc7079a0f4c5e48b9b015205644f7400f801e2e9c0748bc3000e2f1417983911736005c01783271a3e2f0c0038bc505e60e445cd8017005e0c9c01385b906aa29e41a84027800e2f145e18b9b002e0bcc1c8802700022e3c054805300d6055c5df8ca7175e00cc01683510c720a940ba822b177100b61198007005900be0008b8f000e2f1417983910c4e18ac1aa845706a2055c5df8233005b08ac53d402797362f0c0038bc500022e3c5b780270662052431585e108ae168c0458afa8057003c07f8ba6802f2e6c5e38363000e2f140078ba706ce) (ReplayFast.packedGroup 6 0x11dc04d810e804f255c4e784cb00ce23a429b809d004d019e0338061004601e44e784cb12ae057c21984c306a61abc36083e90146043c57187eb08da1a32033c00300c2008c03c89cf0996255c0af8549113a0acc0c5819d033e25bc3f588e9047e0954033810f083e0eea03cc925139e1fac44e804b132e132c0be89c480c320d40308041004501864e780611249012e02589c9004606d402089250046012c4e481b5106a273c030c0611139012e0438023009602244e74071860e013a02fc3a3009d008e02f802310de1d644ab8ce10255017e038805f0e56059403c8861032e0ae43098bff0866227408f82fd09b60bea02fc07900e2017c3bd807900e2017c3a582b91046213c2fb84dd160d027611f87ea80bf0594294809d00be047a04ec92519c2245202fc4ad0572224404e82fd00bd027605d89ce80e303840118079016e254c3bb807111c211a407c89c480e30b043648071138501e60118433013a01e405389cf11d2255c4e284ad095d027603c80230eb21c6411f873d18d61de203cc0790ef6008c03c895700f22714071852900f2037c011825502ca20d404e82b5057a2a6c1db810703ae1c044e784ad0996163c5158dc701521b0427c841b083a030c05f82411b4e073204ec09d19b5038e03c889c81bf2274011852912ae00ec4e240958a46006c2c789c680f306ec54880f90d3e148c2c78094807b1acc1a94023804601e401e80f90d3e311c0708777005a363450680b6807f0a146a7403d807e01e4011803d009e0ea401c8094807f00fc03cc89d00f22494126877b135a372404ec4ad139d01e6506802280c3023c3f5404b913a037c41a402380461dec44e804b00bf03144d6404b804623a444e8265139d008e011803f8e5608244464023817614bc2a184ad0129002e04480408007002c07680028017008c295800b1b7a33dc090400b879a14ac24980230006142c283850d024a002c23340238006040c00185610a56157c0278023164a2c7401f8b1908c6114c58b88f3079a0df407f8b210246102454f403f963a013c01f832d162d00fe00185610a56157c01f831706360bdc0d483828047013c0118b1906662c72011c04f00462c5c19c8b1c8047000c2958db2800705fc0cd852b026e111c001804b00be28245728ac7013a335464f859900c22cac011405f8096000c09b844702fe066c29585630abe01e40d1821b02e2017c04e80e315b206cc64f859900c22cac2498b5881c7013c29584930c6d017e29581aa809705fc295804b00be280c0e3821880bf14ac0e881c502e5012e0cd852b02fe2b1c0e3802389262c3a001c19b0a5605e40d181810a8a07ac318804b00062c245048a3900be2bfa001c00302f20604318804b0a56068c0f5854502fe008c0e28ad914662b4402fc36f0676169a011c1790a8a000c0c086310096008c29581a303d604dc0bf8a1b140627cc50881c700bd000e0bc8545030218c402580230a56068c0f5813702fe038c0018a1b13e62844274805f89c6117c1b78a21144a123c2298a148007157c2b083870a56000c3e48b388007111c27484e300be2cfc5688b410006114c59b405f888e017c2cc859b0c4a338c2ed845f148a291c2298a3e81c7066c5848a0914722bfc071805e82f3066c03c8dbd02f22c3a03cc52b00f206ae50d84e9043101e60bf852b00f22b64274817389262b7a03cc13702fe06ac1078029088e14ac0b985d9193e338c2cc8d991656088c2498b5900f2017c55b8b3e841f111c0bf89ff155a2af400184e909c62aec55f8453158106ae0d5820f13fe0714556420f8396125a0d5c19b14122acc0e08ac682ff066c29585630abe06ac110848d08de08a45108b0f16b2089c0bf8abf042e072c1cf87970f2a138c1f2417f833614ac2b1855f02fe083a113c52b03d6068c0cd8b0f157e07b457a42238a56124c6dc4221844e088c110845908c22d642718b60844f088411384551b72013a113c52b0a16141c24984648447066c1108b0f08b2066c5048b0916060cd40274221833608845048b09067e013a110c22109c213a45ad8461168e0cdc027422189d2286a03ccabf03362c3c29585630abe087c522839f0b1a0d8c03c4219892628820e4c4cb137d071e0cd81c9038e2822107c21b034508162658936833704dc295850b0446089c40041798a560b2a09bc52b091a0496295812188de048426c8de716c1048605d84d916c2133c05d84d916c214ac2c284cb13b1047e15c85cc8223149c1fd83b10aed03f611d8d84819f105c06740f5855616ea027c04f01ea0b8441140f5822203d4027852301fa048446780f90d3e047c1a941218176377c08fc721036a1da4104897281fb02ec29184ad0b1e150c34f853301f203f2088c585009f2204027821880bb14a424c805c809f083c3b5811f009e24f408882b30986048448486f902a10486294820f0ed6047c027893d069a16442038111026e2614090857d16a6043c092823f099605e42764121841e1dac088804f0af609e2088c04f02422084102820f0ed6047c027893d0a520e5c52989fb1816133448482b503ae04441304137841e1dac08f804f127a14a41108909072e141424a819b036a208409089fb15ee0ad40ae8137017a16c4102c193024904de15683f7028e050455a806d022a04dc10281d7031636c416c419b809e)))) (q (q (ReplayFast.packedGroup 6 0x22a412680f70f0e26e42fd8dc88033274c45480811262003400c87870aba26e200cc01912c20a1406d804f13a622a40408931056205bc4dc8a230156268405e8d7116290236040893111e20afc29b89d311520934294801912c2034c0068175137204446c386c10dc617c424d89dc810322a406888f101020232068c019141a2582040c01912c203b404083b90032258429b838101c60fcc4ee85fb069a0d4c20386c1099615cc48083f9056a281c121834506ae091435a825d052d0206454800d13ba00644b08a0d11e2092c1c08537065626e41d885fb01010236068883e8103305432085c8803322a4046801901021e1c166832b0c9629f447889b9018a17ec07d4081810202364988019001a0b3404687870c961172046c931059a317404680ff107d03ae07581fd1a4503b650688f08033006407640fb8a52173468a82b5026204d408381fd153a20fa00cc0fb057623c415a80f7059a192c3c388a9137217ec00c8ce9020e2a741cf40fb81ee274c3c383810bf6336a076c93111520b3407b80ed0c96224207bc3f501a625841c088a901f6040c4988c5d01ed040e069808112c103fe12682370fe903ee0b180d3011a258207bc24d1836294c06f83970b9a33cc266815d0522170c0f682b3107d034e07b804101a503de07b80fb02de247405e88a9126217ec50f40fb823205bc2eb40f79152268407b8225126103de3fa89d302fa132c4ee40ed8f0e03144dc40eb83f631dc2e5843d1872186c133812f05a9038e1c089a113a627746b2868909962cb46b640d393ba24c441f87f5011e22a2037c6bb1a5e041c2f9806f04ed03460a987f4811b0204498808d059a004406880d302ba22a46d08a1f02a2038c05e856519dd034e0688381010224c46d0811e81a30204498808d01a10206046804101020e040af85cc810322a41c0815d01a6023416680eb0102175a075c9dd1342368466f88cd09f602f460b8ab50019023615a82cd18ba0aec478825504f6041c245800d01a626e40af8882810322a408380e309560234498857b010102364b086d9023a02340fc883e81c7274c4b088a90702041c071800d0232094c49840e387f6346435784fb0c0d037e29486ae81a70fe433c832a81a30474454407f80fe10da061c8f7057e24da05fc5290d1901ae1508d2f031601aa001c003085d024600180908167000c14f40a9800619ba052c00318ad0276001861c812b000c278408780062a32040c003152d01e60018b2680c30094073806107ee06d405d86730a4601040d6869f00ea191c1e480bd0dc6029c1588d0515220354100816f0282195408382bf0cb212b40fa880a80eb2cc41a940678c8e148c0ca835280c3013c01280bb0e36039c2608ca906020c5403084a1083e039c0c3852f00ce00b432983a90c0200341a083f9063e281c29d83b907822d5a033c0bb0a5e150434e85ff0d4a0fb434f86470d961d0438e824b0f020f0c1e483a90dce0ed41d980c7068606340e081ce80c3009405d84910a5e132420981bf030e1504352869d07e217fc03086cb0e821c743c48539187a15c45a1406191ba1f844dd830b0a71010e1f9800c804b029c03e802500631614347869f0a460d4c256820c804b1a3c34f8647004a000c18b816f06d6161402782cb0926018419e80eb01a203ec1e683d1079605b40c281a700860f5c00683fb133216f40164025824e07ac166808102de247401882cb092617945bc8b8d175200946898074806303dc16584930061018605d81030061014e23a804e804f0ae40a840238a521b4a006c00d004e008c09380a7017603e435286a90b261644282805300ce06d4073818b00c2255437f89950fd212dc11f8ac902ae33ac6a081d5029a13440f94061800612b40298067004e008c0da80e7033e06740c5800d0566029c07c869d17fe1a942c8869f0e26311c13480bb0a5e37ac6aa89011af20ad403c82a1010e01840a4854904aa27843358cb30fcd021e0ad86f500ab0b1402a80a480f3009c00681b110dd019e0068027014e03e404a869e80a7019c0298027001a029c07c869f188e0a843228027001a029c07c86a90a0a1a7c2bf802312aa20cc4918d5f17ee0ab412a89ca80a7019c0068053004e07fc16e883280cf009c006886f030e1ffc11d81fe80c3009c07c869f188e008c0da80e7031601843cf82a10f6901860138023036a06c401380e7031603e434f8c4704c20a8427e8941121900360138585001a009c05d81ad1a6a01842918d510649018601380bb035a1a942c88023036a01844c78995095a20dc6bc4061804e02ec0d686a50b2201844e18675009d018601380bb035a1a942c885df0dfe1a9c2248023059a049c0f7400d801a247c0308a0d11c620c43f280270a5e292434f8c471a5a225a030c9c10fca009c2978a49090e1a9434e859117fe009c01189c70bbe37ac6aa8991046a0fe4069400d912e1f94013800d1062064c2438a82801b1f940138487004e008c0d68c5315061a7c05e818b0dc600346ea8ce680af06b434e8bff0d4a1644297890103fe12b46bc82cf058606f2013c89d004e02cc4e4404b88da2a8a013c0610046273c265804b132e009c4e283a5059a057c0f587eb00ce35e4344868b0d22160c3238589089226b40278307081e2d241a1837507920ffc02b8b0480cf1fac030807908da) (q (ReplayFast.packedGroup 6 0x4de007898c826b003c46c4131801e20a2097c00f111504a600789a6824b003c4a24123801e2672090c00f0e3d0476007876e8237003c3914111801e1e32081c00f10f103fe007886881f7003c42b40f9801e224a07bc00f12c903d600789be81df003c47b40ed801e275a073c00f0e1d038e00788de81bf003c3f740dd801e20ba06dc00f10750366007881c81af003c42240d5801e23b2069c00f126d031e00789128187003c40b40c1801e22f205dc00f123502e600786ee816b003c40640a7801e1d8a052c00f0ea5025e00787bc8127003c3ed4091801e2012046c00f0f35020e007873280fb003c3d3406f801e1f1a035c00f0f61015600787428063003c3f14023801e1dd2000c00f00aa008c49b80010061015600781870a52013c000815f13ae34f41d485c48047003c000800d13ae34f401189a7009e127c4df4023801e015401181b50032000469e89d7009e1ab44df4055801e000400689bf00d6061c05c805480d701ac00781870d7201ba03cc00f1b1501be0c3847900a901ae0078d8b001e061c011806f0bf501560078a0d11ed00060c3800f0001011e00789bf19d21e32000c055008e008c112804700d6107c0008255012900060078001030e23dc35c847880d7003c4eb806b0ff2269c1d28001021e379c23b84eb0b220c740c3406b801e008c0c3806f000214a41928c3900d631e2037c00f036a1ae2000c00f02be1e340c3800f0956362c02385fb00d623dc01182af0a8e02c409387f900020b6c037810f1bce13640c78477035e12445e7406f883e025c03c4001895601bc00040798aae046a037c00f004617ec6c582af0a8e02c44eb83b90d72024c37280b5172100060078023055e043c0c7800080d72834023c00f004624dc4df8047030e1ae40358d8b0bf605a41f9864d077228dc03782b5018601d665e819080d7003c02381870d72287c49b4047801e26fc293893702be011c011818700cf0c943578c3919e601aa023c00f13ae057c1fa89bf0a4e24dc4d383a502de061c1928c39008e018603680711509011e01182af193a051a011c00f030e21140118047126d015e007852713ae003469e82e280ab0144109801880a3003c3fc4023801e0aa44228051058e0a14624853d021e061c01187f880a3061c00788f70ff2003c0a98844808f05543fc403d801e057a01cc00f126e14a40af89fb0b9a037c1cb884502ba33cc26682b302a215942e14031801e275c006878d030e15744df402f801e132c422401d92d2003200bc3fb0059003e05d86a3002e003c00e802f00c2062c05d84ad025100be030818b017614bc0c385410d3e311c09487df04ce237418280c5036a1d0200ec00f037e01840c3818b01760354094400f803a2834007401d8062005c00780f90d3e00bc06b8c470a4601d41a984c3003a19342c78919054234bc0c580bd050a00e429e853f15c6036c36180dd03720a0201cc00f00a2005a018c039002e003c07c869f005e035c05d86cb188e148c01e8c8506a62abc1508d11031600c4326804700a306dc33e828501b209fa023c00501f21a7c323841f0a7a14fc05283010d862c3403c403d8a4600f2017c00f050a00bc023800f056209542118d46808f013c00680f90d3e311c023818b0ca60562023c0f90d3e005c073866d036a0c04033402f801e0ac400b803907ea36ec028841f012a013c0238017098206d436181a11952307c017404781f21a9c22486a50b221a7c62380e7031605640e183a91926102c20884c707f20574023816a80a303e434f852300a20bac07c869f0a460d4c0778671168501466dd80f90d3e311c29181b503ee039a007c0a70376003c00b8a9100aa12b4028817680ab2a4400780a701f21aa42828017007212b467582b500a201543c0846901ea02da02ac4ad014e03e4354850500722b2400b800f00a233ac15a816501ea0232028c4b7095a15ec13c81b5001a266c1fd852f0c02013a018c0bb0a46163c26a400f90462cc45488c850182031c36780a701f21aa428286a70892003c04188270d4a164434f8647002e02ec01c804f0062062c0c9866d06021b0c0ca83c30a8e0ebc5178491027a081c31d40318176003c3eb852f0c8e311c1308503049e0f0c20a8303057a073402881d2805f10e46338086804b132c1a48c0709fe128a00bc0310176161400b82cd0a5e06b4352869d0b222ffc0128269005e0a246728dbb020e003402b807d0e0a12b46aa81ff1af22404201805480fb132c55c4057817606b434f8d370b0a274441289b6805f01f405d8585005e061c02b892e805f00bc0124057835a1a7c3718c47150601ac3854017802e00e402b8585030e052443940578072034c05380f90d3e1b8c623806b00ae034c262854907ee0acc04840d3865e029a02bc585125e052447f403980ae02ec069804f075200e43f040d38d1e34d429180d30fb20c92069c68f0d3e034c67080ac81a7193c07181b50d1e1a7c29180d281c702ec3668d0481a7163c38e405780ae03e434f85230b1e1fb202bc0d303d6015a069c5230f261eac2998a6a80af029c16686db0f5602ec02b87ec81a3069400640ab8d7e0252046c71d0ea211443b0408191ee19fc46c4019803223c4040808d031200341dc878712620afc29b804f1152020449889b9018a374c03783f30611006600c80811262) (ReplayFast.packedGroup 6 0x4dc5008657088a101c3638001099623544e5857880670d243508d7b005900a605985d702de15ea001c029000600040da803d055a132c00284c300660d24294832506be1abc61c844507d2128c60784ff0a02075c6038261020e062c28481dc8067049404980b1017d00a600182ad0a92028434b40038006005e0558076800706d40b88003036a000401e80170692132c50681350a6e03aa00bc003036a0fe400b81e51241005e0008017005219fc016402980e2184432d8138802f05c4049804f01e9000e0da80030a76014c0874003836a0e1400b810f0a92000c4908ce504aa045401982ad036a0004261853f0e0e01ec074821e800706d40b88017021e000c1668001098600f415681270a9205bc09f808b0602032c6ad808715c6018c23680f5069203c45db8bef17562e140a780290396016a045c171083e03240004087813a179c21d83e2802f005c490822904f9000e0da8003088e014e0af84d902e2111c248805317e5005e223815f000a14a400081b5007a005c0918093026a0fec23b808a802f0d24043801714e1000e2ad81b50a92043c07780f702e2067c0ce841f000206d400180c9958611b407e80f500e2032207ec02d0e8e038a001c41f0876000c2fe40c9869203245f340f7821e00040da84c3007a0ab42a4853f15c60c040b8846d02de03d40788235042e087c174807b0536027207ac1230e8e04d2078c46d0272110434884f281df156c1638a1681db049411f809281d70fe404980b102e230da074c20b046a075c26584ad01d213b43448ce7000903a626584ad08da2b8c00c848111aa063406f8713074a1a6a073c35b0159035e083800c81a7060c09040cd81f203740c98030810700640cc8005030100d61de803480cb019454883bd09dd00ee0708083000a00ec048404f8912013a064c3d906b9003613a800c815b09ac00640ab82320032050c3f5001901fe1dc800c80fb067c03f4025896a281200ac2ab0b5d00161de8005003200041c08a91002a04bc3d180ce802b0ef4002801900022a441c0834d0f46131454a8345002a174c2734005800a009403e83bd013604bc548846d009e0f1c2c88c2f069901f601282ab000a04bc000807d01c2043c23b8419099e2a4409d85df01f61a2434382550d05021e20c853501d20d241d8868110a231d45404025800a04bc07c8a9101c2009404181df009d00960128005025e2a4407c8c2f01c2021c1fc839c810f2ba41a2837f009d009607c8c2f000a04bc00680ff152223ec1af8407088a2a4400083bd05a200941478c0e800b0384050800d077a00040da800506c62a4461780ab02060ee405680ff02d2193443d83530d5e03ec33b868907d20da40438a2f082601f408784a3192611dc108843e815b038407c80ad01830ea402740ad814200341f98a91015a1984344840b09d60fe42368cc5019102c623684770136043a055c0e10142003400282cd0af600440584065847201f201ac179000205dc07f8c2f01f201f411c803500ca006409784c118161b5434c818b08da2b8c08740a981fa0ae427a84fd0a9d028600083fb095a19fc0978c2f01f20ec405081b5010602a46fa80fe814303e41fd8019076219fc0978c2f095a028407f8df501061e8c04440a98002028607c8c2f07f612b426588830b92052c0838537056a2a7407d409586e6272c480407380e601ba02bc47f009d0146126824b0181013623c80b4808f0ec41864039822e0032000c03902ae00e4026800d000203dc03c8153007a15ec1f9804701520ae406940478222011c1348039095603d400080f701ce042461c86490b16061c0b9825116e2098c1338b650602140427e818b006e07a429f846d021e057c370844d0bda0bbc0784047807205ec07a403981ea149c01c8111072e133402382b701dd011e0c3805101ae03d4293800100720e5c08880f70582034c1558dc90492011c0c58173009a003407681db0286025408380cc80a300e40c380470326014201cc0f50a4e00e406b80a100ae034a050c0390081015e00080f706a618546b080508073015c0c3800101ee034c15c803880af000407b818700ae01740774057809a003424582b504aa000407b8187042a02aa026c0f502ca149c00080f7009a035c3578cf300ae01040c380d30572294c6b38c1a80af03ac0c3404d83220f640ac80ed0762149c00080f703d6015c08880a10b3a336c02680d280af06441ec8159000203dc0c38883020e015c15a82b9153a034a02bc00101ee085402b8128832303b4293800101ee03bc15d85371a3105961ec815901da000407b803d022201440b28ac90c36112468b40eb800203dc076811102e60594075417b81de000407b82bb007a04240888c39056d042600080f70c2e33ac02840a18212000407b82b90a4e039c14384730d5e100c200861519e60a54149817b183602846a6400f801e36d2040c00f0101063e00781c8831b003c3344019801e00620c4c00f040902660078098830b003c1d04183801e060a0b3c00f02cd001e0078006821f003c0874181801e0e7a0bfc00f08e105e60078cf882ef003c36b4175801e1a120b9c00f0d7105c6007842a82db003c21a416b801e0d3a0b1c00f0859057e0078de682bb003c5d6415b801e33f20acc00f1a79055e0078d2082a7003c2fd4149801e240a09ec00f12b9))) (q (q (ReplayFast.packedGroup 6 0x4e294804702cd00460698a1e801b011c00f400b800e0a14082861f195100260f08018800f005c0048007014e040c0ae8527008e0e5c266806f0216363406c80110291002602380070016005c01080090a4e001c01d40098a4e00041cb84d70b1e1b0400484cb0a4e0e5c26680c504ce0d34203844b001a0ae405c8dc9013e09445b284e50a0200dc25182f10c52004c2e385e913c613f433281130b9100362938c6109fa3722004c001014a061408e82b91aea00241df8579020e010c1a2800c802f00042658021002d002e000800b0256132c00b801101ba08ec0038023185e033425f40178256011c05d815b006208fc07280f280170004023852700160074010858f0d12025c11f801680430044015401d8016011c0038149014e004406c8069092a01cc081400b808e001c293832500d223ec61c84d7080e002c0538d8d0205002e000858f0d82132c15c89010ada0b442bc84fd068a0fe46ae810701a1001e0008c2f000e00bc005803d004e011c00e812f018e04c415982b9072e047c26684d703e1007600e8019099630bc02382cb019d0076003802f001600f4013801d01f202ec09b80dd02b6058200ec4cb185e001c017800b007a009c023801d025e031c098804d001235d415c8107004211b407686188043130c01280e7191a02b200ec4cb004e04cc5ff8cf307d2008400e82b90ada31841688579068a13f41fc80d71ab9007647d859107de01a426685050996002c09380ff0172030c00e818b04c2025c280823f159233ac25184ef029a0d1c1d283a703cd00862658020800f00bc005803d008e04ac06c81250292149c47d835307de101c360810314a6062c00084cb000e0074010c05f1469007626184cb056611b45b581e915c6104c01083010e62010400e402f83d600ac02d8103005e052202dc00b00b6011c01e823b1aa60ae40638529008e08ec6a982b906a61a2400b809680b7002c07f80f9081a14140238068807b30bc01e804700b6019c002405b800230bc01e800b008e016c02e80f301b10176000808f0069016e037808d099602a201ec00b0176052401e80c30312016c027809680b7149c31f403d836a0064005803d01fd00761fc801c80a70a840168266809b0494371861501da28b2024c11b02aa0482020c34909be04e2017c15500dd009626182f88037004415582450592079410b851b05ca0404554401180360044000815305560014017804080370094008801b00310096155825500220064000841702a6149400186c1004a029c095834d080e025427e8048804b1a240088019000601340c280250241013600881530d82000400880190a4a0d3420383eb082e0014520800504aa0aac04a84fd1b9200c2008c005000614a40008011008e0d4c35786890d820fa40268185014e028c087809b02c6342a026c00100220134023852906a61b0435783e904aa0aac6e4850100a5013600085290256063c2568031009e1a32008c0010082011c00840499b920012023c4ad0001010609580e3095a0172008c011005f000c29386af07d20d4c3608005009203146208057000100ae02080470a5200042c78689005600bc25c816b099613b4026804f01a5013625c8c410b62042c28180cd0c160482015ca0d008e00ac026811b01ba02d406c8d8100ba0aec096404d808e00ac25c8529064a30e402680990066099a026c4b90a520c9461c805d02ba2962024c05500ba029a015c02b009a0002017c02f009100ae0238175013212e401580d2809b011c294858f0d8212b435783e90552013402bc5010492014e27e8094809b31040234049811a011c0ba8001095a0124087804d008e037408d8255095a14a4674809f063a163c6e4818b01060c0420386c10a0213f420f81e10ace0252024c04702ea000425683df08ee02d405f80d91242075c272400d87f20032023c053008e2a440488c2f0d5e2ffc0708a0d01f601245488c2f069a1644204806480a703845488c2f06be1124060841080930b3c0004047985e00ec0814033816a064c0354015821e0054000402d814a031405d402787ee01e401380a1185e1abc328802d0066078c0004033804e30bc016800b014202ec09582b90065009e61783970a0a1abc679800b07ee04bc063812514a609342b4856516c628b401381ed026100ce66f84fb006500b605083fb005a149c1fb81230aca002c05b84b70d5e33cc09e82b90ad203841018d5302a2294c0f680da807b084c04b4033982e0002014c527015d005e027805f09e500560af869880170104001c00b000602cc00b857a8007002c05582ad000607940ee4003800600640b6800b015600a414d801480530ad400080a101560ab4153851f0a2614740568345197208cc540822f08d6043a005c00b0052002c00180190002132c019852d024500ce00084cb0006006420b8525055a0fec33f8137076200cc0eb85810bde012409a403387f6077415382b5049209542bb85370101002e00580df00060064240803301120002019c003020e002c0418019024600b402380008017000c00c81070066000401e83fb00a6002c167848100d5014e3608d370d420d14608403d80020fec040867f059e1b0469b8a01026d00ce0018019007a00cc2928d1a806700f40838033000100f6083800300320ab401e800100ae002a01ec25507f6) (ReplayFast.packedGroup 4 0x11c6e481368017130c0eb8007055e14a40238229002a14ec29f841f0de2179c23540098512000c2948047072e1334029818b000e0abc3578cf3069a101c262801303ae17c432e82b5020e002c1ca804300fe02b41a282450002087c2548be506ee104c004400b855e002a009c289000614a40238397099a014c0c58007055e091402c400b8242002c03e80828017062c0908dab0106015433d80748007002c0098003000e006405e816f123a031c05b801d024e02e42948007059a011c1a986610d12013c0f7400b803a006405e8013008e294c0c580830986002c0038019002600740238a53010606d40b782b1031614a41cb84cd0d5e33cc05e801f014205040a385c3007201b403d82bf0cfa035409a8dd1074a0432005c00702de002a00fc04719ce1b0400f80d50a6e0afc4808000803f14a4023873b0101007600c80bd0026001c29480470062037c0b7891d01260e9400e802901410076023800702de00c41588061028d00660098003002f011c0038c41049200fc02840138056004c0008529008e02f43578cf30996005c00c80c3009e1b5200cc4cb0a52011c00383530d8202f4158808f14a6051406d803302fa05bc142817f162a06a40824017800e0ac42948047011a025c53981d90dd6294c0198107056a05bc14282e70281)) (q (ReplayFast.packedGroup 2 0xac00082a900ae331c00d40098a52011c1268009072e13341318003001d0026005800901ba0554018400b8012000c00680488013000c2948047072e1334144805303160024009800b01060042005c007055e000c29484c30016085c10e8085046a011402588c28027000c009811c801708b40054013849a) (ReplayFast.packedGroup 1 0x600140008035012100160158003800a00060048001000600b400b40018a52011c1cb84cd069a101c1a986c1000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24376 : (runProg 6 (evenMask 217) (s24376,get4 s24376 0) p24376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h56 h63 h64 h76 h84 h87 h90 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u104 := (R (R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112) u120 120)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24376 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5202 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1100 u30 30),Z5976,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u63 Z2415 63),Z3574⟩,⟨⟨Z293,(R (R (R Z5361 u90 90) u100 100) u124 124),Z293,Z293⟩,⟨Z1391,Z6248,Z1391,Z1391⟩,(R u56 Z2679 56),Z3805⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5517 u117 117),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1712,Z6504,Z1712,Z1712⟩,(R u57 Z2946 57),(R Z4641 u124 124)⟩,⟨⟨(R u65 Z843 65),(R (R Z5696 u100 100) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1973 u104 104),(R Z6864 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3320,(R (R Z5038 u112 112) u117 117)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5256 u100 100) u124 124),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z6022,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,(R u121 Z2541 121),Z3633⟩,⟨⟨(R u7 Z342 7),(R (R Z5398 u90 90) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1495,Z6316,Z1495,Z1495⟩,Z2735,Z3860⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5561,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1787 u43 43),(R Z6558 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u121 Z2964 121),(R Z4933 u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5741 u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2041,(R Z7255 u28 28),Z2041,Z2041⟩,Z3357,(R (R (R Z5081 u84 84) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5303 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u56 Z1202 56),(R Z6084 u104 104),(R u56 Z1202 56),(R u56 Z1202 56)⟩,Z2610,Z3689⟩,⟨⟨Z450,(R Z5433 u106 106),Z450,Z450⟩,⟨(R u63 Z1569 63),Z6398,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u126 Z2815 126),Z3882⟩,⟨⟨Z701,(R Z5601 u112 112),Z701,Z701⟩,⟨(R Z1839 u44 44),Z6626,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R (R Z3092 u44 44) u64 64),(R Z4962 u117 117)⟩,⟨⟨Z973,(R Z5817 u112 112),Z973,Z973⟩,⟨(R u121 Z2128 121),(R Z7589 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3430,(R Z5119 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5332 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6172,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2658,Z3759⟩,⟨⟨(R u76 Z574 76),(R Z5481 u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1650,Z6444,Z1650,Z1650⟩,(R u56 Z2885 56),Z4313⟩,⟨⟨Z768,(R Z5641 u124 124),Z768,Z768⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6710,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R u126 Z3205 126),(R Z4987 u117 117)⟩,⟨⟨(R Z1047 u23 23),Z5878,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7768 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3512,(R (R (R Z5153 u84 84) u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5216,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1105,Z5986,Z1105,Z1105⟩,Z2463,Z3591⟩,⟨⟨(R Z298 u69 69),(R (R Z5369 u90 90) u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1447,Z6264,Z1447,Z1447⟩,(R u56 Z2685 56),Z3827⟩,⟨⟨Z609,(R (R Z5530 u100 100) u124 124),Z609,Z609⟩,⟨Z1724,(R Z6514 u104 104),Z1724,Z1724⟩,(R u121 Z2950 121),(R (R Z4667 u112 112) u124 124)⟩,⟨⟨(R u65 Z856 65),(R (R Z5710 u106 106) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1981 7),Z6881,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3325,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5266 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z6032,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,Z2560,Z3645⟩,⟨⟨(R u1 Z389 1),(R (R Z5406 u90 90) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1530 126),Z6344,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2744 u61 61),Z3864⟩,⟨⟨Z653,(R Z5567 u112 112),Z653,Z653⟩,⟨(R u107 Z1805 107),Z6572,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4939 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5761 u106 106) u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u56 Z2047 56),(R Z7451 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3375,(R (R Z5090 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5314 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,Z6100,Z1235,Z1235⟩,Z2623,Z3710⟩,⟨⟨(R u76 Z467 76),(R Z5443 u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u87 Z1581 87),Z6408,(R u87 Z1581 87),(R u87 Z1581 87)⟩,(R u56 Z2826 56),Z3886⟩,⟨⟨(R u7 Z707 7),(R (R Z5610 u106 106) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1879,(R Z6636 u104 104),Z1879,Z1879⟩,(R u126 (R u121 Z3157 121) 126),(R Z4969 u106 106)⟩,⟨⟨Z980,(R Z5826 u124 124),Z980,Z980⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7594 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3452,(R (R Z5127 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5338 u90 90) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1341,Z6188,Z1341,Z1341⟩,Z2663,Z3775⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5486 u124 124),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1656,(R Z6456 u28 28),Z1656,Z1656⟩,(R u56 Z2897 56),(R Z4363 u124 124)⟩,⟨⟨(R Z779 u12 12),(R Z5655 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1930,Z6795,Z1930,Z1930⟩,(R u126 Z3209 126),(R (R Z4998 u100 100) u117 117)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5898,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2342,(R Z7810 u104 104),Z2342,Z2342⟩,Z3524,(R (R Z5168 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5227,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1119,Z5998,Z1119,Z1119⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3613⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R (R Z5378 u90 90) u106 106) u117 117),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6284,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),Z3831⟩,⟨⟨Z623,(R Z5538 u117 117),Z623,Z623⟩,⟨Z1736,Z6528,Z1736,Z1736⟩,(R u121 Z2955 121),(R (R Z4715 u117 117) u124 124)⟩,⟨⟨Z869,Z5726,Z869,Z869⟩,⟨(R u7 Z1990 7),(R (R Z7132 u28 28) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3335,(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5286,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z6048,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,Z2581,Z3654⟩,⟨⟨(R u65 Z415 65),Z5420,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1542 126),Z6356,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u62 Z2780 62),Z3874⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5575 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1822,Z6592,Z1822,Z1822⟩,(R u57 Z3020 57),(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R Z938 u23 23),(R (R Z5769 u106 106) u112 112),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u57 Z2089 57),Z7499,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3385,(R (R Z5100 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5319 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1245 57),Z6116,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2642,Z3733⟩,⟨⟨(R Z514 u12 12),(R (R Z5452 u100 100) u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6418,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u63 (R u56 Z2833 56) 63),(R Z4107 u117 117)⟩,⟨⟨(R u7 Z716 7),(R (R Z5615 u106 106) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1894,(R Z6656 u104 104),Z1894,Z1894⟩,(R u126 Z3197 126),(R Z4975 u117 117)⟩,⟨⟨Z989,(R (R Z5839 u112 112) u117 117),Z989,Z989⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7695 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3469,(R (R (R Z5134 u84 84) u100 100) u117 117)⟩⟩,⟨⟨⟨Z263,(R (R Z5345 u90 90) u112 112),Z263,Z263⟩,⟨(R Z1365 u28 28),Z6208,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2668,Z3782⟩,⟨⟨(R u76 Z583 76),(R Z5497 u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u1 Z1666 1),(R Z6476 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R u56 Z2903 56) u64 64),(R Z4429 u106 106)⟩,⟨⟨Z811,(R (R (R Z5665 u100 100) u106 106) u112 112),Z811,Z811⟩,⟨(R Z1945 u46 46),Z6816,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u63 Z3231 63),(R Z5013 u106 106)⟩,⟨⟨Z1080,Z5950,Z1080,Z1080⟩,⟨Z2347,(R Z7846 u104 104),Z2347,Z2347⟩,Z3545,(R Z5178 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5239,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1125,Z6008,Z1125,Z1125⟩,(R u57 Z2518 57),Z3617⟩,⟨⟨(R u7 Z338 7),(R Z5392 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1479,Z6300,Z1479,Z1479⟩,Z2725,Z3840⟩,⟨⟨Z635,(R (R Z5547 u106 106) u117 117),Z635,Z635⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z6542 u28 28),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u121 Z2960 121),(R Z4913 u84 84)⟩,⟨⟨Z879,(R Z5732 u112 112),Z879,Z879⟩,⟨(R u7 Z1996 7),(R Z7205 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3351,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5294 u112 112) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u56 Z1195 56),Z6058,(R u56 Z1195 56),(R u56 Z1195 56)⟩,Z2590,Z3665⟩,⟨⟨(R u65 Z430 65),Z5426,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1557 63),Z6368,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u62 (R u56 Z2787 56) 62),Z3878⟩,⟨⟨Z680,(R (R Z5591 u100 100) u112 112),Z680,Z680⟩,⟨Z1830,(R Z6610 u104 104),Z1830,Z1830⟩,(R u57 Z3033 57),(R Z4954 u100 100)⟩,⟨⟨Z958,(R (R Z5777 u106 106) u124 124),Z958,Z958⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7568 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3424,(R Z5109 u84 84)⟩⟩,⟨⟨⟨Z160,(R Z5327 u90 90),Z160,Z160⟩,⟨(R u121 Z1277 121),Z6136,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2649,Z3739⟩,⟨⟨(R u76 Z522 76),(R Z5462 u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1638,(R Z6430 u104 104),Z1638,Z1638⟩,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z4123 u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z5632 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6682 u104 104),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u126 Z3201 126),Z4983⟩,⟨⟨Z1032,(R Z5853 u117 117),Z1032,Z1032⟩,⟨Z2295,(R Z7746 u28 28),Z2295,Z2295⟩,Z3500,(R (R Z5144 u84 84) u117 117)⟩⟩,⟨⟨⟨Z270,(R (R Z5350 u90 90) u124 124),Z270,Z270⟩,⟨Z1381,Z6232,Z1381,Z1381⟩,Z2674,Z3787⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5511 u106 106),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u65 Z1694 65),Z6492,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2939 57),(R Z4455 u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R Z5683 u100 100) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1959,(R Z6846 u28 28),Z1959,Z1959⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z5032 u117 117)⟩,⟨⟨Z1089,Z5964,Z1089,Z1089⟩,Z2401,Z3568,(R (R (R Z5188 u84 84) u117 117) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5204 u90 90) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1101 u30 30),Z5978,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u63 Z2417 63),Z3575⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5363 u90 90) u106 106),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1393,Z6252,Z1393,Z1393⟩,Z2681,Z3806⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5519 u124 124),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1714,Z6506,Z1714,Z1714⟩,(R u57 Z2947 57),(R Z4643 u124 124)⟩,⟨⟨(R u65 Z845 65),(R (R Z5700 u100 100) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1974 u104 104),Z6867,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3321,(R (R Z5040 u112 112) u124 124)⟩⟩,⟨⟨⟨Z35,(R Z5258 u106 106),Z35,Z35⟩,⟨(R u87 (R u71 Z1161 71) 87),Z6024,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,(R u121 Z2542 121),Z3635⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5399 u90 90) u112 112) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1496,Z6328,Z1496,Z1496⟩,(R Z2740 u61 61),Z3861⟩,⟨⟨(R Z650 u69 69),(R Z5562 u117 117),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1788,(R Z6560 u28 28),Z1788,Z1788⟩,(R u62 (R u57 Z2966 57) 62),(R Z4935 u124 124)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5743 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u56 Z2042 56),(R Z7322 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3359,(R (R Z5082 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5305 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1203 u23 23),Z6092,(R Z1203 u23 23),(R Z1203 u23 23)⟩,Z2611,Z3691⟩,⟨⟨Z457,Z5435,Z457,Z457⟩,⟨(R u63 Z1572 63),Z6400,(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u126 Z2816 126),Z3883⟩,⟨⟨Z702,(R Z5604 u117 117),Z702,Z702⟩,⟨(R Z1844 u44 44),Z6628,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R (R Z3093 u28 28) u64 64),(R Z4964 u124 124)⟩,⟨⟨Z974,(R (R Z5819 u112 112) u117 117),Z974,Z974⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7590 u28 28),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3443,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R Z5333 u90 90) u112 112),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6176,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2659,Z3760⟩,⟨⟨(R u76 Z575 76),Z5482,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1651,Z6448,Z1651,Z1651⟩,(R u56 Z2888 56),(R Z4353 u117 117)⟩,⟨⟨Z773,(R Z5645 u124 124),Z773,Z773⟩,⟨Z1924,Z6712,Z1924,Z1924⟩,(R u126 Z3206 126),(R Z4989 u124 124)⟩,⟨⟨(R Z1049 u23 23),Z5882,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7798 u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3519,(R (R (R Z5155 u84 84) u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5218 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1106,Z5988,Z1106,Z1106⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3593⟩,⟨⟨(R u7 Z304 7),(R (R Z5371 u90 90) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1458,Z6268,Z1458,Z1458⟩,Z2686,Z3828⟩,⟨⟨Z615,(R Z5532 u106 106),Z615,Z615⟩,⟨Z1726,(R Z6516 u104 104),Z1726,Z1726⟩,(R u121 Z2951 121),(R Z4677 u117 117)⟩,⟨⟨Z864,(R (R Z5713 u106 106) u117 117),Z864,Z864⟩,⟨(R u7 Z1984 7),(R Z6961 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3326,(R Z5049 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5271 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z6036,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,Z2572,Z3647⟩,⟨⟨(R u1 Z392 1),(R (R Z5408 u90 90) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1535 126),Z6348,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2772,Z3866⟩,⟨⟨Z654,(R (R Z5568 u112 112) u117 117),Z654,Z654⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6576,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4944 u90 90)⟩,⟨⟨Z917,(R (R Z5764 u106 106) u117 117),Z917,Z917⟩,⟨Z2048,(R Z7474 u104 104),Z2048,Z2048⟩,Z3376,(R (R Z5095 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5315 u90 90) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1239 57),Z6104,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2632,Z3712⟩,⟨⟨(R u76 Z477 76),(R (R Z5444 u100 100) u106 106),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z6410 u28 28),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,(R u63 (R u56 Z2827 56) 63),Z4065⟩,⟨⟨(R u7 Z710 7),(R Z5611 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1885,Z6644,Z1885,Z1885⟩,(R u62 Z3188 62),Z4971⟩,⟨⟨Z982,(R Z5828 u117 117),Z982,Z982⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7595 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3454,(R (R (R Z5128 u84 84) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5341 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1358,Z6192,Z1358,Z1358⟩,Z2665,Z3776⟩,⟨⟨(R u76 Z580 76),(R (R Z5490 u112 112) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1658,Z6460,Z1658,Z1658⟩,(R (R u56 Z2899 56) u64 64),(R Z4405 u117 117)⟩,⟨⟨(R Z780 u12 12),(R (R Z5659 u100 100) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1934,Z6804,Z1934,Z1934⟩,(R u126 Z3210 126),(R (R Z5000 u100 100) u124 124)⟩,⟨⟨Z1076,Z5906,Z1076,Z1076⟩,⟨Z2344,Z7815,Z2344,Z2344⟩,Z3528,(R (R Z5170 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5228 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1121,Z6000,Z1121,Z1121⟩,Z2507,Z3614⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5380 u90 90) u106 106) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6288,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),Z3833⟩,⟨⟨Z625,(R Z5540 u124 124),Z625,Z625⟩,⟨Z1744,Z6532,Z1744,Z1744⟩,(R u121 Z2957 121),(R Z4904 u84 84)⟩,⟨⟨Z875,Z5727,Z875,Z875⟩,⟨(R u7 Z1992 7),(R Z7135 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3337,(R (R Z5066 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5288 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z6050,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,Z2582,Z3656⟩,⟨⟨(R u65 Z418 65),(R Z5421 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1546 126),Z6358,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u62 Z2781 62),Z3875⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5577 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1824,Z6596,Z1824,Z1824⟩,(R u57 Z3022 57),(R (R Z4950 u90 90) u124 124)⟩,⟨⟨(R Z940 u23 23),(R (R (R Z5770 u106 106) u112 112) u117 117),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u57 Z2091 57),Z7520,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3386,(R (R Z5105 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5320 u90 90) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),Z6120,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2645,Z3735⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5456,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6420,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u63 Z2836 63),(R Z4113 u124 124)⟩,⟨⟨(R u7 Z719 7),(R Z5625 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1895,Z6664,Z1895,Z1895⟩,(R u126 Z3198 126),(R Z4977 u124 124)⟩,⟨⟨(R Z992 u28 28),(R (R Z5841 u112 112) u124 124),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z7733 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3470,(R (R (R Z5136 u84 84) u100 100) u124 124)⟩⟩,⟨⟨⟨Z267,(R Z5346 u90 90),Z267,Z267⟩,⟨Z1369,Z6212,Z1369,Z1369⟩,(R u56 Z2671 56),Z3783⟩,⟨⟨(R u76 Z584 76),(R Z5499 u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u1 Z1672 1),Z6484,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R u56 Z2904 56) u64 64),(R Z4431 u106 106)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5668 u100 100) u106 106) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1949 u46 46),Z6837,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5014 u106 106) u112 112)⟩,⟨⟨Z1082,Z5954,Z1082,Z1082⟩,⟨(R u126 Z2382 126),(R Z7848 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3563,(R (R Z5179 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5243 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1126,(R Z6010 u104 104),Z1126,Z1126⟩,(R u57 Z2524 57),Z3618⟩,⟨⟨(R u7 Z339 7),(R (R Z5393 u90 90) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1484,Z6304,Z1484,Z1484⟩,Z2726,Z3854⟩,⟨⟨Z644,(R (R Z5549 u106 106) u124 124),Z644,Z644⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6548 u28 28),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u121 Z2961 121),(R (R Z4914 u84 84) u112 112)⟩,⟨⟨Z882,(R (R Z5734 u112 112) u117 117),Z882,Z882⟩,⟨(R u7 Z1997 7),(R Z7217 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3352,(R (R Z5071 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5296 u112 112) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u56 Z1197 56),Z6060,(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z2602,Z3672⟩,⟨⟨Z436,(R Z5427 u117 117),Z436,Z436⟩,⟨(R u63 Z1560 63),Z6374,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u62 Z2789 62),Z3879⟩,⟨⟨Z683,(R (R Z5594 u100 100) u117 117),Z683,Z683⟩,⟨Z1831,(R Z6612 u104 104),Z1831,Z1831⟩,(R u121 (R u107 Z3058 107) 121),(R Z4956 u106 106)⟩,⟨⟨(R u87 Z961 87),(R (R Z5779 u106 106) u117 117),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7578 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3425,(R (R Z5111 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5328 u90 90) u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u121 Z1279 121),(R Z6152 u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2651,Z3754⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z5466 u106 106) u112 112),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1639,(R Z6432 u104 104),Z1639,Z1639⟩,(R u56 Z2879 56),(R (R Z4161 u84 84) u112 112)⟩,⟨⟨(R u7 Z725 7),(R (R Z5634 u112 112) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6686 u104 104),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u126 Z3202 126),(R Z4984 u112 112)⟩,⟨⟨Z1041,(R Z5855 u124 124),Z1041,Z1041⟩,⟨Z2306,(R Z7752 u28 28),Z2306,Z2306⟩,Z3501,(R (R Z5146 u84 84) u124 124)⟩⟩,⟨⟨⟨Z290,(R (R Z5355 u90 90) u100 100),Z290,Z290⟩,⟨Z1384,Z6236,Z1384,Z1384⟩,Z2675,Z3789⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z5513,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u65 Z1695 65),(R Z6496 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2940 57),(R Z4539 u117 117)⟩,⟨⟨(R u1 Z828 1),(R (R Z5685 u100 100) u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1960,Z6856,Z1960,Z1960⟩,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R Z5034 u124 124)⟩,⟨⟨Z1092,Z5968,Z1092,Z1092⟩,(R u63 Z2404 63),Z3569,(R (R Z5196 u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5206 u90 90) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1102 u30 30),Z5980,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R Z2423 u43 43),Z3579⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z5365 u90 90),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u76 Z1426 76),(R Z6256 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u56 Z2683 56),Z3823⟩,⟨⟨(R u76 Z593 76),(R (R Z5525 u100 100) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1717,Z6508,Z1717,Z1717⟩,(R (R u57 Z2948 57) u61 61),(R Z4649 u112 112)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5703 u100 100) u117 117) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1975,(R Z6869 u104 104),Z1975,Z1975⟩,Z3322,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5261 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z6026,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,(R u121 Z2547 121),Z3642⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1497,(R Z6332 u104 104),Z1497,Z1497⟩,(R Z2741 u61 61),Z3862⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5564 u124 124),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1790 u43 43),(R Z6562 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4937 u90 90)⟩,⟨⟨(R Z913 u84 84),(R Z5745 u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u56 Z2044 56),(R Z7359 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3372,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5308 u117 117) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1210 87),Z6094,(R u87 Z1210 87),(R u87 Z1210 87)⟩,Z2612,Z3707⟩,⟨⟨Z459,(R Z5439 u117 117),Z459,Z459⟩,⟨(R Z1574 u23 23),Z6404,(R Z1574 u23 23),(R Z1574 u23 23)⟩,(R u126 Z2818 126),Z3884⟩,⟨⟨Z703,(R Z5606 u124 124),Z703,Z703⟩,⟨Z1871,Z6632,Z1871,Z1871⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),Z4966⟩,⟨⟨Z976,(R (R Z5821 u112 112) u124 124),Z976,Z976⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7591 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3445,(R (R Z5123 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5334 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1312 u28 28),Z6180,(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2660,Z3762⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5483,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1654,Z6450,Z1654,Z1654⟩,(R u56 Z2891 56),(R Z4355 u117 117)⟩,⟨⟨Z774,(R (R Z5648 u117 117) u124 124),Z774,Z774⟩,⟨Z1925,Z6757,Z1925,Z1925⟩,(R u126 Z3207 126),(R (R Z4992 u100 100) u106 106)⟩,⟨⟨(R u87 Z1051 87),Z5890,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7801,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3521,(R Z5166 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5220 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,(R Z5992 u28 28),Z1108,Z1108⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3596⟩,⟨⟨(R u7 Z308 7),(R (R Z5374 u90 90) u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1459,Z6272,Z1459,Z1459⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),Z3829⟩,⟨⟨Z620,Z5534,Z620,Z620⟩,⟨Z1729,Z6524,Z1729,Z1729⟩,(R u121 Z2952 121),(R Z4679 u117 117)⟩,⟨⟨Z866,(R (R Z5715 u106 106) u124 124),Z866,Z866⟩,⟨(R u7 Z1986 7),(R Z6999 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3331,(R (R Z5052 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5273 u106 106) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z6040,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,Z2576,Z3649⟩,⟨⟨(R u1 Z398 1),(R (R Z5410 u90 90) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1536 126),Z6350,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u62 (R u56 Z2774 56) 62),Z3868⟩,⟨⟨Z657,(R (R Z5570 u112 112) u124 124),Z657,Z657⟩,⟨Z1819,Z6580,Z1819,Z1819⟩,Z3018,(R (R Z4945 u90 90) u112 112)⟩,⟨⟨Z919,(R (R Z5766 u106 106) u124 124),Z919,Z919⟩,⟨Z2052,Z7490,Z2052,Z2052⟩,Z3382,(R Z5096 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5316 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1242 57),Z6108,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2634,Z3713⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5447 u100 100) u112 112),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1606,(R Z6412 u28 28),Z1606,Z1606⟩,(R u56 Z2828 56),Z4067⟩,⟨⟨(R u7 Z713 7),(R Z5612 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1888,Z6646,Z1888,Z1888⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z4972 u112 112)⟩,⟨⟨Z983,(R Z5830 u124 124),Z983,Z983⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7596 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3456,(R (R Z5132 u84 84) u100 100)⟩⟩,⟨⟨⟨Z247,(R (R Z5342 u90 90) u106 106),Z247,Z247⟩,⟨(R Z1363 u28 28),(R Z6196 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2666,Z3778⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5492 u112 112) u124 124),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1659,Z6468,Z1659,Z1659⟩,(R (R u56 Z2900 56) u64 64),(R Z4407 u117 117)⟩,⟨⟨(R Z783 u12 12),(R (R Z5661 u100 100) u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1936,Z6807,Z1936,Z1936⟩,(R u63 Z3228 63),(R Z5008 u117 117)⟩,⟨⟨Z1077,Z5918,Z1077,Z1077⟩,⟨Z2345,(R Z7825 u104 104),Z2345,Z2345⟩,Z3531,(R (R (R Z5174 u84 84) u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5231 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1123,Z6002,Z1123,Z1123⟩,(R u57 Z2509 57),Z3615⟩,⟨⟨(R u7 Z336 7),(R (R Z5390 u90 90) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6292,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2722,Z3835⟩,⟨⟨Z631,(R Z5543 u106 106),Z631,Z631⟩,⟨Z1757,(R Z6536 u28 28),Z1757,Z1757⟩,(R u121 Z2958 121),(R Z4907 u84 84)⟩,⟨⟨Z877,(R Z5728 u117 117),Z877,Z877⟩,⟨(R u7 Z1993 7),(R Z7178 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3339,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5290 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,Z6052,Z1182,Z1182⟩,Z2585,Z3658⟩,⟨⟨(R u65 Z421 65),Z5423,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,Z6360,Z1553,Z1553⟩,(R u62 (R u56 Z2783 56) 62),Z3876⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5579 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1825,Z6600,Z1825,Z1825⟩,(R u63 (R u57 Z3029 57) 63),Z4952⟩,⟨⟨(R Z942 u23 23),(R (R (R Z5772 u106 106) u112 112) u124 124),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u57 Z2093 57),(R Z7529 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3388,(R Z5107 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5323 u90 90) u117 117),Z141,Z141⟩,⟨(R u121 Z1274 121),Z6124,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2646,Z3737⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5457 u112 112),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6424,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u63 Z2839 63),(R Z4115 u124 124)⟩,⟨⟨(R u7 Z720 7),(R Z5628 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1897,Z6672,Z1897,Z1897⟩,(R u126 Z3199 126),Z4980⟩,⟨⟨(R Z996 u28 28),(R (R Z5845 u112 112) u124 124),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u107 Z2233 107),(R Z7739 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3471,(R (R Z5138 u84 84) u106 106)⟩⟩,⟨⟨⟨Z268,(R Z5347 u90 90),Z268,Z268⟩,⟨Z1372,(R Z6216 u104 104),Z1372,Z1372⟩,(R u56 Z2672 56),Z3784⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5501 u124 124),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u65 Z1689 65),Z6486,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2933 57),Z4437⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5670 u100 100) u106 106) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1950 u46 46),(R Z6840 u28 28),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5019 u106 106) u124 124)⟩,⟨⟨Z1083,Z5956,Z1083,Z1083⟩,(R u126 Z2384 126),Z3564,(R (R Z5181 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5245 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1127,(R Z6012 u104 104),Z1127,Z1127⟩,(R u57 Z2525 57),Z3619⟩,⟨⟨(R u7 Z340 7),(R (R Z5395 u90 90) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1487,Z6308,Z1487,Z1487⟩,Z2729,Z3858⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5559 u112 112),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R Z1764 u100 100) u106 106),(R (R Z6550 u28 28) u104 104),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,(R u121 Z2962 121),(R (R Z4917 u84 84) u117 117)⟩,⟨⟨Z897,(R (R Z5736 u112 112) u124 124),Z897,Z897⟩,⟨Z2035,(R Z7249 u28 28),Z2035,Z2035⟩,Z3353,(R (R (R Z5076 u84 84) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5299 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u56 Z1198 56),Z6068,(R u56 Z1198 56),(R u56 Z1198 56)⟩,Z2607,Z3675⟩,⟨⟨Z440,(R Z5429 u124 124),Z440,Z440⟩,⟨(R u63 Z1563 63),(R Z6382 u104 104),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u62 Z2790 62),Z3880⟩,⟨⟨Z684,(R (R Z5596 u100 100) u124 124),Z684,Z684⟩,⟨Z1834,Z6620,Z1834,Z1834⟩,(R u121 Z3059 121),Z4958⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5781 u106 106) u124 124),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7586,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3427,(R (R Z5113 u84 84) u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5329 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 Z1280 121),Z6160,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2655,Z3756⟩,⟨⟨(R u107 Z535 107),(R (R Z5469 u106 106) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1642,Z6440,Z1642,Z1642⟩,(R u56 Z2882 56),(R Z4239 u117 117)⟩,⟨⟨Z758,(R (R Z5636 u112 112) u124 124),Z758,Z758⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z6688 u104 104),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R u126 Z3203 126),Z4985⟩,⟨⟨(R Z1044 u23 23),(R (R Z5858 u117 117) u124 124),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2310,(R (R Z7761 u28 28) u104 104),Z2310,Z2310⟩,Z3503,(R (R (R Z5150 u84 84) u106 106) u112 112)⟩⟩,⟨⟨⟨Z291,(R (R (R Z5356 u90 90) u100 100) u112 112),Z291,Z291⟩,⟨Z1389,Z6240,Z1389,Z1389⟩,(R u56 Z2677 56),Z3801⟩,⟨⟨(R u76 Z589 76),(R Z5514 u112 112),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1698 65),Z6500,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2941 57),(R (R Z4575 u106 106) u117 117)⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1971 u104 104),(R Z6858 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3318,(R Z5036 u112 112)⟩,⟨⟨Z1095,Z5972,Z1095,Z1095⟩,(R u63 Z2409 63),Z3570,(R Z5197 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5210 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1103,Z5984,Z1103,Z1103⟩,(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),Z3589⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5366 u90 90) u112 112),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z6260,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,(R u56 Z2684 56),Z3826⟩,⟨⟨Z599,(R (R Z5528 u100 100) u117 117),Z599,Z599⟩,⟨Z1723,Z6512,Z1723,Z1723⟩,(R u121 Z2949 121),(R (R Z4665 u112 112) u124 124)⟩,⟨⟨(R u65 Z854 65),(R Z5709 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1976 u104 104),(R Z6876 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3323,(R Z5045 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5264 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z6028,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,(R u121 Z2548 121),Z3644⟩,⟨⟨Z387,(R (R Z5404 u90 90) u117 117),Z387,Z387⟩,⟨Z1498,Z6340,Z1498,Z1498⟩,(R Z2743 u61 61),Z3863⟩,⟨⟨Z652,(R Z5566 u112 112),Z652,Z652⟩,⟨(R Z1791 u43 43),(R Z6568 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4938 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5748 u117 117) u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u56 Z2046 56),(R Z7413 u28 28),(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3373,(R (R (R Z5086 u84 84) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5313 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z6098,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,Z2613,Z3708⟩,⟨⟨Z460,(R Z5441 u124 124),Z460,Z460⟩,⟨Z1580,Z6406,Z1580,Z1580⟩,Z2825,Z3885⟩,⟨⟨Z704,(R Z5609 u106 106),Z704,Z704⟩,⟨Z1874,(R Z6634 u104 104),Z1874,Z1874⟩,(R u126 (R u121 Z3156 121) 126),Z4968⟩,⟨⟨Z977,(R Z5824 u117 117),Z977,Z977⟩,⟨(R Z2161 u46 46),(R (R Z7592 u28 28) u104 104),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3446,(R (R Z5125 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5336 u90 90) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6184,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2661,Z3763⟩,⟨⟨(R u76 Z577 76),(R Z5484 u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1655,Z6452,Z1655,Z1655⟩,(R u56 Z2894 56),(R Z4361 u124 124)⟩,⟨⟨Z778,(R (R Z5653 u100 100) u106 106),Z778,Z778⟩,⟨Z1928,Z6793,Z1928,Z1928⟩,(R u126 Z3208 126),(R (R Z4995 u100 100) u112 112)⟩,⟨⟨Z1054,Z5894,Z1054,Z1054⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7803 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3522,(R Z5167 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5224,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,Z5996,Z1114,Z1114⟩,(R (R Z2478 u46 46) u64 64),Z3611⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5375 u90 90) u106 106) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1461,(R Z6276 u104 104),Z1461,Z1461⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),Z3830⟩,⟨⟨Z621,(R Z5535 u112 112),Z621,Z621⟩,⟨Z1735,Z6526,Z1735,Z1735⟩,(R u121 Z2954 121),(R (R Z4713 u117 117) u124 124)⟩,⟨⟨Z868,(R Z5725 u112 112),Z868,Z868⟩,⟨(R u7 Z1987 7),(R Z7097 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3333,(R Z5059 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5275 u106 106) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z6044,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,Z2579,Z3651⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5413 u90 90) u117 117) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u126 Z1541 126),Z6352,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u62 Z2777 62),Z3873⟩,⟨⟨Z663,(R Z5573 u117 117),Z663,Z663⟩,⟨Z1821,(R Z6584 u104 104),Z1821,Z1821⟩,(R u63 (R u57 Z3019 57) 63),(R Z4946 u90 90)⟩,⟨⟨Z926,(R (R Z5768 u106 106) u112 112),Z926,Z926⟩,⟨Z2083,(R Z7491 u28 28),Z2083,Z2083⟩,Z3384,(R (R Z5098 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5317 u90 90) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1244 57),Z6112,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2635,Z3715⟩,⟨⟨Z493,(R (R Z5450 u100 100) u117 117),Z493,Z493⟩,⟨Z1614,Z6416,Z1614,Z1614⟩,(R u63 (R u56 Z2830 56) 63),Z4089⟩,⟨⟨(R u7 Z714 7),(R (R Z5613 u106 106) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1893,Z6652,Z1893,Z1893⟩,(R u126 Z3195 126),Z4974⟩,⟨⟨Z986,(R (R Z5833 u117 117) u124 124),Z986,Z986⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7632,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3458,(R (R Z5133 u84 84) u100 100)⟩⟩,⟨⟨⟨Z259,(R Z5344 u90 90),Z259,Z259⟩,⟨(R Z1364 u28 28),Z6200,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u56 Z2667 56),Z3780⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5495 u117 117),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u1 Z1663 1),Z6472,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u56 Z2902 56) u64 64),(R Z4413 u124 124)⟩,⟨⟨(R u76 Z796 76),(R (R Z5664 u100 100) u106 106),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1937,(R Z6808 u28 28),Z1937,Z1937⟩,(R u63 Z3229 63),(R Z5010 u124 124)⟩,⟨⟨Z1079,Z5942,Z1079,Z1079⟩,⟨Z2346,(R Z7834 u104 104),Z2346,Z2346⟩,Z3534,(R (R (R Z5176 u84 84) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5233 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1124,Z6004,Z1124,Z1124⟩,(R u57 Z2512 57),Z3616⟩,⟨⟨(R u7 Z337 7),(R Z5391 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6296,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2723,Z3837⟩,⟨⟨Z632,(R (R Z5544 u106 106) u112 112),Z632,Z632⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z6538 u28 28),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u121 Z2959 121),(R Z4908 u84 84)⟩,⟨⟨Z878,(R Z5730 u124 124),Z878,Z878⟩,⟨(R u7 Z1995 7),Z7200,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3341,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5292 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,Z6056,Z1193,Z1193⟩,Z2589,Z3663⟩,⟨⟨(R u65 Z424 65),(R Z5424 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1554,(R Z6364 u28 28),Z1554,Z1554⟩,(R u62 (R u56 Z2786 56) 62),Z3877⟩,⟨⟨Z679,(R (R Z5582 u117 117) u124 124),Z679,Z679⟩,⟨Z1828,Z6602,Z1828,Z1828⟩,(R u63 (R u57 Z3031 57) 63),Z4953⟩,⟨⟨(R Z943 u23 23),(R (R Z5775 u106 106) u117 117),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u57 Z2100 57),(R Z7552 u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3422,(R (R Z5108 u84 84) u112 112)⟩⟩,⟨⟨⟨Z157,(R (R Z5325 u90 90) u124 124),Z157,Z157⟩,⟨(R u121 Z1276 121),Z6128,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2647,Z3738⟩,⟨⟨(R Z519 u43 43),(R Z5460 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1637,Z6428,Z1637,Z1637⟩,(R u63 Z2842 63),(R Z4121 u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z5630 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1902,(R Z6680 u104 104),Z1902,Z1902⟩,(R u126 Z3200 126),(R Z4981 u106 106)⟩,⟨⟨Z1023,(R (R (R Z5848 u112 112) u117 117) u124 124),Z1023,Z1023⟩,⟨(R u107 Z2241 107),(R (R Z7743 u28 28) u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3498,(R Z5142 u84 84)⟩⟩,⟨⟨⟨Z269,(R (R Z5348 u90 90) u117 117),Z269,Z269⟩,⟨Z1373,Z6224,Z1373,Z1373⟩,(R u56 Z2673 56),Z3786⟩,⟨⟨(R u76 Z586 76),(R (R Z5504 u117 117) u124 124),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1692 65),Z6488,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2935 57),(R Z4453 u117 117)⟩,⟨⟨(R u1 Z821 1),(R (R Z5680 u100 100) u112 112),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1957,(R (R Z6843 u28 28) u104 104),Z1957,Z1957⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5029 u112 112)⟩,⟨⟨Z1088,Z5960,Z1088,Z1088⟩,(R u126 Z2394 126),Z3566,(R (R Z5185 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5254 u100 100) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1128,Z6020,Z1128,Z1128⟩,(R u121 Z2535 121),Z3620⟩,⟨⟨(R u7 Z341 7),(R (R Z5397 u90 90) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1490,(R Z6310 u28 28),Z1490,Z1490⟩,Z2731,Z3859⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5560,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1765,(R (R Z6552 u28 28) u104 104),Z1765,Z1765⟩,(R u121 Z2963 121),(R (R Z4919 u84 84) u124 124)⟩,⟨⟨Z909,(R Z5739 u117 117),Z909,Z909⟩,⟨(R u56 Z2036 56),(R Z7254 u28 28),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3355,(R (R Z5080 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5301 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u56 Z1200 56),Z6074,(R u56 Z1200 56),(R u56 Z1200 56)⟩,Z2608,Z3677⟩,⟨⟨Z446,Z5432,Z446,Z446⟩,⟨(R u63 Z1566 63),Z6394,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u62 Z2792 62),Z3881⟩,⟨⟨Z689,(R Z5598 u106 106),Z689,Z689⟩,⟨Z1837,Z6622,Z1837,Z1837⟩,(R u121 (R u107 Z3060 107) 121),(R Z4959 u112 112)⟩,⟨⟨Z971,(R (R (R Z5784 u106 106) u117 117) u124 124),Z971,Z971⟩,⟨(R u121 Z2126 121),(R Z7588 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3428,(R (R Z5117 u84 84) u106 106)⟩⟩,⟨⟨⟨Z164,(R (R Z5330 u90 90) u106 106),Z164,Z164⟩,⟨Z1296,Z6168,Z1296,Z1296⟩,Z2656,Z3757⟩,⟨⟨(R u76 Z573 76),(R (R Z5471 u106 106) u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1649,Z6442,Z1649,Z1649⟩,(R u56 Z2884 56),(R (R Z4307 u90 90) u124 124)⟩,⟨⟨Z762,(R Z5639 u117 117),Z762,Z762⟩,⟨(R (R Z1922 u69 69) u117 117),Z6708,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u126 Z3204 126),Z4986⟩,⟨⟨(R Z1046 u23 23),(R (R Z5864 u117 117) u124 124),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2313,(R Z7766 u28 28),Z2313,Z2313⟩,Z3505,(R (R Z5151 u84 84) u106 106)⟩⟩,⟨⟨⟨Z292,(R (R (R Z5359 u90 90) u100 100) u117 117),Z292,Z292⟩,⟨Z1390,Z6244,Z1390,Z1390⟩,(R u56 Z2678 56),Z3803⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z5515,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u65 Z1704 65),Z6502,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2945 57),(R Z4633 u117 117)⟩,⟨⟨(R u65 Z840 65),(R (R Z5694 u100 100) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1972 u104 104),Z6861,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3319,(R Z5037 u112 112)⟩,⟨⟨(R Z1098 u30 30),Z5974,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u63 Z2411 63),Z3572,(R Z5200 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24376 ok24376)
