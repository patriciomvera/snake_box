import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s36004 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 936849889374634032) (lf 57349)) (node (lf 8265006124671624773784) (lf 1116976278525526040) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 125908377215173) (lf 981884781439172662) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041039229092) (lf 1103496268921569316) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 95118293082253) (lf 702645106632753163) (lf 95118293082253) (lf 95118293082253)) (node (lf 58826892337187) (lf 8412670146501176623132) (lf 58826892337187) (lf 58826892337187)) (node (lf 981896882577490058) (lf 954873079279550536) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 130307430383788) (lf 1130534361642156102) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1946361877) (lf 100062672109579) (lf 1946361877) (lf 1946361877)) (node (lf 864788446912544912) (lf 109959619084328) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 9150621005030519259220) (lf 1728595) (lf 1728595)) (node (lf 25233924200) (lf 936849886958714892) (lf 25233924200) (lf 25233924200))) (node (node (lf 18143888236557) (lf 9150287705672744402968) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956063) (lf 8486421102795223040044) (lf 69823350956063) (lf 69823350956063)) (node (lf 1126020317460381850) (lf 1130496974890811412) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293463) (lf 8781532967083465801750) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3211615) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 7379472334386467536924) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106405347334) (lf 7822320312737077985344) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407277777063) (lf 1130531060959739942) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 647215) (lf 954848892238331932) (lf 647215) (lf 647215)) (node (lf 1351104630041640972) (lf 1026906484061798428) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886871693) (lf 1035937872572366920) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407076245678) (lf 6051198665889813790732) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1237015) (lf 981896878281670732) (lf 1237015) (lf 1237015)) (node (lf 1396180759362191382) (lf 1026940568519524392) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 14295802005) (lf 1117012562409242714) (lf 14295802005) (lf 14295802005)) (node (lf 2007229) (lf 7674539170375017906196) (lf 2007229) (lf 2007229))) (node (node (lf 1302559) (lf 7822194189957278826520) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 8412724198492798189612) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913153249393756454942) (lf 1130496975025029142) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227943) (lf 828752502127362080) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3391851) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 8486322014807327686684) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147973) (lf 8486457142587358347328) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500755045) (lf 1130512369932877872) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957261) (lf 112155286634503) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 1026915279751708712) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 981896876067078220) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 8559964867118130970636) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 1008926172627337306) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651925158) (lf 136347495776296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1745049) (lf 1117018059967381604) (lf 1745049) (lf 1745049)) (node (lf 3227907) (lf 855785094202769428) (lf 3227907) (lf 3227907))) (node (node (lf 12819095707) (lf 8412580072309605793816) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595545776) (lf 7527136373262611120182) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321425) (lf 138001058578458) (lf 15101321425) (lf 15101321425)) (node (lf 3244337) (lf 7674737335355692335136) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138699) (lf 3408249) (lf 1138699) (lf 1138699)) (node (lf 127005875298467) (lf 8043681221830785957916) (lf 127005875298467) (lf 127005875298467)) (node (lf 1908937) (lf 1026926276613275712) (lf 1908937) (lf 1908937)) (node (lf 136904835916005) (lf 134706147819630) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1812111379) (lf 954857688331354156) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 918839882200645672) (lf 16040452263) (lf 16040452263)) (node (lf 6510223437) (lf 1117004866230616140) (lf 6510223437) (lf 6510223437)) (node (lf 8523817079) (lf 8560027917512914272268) (lf 8523817079) (lf 8523817079))) (node (node (lf 1515673) (lf 1117019160754192486) (lf 1515673) (lf 1515673)) (node (lf 21072691242) (lf 7822284272944942678060) (lf 21072691242) (lf 21072691242)) (node (lf 1117015867118911640) (lf 1130500272888872972) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3244301) (lf 8560009908611962896406) (lf 3244301) (lf 3244301))) (node (node (lf 87046201075363972919820304) (lf 8486457120597125791768) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1613893) (lf 7822338321638029361206) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 1130511269347491872) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 828755801064947750) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3244363) (lf 1071961177267748926) (lf 548875)) (node (lf 1335331) (lf 819740897712603164) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 1008906379203444790) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1130534359360454692) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 83569997447179) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884478223274941366282) (lf 954848891365916700) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436448843) (lf 8412697192288196706376) (lf 5436448843) (lf 5436448843)) (node (lf 7449960527) (lf 1130531063375659082) (lf 7449960527) (lf 7449960527))) (node (node (lf 86321931657363) (lf 954868679756480519) (lf 86321931657363) (lf 86321931657363)) (node (lf 105564995944592) (lf 1026932871938015272) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698586323) (lf 1117009264277127252) (lf 14698586323) (lf 14698586323)) (node (lf 141303956185273) (lf 7674737324360576057356) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1946378253) (lf 864774695634141208) (lf 1946378253) (lf 1946378253)) (node (lf 69823216672815) (lf 8043735273822407524396) (lf 69823216672815) (lf 69823216672815)) (node (lf 745549) (lf 138001058529300) (lf 745549) (lf 745549)) (node (lf 3195163) (lf 8560289131788860375062) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1089541) (lf 3342687) (lf 1089541) (lf 1089541)) (node (lf 55528088969251) (lf 8264916049926136627228) (lf 55528088969251) (lf 55528088969251)) (node (lf 127007486189767) (lf 900825487046672448) (lf 127007486189767) (lf 127007486189767)) (node (lf 127008828350631) (lf 1130507971483648042) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433745) (lf 85769020735499) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 9150620974244193681436) (lf 95119232770189) (lf 95119232770189)) (node (lf 936861435992506508) (lf 109959619362888) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7047094321) (lf 828743704692031500) (lf 7047094321) (lf 7047094321))) (node (node (lf 10256632915856673923078) (lf 1117004865827602439) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015777091751) (lf 1026943867054456872) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728663) (lf 1026943867457142880) (lf 1728663) (lf 1728663)) (node (lf 1720444884563640414) (lf 7231844334202947633172) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375612447) (lf 774702705905336344) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389089) (lf 1008900882987483180) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195727) (lf 1130512368188047382) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457321) (lf 8781415878990712094752) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221798021) (lf 3211631) (lf 13221798021) (lf 13221798021)) (node (lf 125355399856260) (lf 7379562406379015110684) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027399367) (lf 8265123235300205346880) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755017) (lf 1103509463866605616) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187981) (lf 116557561364520) (lf 1187981) (lf 1187981)) (node (lf 7449468971) (lf 94566456066088) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 8486511192379956658252) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 6272586616372495335436) (lf 2023603) (lf 2023603))) (node (node (lf 101715631349911) (lf 1117012563684425818) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653868811560468630) (lf 7379517379178834346028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2040009) (lf 126452293779558) (lf 2040009) (lf 2040009)) (node (lf 3293443) (lf 8560145015501272629268) (lf 3293443) (lf 3293443))) (node (node (lf 14966841503) (lf 7527172385566955733016) (lf 14966841503) (lf 14966841503)) (node (lf 9445602263833815416992) (lf 8412580088802280210486) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15101206689) (lf 1130514567479771162) (lf 15101206689) (lf 15101206689)) (node (lf 3424565) (lf 8560289137286418513952) (lf 3424565) (lf 3424565)))) (node (node (node (lf 614411) (lf 3506553) (lf 614411) (lf 614411)) (node (lf 126456052375714) (lf 9150485866255372320796) (lf 126456052375714) (lf 126456052375714)) (node (lf 58829979623499) (lf 105561572851776) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108541542600) (lf 1130514569895690302) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10403094675) (lf 94567328989228) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622125) (lf 1026926274868150312) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912858317001) (lf 981901274113589332) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523800631) (lf 6494019602851450667020) (lf 8523800631) (lf 8523800631))) (node (node (lf 6107160603) (lf 9329164394) (lf 6107160603) (lf 6107160603)) (node (lf 12953559213) (lf 864785693569187884) (lf 12953559213) (lf 12953559213)) (node (lf 6107586635) (lf 1130512367516958732) (lf 6107586635) (lf 6107586635)) (node (lf 3162383) (lf 828753600967917590) (lf 3162383) (lf 3162383))) (node (node (lf 123705863954589) (lf 8265123213309972791320) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 918834386655871030) (lf 55531042054213) (lf 55531042054213)) (node (lf 55531981545509) (lf 1130525562998865952) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440961) (lf 891813892429758502) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 1071965575314260038) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 954848888546983964) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 9150611981338590085174) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 138001058676774) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7526974222789667537028) (lf 85771235426332) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95668988559498) (lf 981870487788011548) (lf 95668988559498) (lf 95668988559498)) (node (lf 5167996941) (lf 8412724213885960978504) (lf 5167996941) (lf 5167996941)) (node (lf 8523735087) (lf 1130531063778312272) (lf 8523735087) (lf 8523735087))) (node (node (lf 117108525703317) (lf 1116998268757737483) (lf 117108525703317) (lf 117108525703317)) (node (lf 2523172) (lf 981901273039798312) (lf 2523172) (lf 2523172)) (node (lf 1728707) (lf 9150593986731289870426) (lf 1728707) (lf 1728707)) (node (lf 2056411) (lf 8560289126291302236172) (lf 2056411) (lf 2056411))) (node (node (lf 88521223397525) (lf 1008889885857480728) (lf 88521223397525) (lf 88521223397525)) (node (lf 864796144030826654) (lf 954857686116761644) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 794653) (lf 1130525562193559572) (lf 794653) (lf 794653)) (node (lf 3178785) (lf 7010483408616565243930) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483200005) (lf 3391845) (lf 2483200005) (lf 2483200005)) (node (lf 55528357437477) (lf 774704906270769180) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035941177416278210) (lf 8412634137495366893632) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 9076870068535266394310) (lf 1130517867088445482) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695883) (lf 85770362912779) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486564) (lf 1116978477951549468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 8412670172889455689804) (lf 1695823) (lf 1695823)) (node (lf 202317119488048) (lf 7453151215494289850380) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 12282159251) (lf 1008922874092453972) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 123153758814248) (lf 135802102669479) (lf 135802102669479)) (node (lf 1630359) (lf 9150621011627589025888) (lf 1630359) (lf 1630359)) (node (lf 17249018081) (lf 8560009907512451268628) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228112407) (lf 7379517368183718068248) (lf 4228112407) (lf 4228112407)) (node (lf 106115557171377) (lf 1026915281496997932) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967070879) (lf 1103509462121775126) (lf 14967070879) (lf 14967070879)) (node (lf 3309867) (lf 855785095008075808) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10268844165) (lf 3441009) (lf 10268844165) (lf 10268844165)) (node (lf 56628003282983) (lf 8265006121918684200988) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027399365) (lf 8412724209487914467392) (lf 14027399365) (lf 14027399365)) (node (lf 7047258153) (lf 134703329247300) (lf 7047258153) (lf 7047258153))) (node (node (lf 1319057) (lf 7113867271) (lf 1319057) (lf 1319057)) (node (lf 11879702699) (lf 954863182198259752) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 1026932872340865100) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 6272613637970259607564) (lf 1859795) (lf 1859795))) (node (node (lf 12416393367) (lf 1035951068926492768) (lf 12416393367) (lf 12416393367)) (node (lf 136902151184537) (lf 8264961094718503436332) (lf 136902151184537) (lf 136902151184537)) (node (lf 16711950549) (lf 1130484879725854732) (lf 16711950549) (lf 16711950549)) (node (lf 3416479) (lf 7674755343157132083220) (lf 3416479) (lf 3416479))) (node (node (lf 53328528793625) (lf 900803495471939608) (lf 53328528793625) (lf 53328528793625)) (node (lf 5033746499) (lf 7527172402059630149686) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 1130534358689366042) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 7010528450110397169700) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1663115) (lf 3416479) (lf 1663115) (lf 1663115)) (node (lf 57727112241189) (lf 8265060165114212745244) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385855918090) (lf 8265060189303468556360) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 1130534361105285182) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013723795) (lf 918834388870463542) (lf 12013723795) (lf 12013723795)) (node (lf 3288703017) (lf 918844280247222312) (lf 3288703017) (lf 3288703017)) (node (lf 123709085556881) (lf 8486511196778003169364) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130743) (lf 8781415867995595816972) (lf 16712130743) (lf 16712130743))) (node (node (lf 120407060603027) (lf 7084252369413516525592) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 8412616112101741101100) (lf 1564735) (lf 1564735)) (node (lf 52232909905947) (lf 1103509461450686476) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 7674638250666331865110) (lf 3293455) (lf 3293455))) (node (node (lf 123705863938201) (lf 8412724187497681911832) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111478853827) (lf 8265096208204882935862) (lf 117111478853827) (lf 117111478853827)) (node (lf 1603336999258325028) (lf 1130496975964553252) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178821) (lf 1044936279760633894) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 1071984267011932264) (lf 1597573)) (node (lf 11476983971) (lf 85769020833820) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1035927978309894198) (lf 1630279) (lf 1630279)) (node (lf 128108608643271) (lf 1130514568285077542) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385041) (lf 864776894657298443) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 8486511165991677591580) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 8486529204579442917448) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040902862) (lf 1130534363923857512) (lf 16040902862) (lf 16040902862))) (node (node (lf 954848893111279762) (lf 1035937874786959432) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1499191) (lf 116555346772008) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1026940570264436826) (lf 1744981) (lf 1744981)) (node (lf 2105589) (lf 6125012668180596998164) (lf 2105589) (lf 2105589))) (node (node (lf 846764701413228692) (lf 1116976278524985368) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 864796144030826654) (lf 8412697176895033917484) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12839366270349736509468) (lf 1130488178931875862) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3326241) (lf 6493992588950267789338) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1220741) (lf 3359079) (lf 1220741) (lf 1220741)) (node (lf 6778363941) (lf 7822239228152575868956) (lf 6778363941) (lf 6778363941)) (node (lf 57729796874311) (lf 918839885556187200) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 1130534359763107882) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927837191354318986) (lf 94567328481320) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 8707709976289488437388) (lf 918828887084204072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449747535) (lf 954875279644983372) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 8781316788803793485836) (lf 2023669) (lf 2023669))) (node (node (lf 18143619768341) (lf 116556688949255) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 125352782102568) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568218308758) (lf 1117015861346893920) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3162371) (lf 6494019607249497178132) (lf 3162371) (lf 3162371))) (node (node (lf 10805829783) (lf 7379562404179991855128) (lf 10805829783) (lf 10805829783)) (node (lf 141300197695665) (lf 1116987273641803820) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338081) (lf 1130493676758532122) (lf 6510338081) (lf 6510338081)) (node (lf 3457325) (lf 7305766425083811184672) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13422952580) (lf 3359091) (lf 13422952580) (lf 13422952580)) (node (lf 88859811084653856798556166) (lf 9150449837458353291292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 1008911878103760960) (lf 15638012101) (lf 15638012101)) (node (lf 8121032777) (lf 138002669437008) (lf 8121032777) (lf 8121032777))) (node (node (lf 14027071633) (lf 136348770959400) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 100062672109608) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 9150621000632472748108) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 8560009903114404757516) (lf 2040053) (lf 2040053))) (node (node (lf 12416393365) (lf 123153758814219) (lf 12416393365) (lf 12416393365)) (node (lf 136351858475160) (lf 9150404810258172526636) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711852185) (lf 1103472078054785036) (lf 16711852185) (lf 16711852185)) (node (lf 3547567) (lf 5903651740395191353366) (lf 3547567) (lf 3547567))) (node (node (lf 35736342700049) (lf 9150503878454858579992) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235326147) (lf 8412616117599299239990) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 1130500274231050272) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 8560081973902582349860) (lf 3359035) (lf 3359035)))) (node (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1333122667527872550) (lf 9150503880653881835548) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 120410416439491) (lf 918844283602698312) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630361895557480490) (lf 1130517868967493702) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7748434236364146507923) (lf 1008906378532012043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477585) (lf 1026930672914726952) (lf 4362477585) (lf 4362477585)) (node (lf 941365585509941392) (lf 1026937270387376212) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2039929) (lf 8781442889593360089100) (lf 2039929) (lf 2039929))) (node (node (lf 981870491076804746) (lf 8264843990133075312664) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8523358271) (lf 7822338316140471222316) (lf 8523358271) (lf 8523358271)) (node (lf 120410684874907) (lf 1130491477332590612) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 891813891356016662) (lf 3162391) (lf 3162391))) (node (node (lf 123708011454617) (lf 9150611964845915668504) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377182403) (lf 954863185017077814) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 1130507971080994852) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211591) (lf 8560081977201117233194) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548871) (lf 3457353) (lf 1044936280431722544) (lf 548871)) (node (lf 8265006124671624773776) (lf 83571340296216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111478853765) (lf 9150566945342316298294) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003056068993060733092) (lf 1130517866685792292) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 112710479126669) (lf 900803493189844999) (lf 112710479126669) (lf 112710479126669)) (node (lf 7181017131) (lf 8486457122796149047324) (lf 7181017131) (lf 7181017131)) (node (lf 981897982089117834) (lf 9150539933640156676168) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 1130517869235929162) (lf 1957999) (lf 1957999))) (node (node (lf 5704458261) (lf 100064887128118) (lf 5704458261) (lf 5704458261)) (node (lf 105564995961004) (lf 954875276826345512) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107603027) (lf 1035944470984310868) (lf 6107603027) (lf 6107603027)) (node (lf 141303956300009) (lf 1044936278015803404) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 2214830107) (lf 702645113209454616) (lf 2214830107) (lf 2214830107)) (node (lf 4228309039) (lf 918828889097732140) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956382669815962) (lf 1103478675661520916) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326231) (lf 8560199059796312801302) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3244383) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 7527046286976412385308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 8412616123096857378880) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805324288199) (lf 1130534359494672422) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81605370723245044590002182) (lf 981870490002604060) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 9150611967044938924060) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130306155323589) (lf 9150620998433449492552) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449944145) (lf 6124985642184786214924) (lf 7449944145) (lf 7449944145))) (node (node (lf 84022336846697872777953286) (lf 1008918473160097799) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091763) (lf 119853881704488) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098995421161226388) (lf 119855224012890) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1941693) (lf 6272613642368306118676) (lf 1941693) (lf 1941693))) (node (node (lf 2214846491) (lf 8264916047727113371672) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028256) (lf 8486511174787770613804) (lf 175926223028256) (lf 175926223028256)) (node (lf 105785658228184424664121374) (lf 1130500273559961622) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260711) (lf 8560027928508030550048) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3441003) (lf 13221601413) (lf 13221601413)) (node (lf 94569074278532) (lf 819740901202378780) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512069) (lf 954868681233039424) (lf 13490512069) (lf 13490512069)) (node (lf 8121032807) (lf 1130514568956166192) (lf 8121032807) (lf 8121032807))) (node (node (lf 3288604689) (lf 112155286634507) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 1035922479140667432) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 9150566957436944203852) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 8781325796003048243212) (lf 2056439) (lf 2056439))) (node (node (lf 101715094462613) (lf 1035947770391609434) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925142) (lf 8456585256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843401) (lf 125352782151780) (lf 1843401) (lf 1843401)) (node (lf 3252619) (lf 882806691967041556) (lf 3252619) (lf 3252619))) (node (node (lf 14966579355) (lf 864774698452910104) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595545760) (lf 7822284278442500816950) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101321377) (lf 1130507970409906202) (lf 15101321377) (lf 15101321377)) (node (lf 3260721) (lf 8781541979780278698016) (lf 3260721) (lf 3260721)))) (node (node (node (lf 106507) (lf 3424633) (lf 106507) (lf 106507)) (node (lf 127005875364007) (lf 8265042150715703230492) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 1035933474525855808) (lf 1663051) (lf 1663051)) (node (lf 128108608659657) (lf 138004682702958) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5570207763) (lf 981879282806915079) (lf 5570207763) (lf 5570207763)) (node (lf 16040583343) (lf 954868679756480552) (lf 16040583343) (lf 16040583343)) (node (lf 6510223433) (lf 8265123246295321624660) (lf 6510223433) (lf 6510223433)) (node (lf 8121147495) (lf 6272640659568023879692) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 136347495776267) (lf 1269787) (lf 1269787)) (node (lf 21072691226) (lf 8043645201829859950636) (lf 21072691226) (lf 21072691226)) (node (lf 1794139) (lf 134702523580428) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 6272631657866327261206) (lf 3260685) (lf 3260685))) (node (node (lf 87046201075363972919787536) (lf 954846691000483864) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55530236715075) (lf 8043699250522946633782) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007331) (lf 1130512368859136032) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 828759099599880230) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3260747) (lf 909834889216999492) (lf 286739)) (node (lf 2617548835) (lf 864776894657396764) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 9150593966940080570422) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616135) (lf 1130496976098770982) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552835717) (lf 83572212711448) (lf 112711552835717) (lf 112711552835717)) (node (lf 783720904639398026) (lf 8265123215508996046876) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921869) (lf 981894677043822664) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960495) (lf 1130534361910591562) (lf 7449960495) (lf 7449960495))) (node (node (lf 117108257235091) (lf 954868679756480523) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388643) (lf 112157300195368) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 8412724223781565628506) (lf 14295916739) (lf 14295916739)) (node (lf 17249018041) (lf 8781541968785162420236) (lf 17249018041) (lf 17249018041))) (node (node (lf 18143888187405) (lf 918817891967893528) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216672799) (lf 8265096202707324796972) (lf 69823216672799) (lf 69823216672799)) (node (lf 745501) (lf 1130507970007253012) (lf 745501) (lf 745501)) (node (lf 3244315) (lf 6125039693076896153626) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 3020202019) (lf 8412490002516081475612) (lf 3020202019) (lf 3020202019)) (node (lf 15503794375) (lf 7822338327135587500096) (lf 15503794375) (lf 15503794375)) (node (lf 135805726941351) (lf 1130511270018580522) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695889) (lf 85771235967004) (lf 1695889) (lf 1695889)) (node (lf 97318390243469) (lf 1035913684658733084) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027697804) (lf 1117002667207360584) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 202317522337872) (lf 7010429357724455305228) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 10256632915856606773254) (lf 1117004865827602443) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091735) (lf 1035951066443415592) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827015) (lf 9150612004428334268512) (lf 1827015) (lf 1827015)) (node (lf 1720444884563640382) (lf 7305631310497920057364) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2080595991) (lf 9150359763266782461976) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744825) (lf 8486529189186280128556) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025195679) (lf 1130514567211335702) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 828759099197227040) (lf 3195179) (lf 3195179)))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 1026915284114751620) (lf 7527136358968959959068) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638012103) (lf 8412697187890150195264) (lf 15638012103) (lf 15638012103)) (node (lf 66527500754985) (lf 1130534360165761072) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10805715085) (lf 119856096297000) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 864791188308672552) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 1008918473831350348) (lf 14966989007) (lf 14966989007)) (node (lf 2056419) (lf 828747003226963980) (lf 2056419) (lf 2056419))) (node (node (lf 10805780631) (lf 119856096591962) (lf 10805780631) (lf 10805780631)) (node (lf 106115288719513) (lf 7527091331768779194412) (lf 106115288719513) (lf 106115288719513)) (node (lf 1646745) (lf 1117019159881777254) (lf 1646745) (lf 1646745)) (node (lf 3318163) (lf 7305793440084505690132) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627843104918) (lf 8265042148516679974936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4765294659) (lf 864791191127326774) (lf 4765294659) (lf 4765294659)) (node (lf 17248821409) (lf 1130517866014703642) (lf 17248821409) (lf 17248821409)) (node (lf 3473717) (lf 6272640672762163413028) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1155211) (lf 3539321) (lf 1155211) (lf 1155211)) (node (lf 126456052433063) (lf 900805695837372444) (lf 126456052433063) (lf 126456052433063)) (node (lf 58829979639883) (lf 1116998269160849472) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355080093896) (lf 1130517868430622782) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 12013707411) (lf 1116987273641295883) (lf 12013707411) (lf 12013707411)) (node (lf 3288719401) (lf 105560230330408) (lf 3288719401) (lf 3288719401)) (node (lf 123709085573325) (lf 9150566961834990714964) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798647) (lf 828755799320117260) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590831888008332066826) (lf 136347898544139) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559197) (lf 9150449846254446313516) (lf 12953559197) (lf 12953559197)) (node (lf 6107586587) (lf 1130514566540247052) (lf 6107586587) (lf 6107586587)) (node (lf 3211535) (lf 6494019608349008805910) (lf 3211535) (lf 3211535))) (node (node (lf 106113677910169) (lf 8412697165899917639704) (lf 106113677910169) (lf 106113677910169)) (node (lf 55531042086981) (lf 9150503894947532996662) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 1103509462792863776) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473729) (lf 909828290939273254) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1044946176573243466) (lf 1138821)) (node (lf 11476967587) (lf 981870486713860124) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 1026920779055136822) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 1130507971215212582) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7527046280383705464964) (lf 774704907143184412) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 9150566931048665137180) (lf 1417261) (lf 1417261)) (node (lf 5436448837) (lf 1008916274808094792) (lf 5436448837) (lf 5436448837)) (node (lf 69826438324327) (lf 1130534362313244752) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117108257235077) (lf 1116998270033264704) (lf 117108257235077) (lf 117108257235077)) (node (lf 2523156) (lf 1008922871206674472) (lf 2523156) (lf 2523156)) (node (lf 1728659) (lf 1008926171754922074) (lf 1728659) (lf 1728659)) (node (lf 2105595) (lf 5682272796012252938260) (lf 2105595) (lf 2105595))) (node (node (lf 88521223397517) (lf 1026904284635398168) (lf 88521223397517) (lf 88521223397517)) (node (lf 105565935550638) (lf 9150539918246993887276) (lf 105565935550638) (lf 105565935550638)) (node (lf 696397) (lf 1103509461987557396) (lf 696397) (lf 696397)) (node (lf 3211553) (lf 7674566195271317061658) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630683653) (lf 3424613) (lf 4630683653) (lf 4630683653)) (node (lf 2751766533) (lf 7084369465202851627036) (lf 2751766533) (lf 2751766533)) (node (lf 1646665) (lf 8486421113790339317824) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 1130525563669954602) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433759) (lf 85771236130844) (lf 1433759) (lf 1433759)) (node (lf 8707655931444491223180) (lf 819749693805658152) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465227) (lf 8486457149184428113996) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 7674512144379207122956) (lf 974947) (lf 974947))) (node (node (lf 12282224791) (lf 116557561544788) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841255) (lf 1035953265466703912) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023575) (lf 1035951068054077536) (lf 2023575) (lf 2023575)) (node (lf 17249018049) (lf 828752501322055700) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375596055) (lf 8412535036313332006936) (lf 6375596055) (lf 6375596055)) (node (lf 106115557171361) (lf 1035922479409578028) (lf 106115557171361) (lf 106115557171361)) (node (lf 1008928926708908190) (lf 1130531059885998102) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375405) (lf 882806692772347936) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13490135185) (lf 3457393) (lf 13490135185) (lf 13490135185)) (node (lf 56628540153895) (lf 8412580074508629049372) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 8486511185782886891584) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738633) (lf 134703463465030) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1450129) (lf 7113867275) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 1008906378532012072) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 9150611993433217990732) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 6493974566855176880140) (lf 1859763) (lf 1859763))) (node (node (lf 10805780629) (lf 123152416636939) (lf 10805780629) (lf 10805780629)) (node (lf 105565532897432) (lf 8412535047308448284716) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101239449) (lf 1130485979237498892) (lf 15101239449) (lf 15101239449)) (node (lf 3449251) (lf 8781587009179482718228) (lf 3449251) (lf 3449251))) (node (node (lf 35736342732825) (lf 9150485864056349065240) (lf 35736342732825) (lf 35736342732825)) (node (lf 13356277955) (lf 7822320307239519846454) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 1130493677161185312) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 8560054952304818077732) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 57727649128487) (lf 8412634117704157593628) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291233317385788735498) (lf 8412634141893413404744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098570) (lf 1103509465208782916) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14161207443) (lf 954863185889493046) (lf 14161207443) (lf 14161207443)) (node (lf 4362477613) (lf 954873077803057192) (lf 4362477613) (lf 4362477613)) (node (lf 123709085524113) (lf 1008922871877861460) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023655) (lf 828759097855049740) (lf 2023655) (lf 2023655))) (node (node (lf 711654513434574986) (lf 7379400274593406222360) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362592311) (lf 900814490588217388) (lf 4362592311) (lf 4362592311)) (node (lf 52232909840411) (lf 1130534357749841932) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 8781442895090918227990) (lf 3326223) (lf 3326223))) (node (node (lf 106113677893777) (lf 9150593950447406153752) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571876035) (lf 8412670160794827784246) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603338648727093284) (lf 1130500274499485732) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3195205) (lf 1071957877524906022) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 8781541999571487998020) (lf 1204363)) (node (lf 12013854883) (lf 1116978477548240924) (lf 12013854883) (lf 12013854883)) (node (lf 12027628456416746422278) (lf 1116992771199942710) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 128108608643239) (lf 1130517866820010022) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 253963) (lf 900805692213133319) (lf 253963) (lf 253963)) (node (lf 26941055082509) (lf 1008892085552283676) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 1026930673317609544) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040902830) (lf 5534689831825006821388) (lf 16040902830) (lf 16040902830))) (node (node (lf 954846693886673028) (lf 1117002668079775816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307581975) (lf 1117009263874179112) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933445) (lf 1035947768177016922) (lf 5704933445) (lf 5704933445)) (node (lf 2105581) (lf 6272586620770541846548) (lf 2105581) (lf 2105581))) (node (node (lf 846764701413228684) (lf 83571339755544) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 105015575691422) (lf 981879283881033772) (lf 105015575691422) (lf 105015575691422)) (node (lf 1826911) (lf 1130491477466808342) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 828753601236353050) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1351813) (lf 3424615) (lf 1351813) (lf 1351813)) (node (lf 6778298373) (lf 8043600157037493141532) (lf 6778298373) (lf 6778298373)) (node (lf 57729796874309) (lf 8043735284817523802176) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870067985174806694) (lf 134702523875376) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 100064886702120) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 954857684640038952) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 8265123241897275113548) (lf 5302214727) (lf 5302214727)) (node (lf 2056437) (lf 5682272791614206427148) (lf 2056437) (lf 2056437))) (node (node (lf 153933305790484) (lf 116556688949259) (lf 153933305790484) (lf 153933305790484)) (node (lf 135802505322647) (lf 126450951569448) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843413) (lf 1035953265735155812) (lf 1843413) (lf 1843413)) (node (lf 3187075) (lf 8781415872393642328084) (lf 3187075) (lf 3187075))) (node (node (lf 12819112095) (lf 7527136356769936703512) (lf 12819112095) (lf 12819112095)) (node (lf 141300197695649) (lf 94566456573996) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332689952801) (lf 1130494776270176282) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522861) (lf 7674701306558673305632) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13423018116) (lf 3391859) (lf 13423018116) (lf 13423018116)) (node (lf 88859811120685952419553286) (lf 864776898818342940) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638077641) (lf 8486529200181396406336) (lf 15638077641) (lf 15638077641)) (node (lf 8121032745) (lf 138003608961118) (lf 8121032745) (lf 8121032745))) (node (node (lf 14027202705) (lf 8456044551) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 1116992771199516712) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 1035940072937799756) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 8781370831999322030092) (lf 2007269) (lf 2007269))) (node (node (lf 12416458905) (lf 1117018059967332363) (lf 12416458905) (lf 12416458905)) (node (lf 1116998273120780440) (lf 819749698637578284) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101141145) (lf 1130493675819008012) (lf 15101141145) (lf 15101141145)) (node (lf 3383707) (lf 6051225692985136201750) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293657) (lf 918817895323631640) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624729795) (lf 900819988146356278) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 134702523744288) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 1044936279626416164) (lf 3391803) (lf 3391803)))) (node (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1333122667527872548) (lf 918820094346887196) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 8043708269824413548682) (lf 8043735289215570313288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676941) (lf 1130525565549002822) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 1008906381418037302) (lf 1220629) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 1035937872303685672) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1008921229322190992) (lf 9150611997831264501844) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 206716307161192) (lf 882806691430170636) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 981871590588432522) (lf 8412417942723020161048) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356211759) (lf 8043699245025388494892) (lf 35738356211759) (lf 35738356211759)) (node (lf 1126021967331868874) (lf 1103472078591655956) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211543) (lf 936849887629803542) (lf 3211543) (lf 3211543))) (node (node (lf 123708011454609) (lf 1026904286380720152) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747322053) (lf 8265123229802647207990) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108474179749) (lf 1103489671851704356) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227975) (lf 909828291207708714) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155659) (lf 3162443) (lf 891817192172601406) (lf 155659)) (node (lf 8265006124671624741008) (lf 1116976278928293912) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125907571875973) (lf 981884782781349942) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074083391570215076) (lf 1130525563267301412) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552868493) (lf 900803493189845003) (lf 112711552868493) (lf 112711552868493)) (node (lf 7181033515) (lf 954848890023739420) (lf 7181033515) (lf 7181033515)) (node (lf 1679437) (lf 954873080621727816) (lf 1679437) (lf 1679437)) (node (lf 7449960551) (lf 1130525565817438282) (lf 7449960551) (lf 7449960551))) (node (node (lf 5704491029) (lf 1116992772475125814) (lf 5704491029) (lf 5704491029)) (node (lf 97318457409680) (lf 981896874993221672) (lf 97318457409680) (lf 97318457409680)) (node (lf 12470404363979179180050) (lf 1117009263874359380) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 17249018103) (lf 1071957875780075532) (lf 17249018103) (lf 17249018103))) (node (node (lf 15944730714125) (lf 774702701744554008) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341879) (lf 9150503889449974857772) (lf 8523341879) (lf 8523341879)) (node (lf 794715) (lf 1130500273425743892) (lf 794715) (lf 794715)) (node (lf 3490073) (lf 8560226081394077073430) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597603) (lf 3277151) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 7822194192156302082076) (lf 1351717) (lf 1351717)) (node (lf 127007083520195) (lf 900825485704495168) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608413863) (lf 1130500274902138922) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187979) (lf 1026906486276390940) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 1026906485403975708) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 1035937873914544200) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449944113) (lf 6272559594774731063308) (lf 7449944113) (lf 7449944113))) (node (node (lf 10256524826167014998022) (lf 1008918473160097803) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101717107957927) (lf 1117012562409111592) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827027) (lf 1117012562812010586) (lf 1827027) (lf 1827027)) (node (lf 1153058959936815292) (lf 828750302298767380) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 2214846487) (lf 8412490000317058220056) (lf 2214846487) (lf 2214846487)) (node (lf 175926222913568) (lf 1008900881645305900) (lf 175926222913568) (lf 175926222913568)) (node (lf 12913288357382577569822) (lf 138001058545686) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3309863) (lf 828753601639006240) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3457387) (lf 11074183301) (lf 11074183301)) (node (lf 125355869642914) (lf 9150404801462079504412) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027399367) (lf 9150539929242110165056) (lf 14027399367) (lf 14027399367)) (node (lf 7047274569) (lf 1130517867491098672) (lf 7047274569) (lf 7047274569))) (node (node (lf 5436088337) (lf 112159514787880) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 94565113888808) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 981896877409255500) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 6051225687487578062860) (lf 2023651) (lf 2023651))) (node (node (lf 10268893333) (lf 119856096428122) (lf 10268893333) (lf 10268893333)) (node (lf 9076626847213796245654) (lf 136347898544168) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2040033) (lf 1117018060370149476) (lf 2040033) (lf 2040033)) (node (lf 3260675) (lf 936849887495585812) (lf 3260675) (lf 3260675))) (node (node (lf 12819095703) (lf 9150449835259330035736) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933595480224) (lf 8043645207327418089526) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025113761) (lf 1130511268944838682) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375413) (lf 8560226086891635212320) (lf 3375413) (lf 3375413)))) (node (node (node (lf 221195) (lf 3449251) (lf 221195) (lf 221195)) (node (lf 100067236438178) (lf 8412616103305648078876) (lf 100067236438178) (lf 100067236438178)) (node (lf 50033081294923) (lf 9150620994035402981440) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835899593) (lf 1130511271360757822) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812127763) (lf 981879286095626284) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 981890277923356712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436416017) (lf 8412697198885266473044) (lf 5436416017) (lf 5436416017)) (node (lf 8121147447) (lf 828753600296828940) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080612379) (lf 136348770959466) (lf 2080612379) (lf 2080612379)) (node (lf 172627486654490) (lf 8265006130714777223212) (lf 172627486654490) (lf 172627486654490)) (node (lf 6376087627) (lf 138001058463756) (lf 6376087627) (lf 6376087627)) (node (lf 3293453) (lf 828752501456273430) (lf 3293453) (lf 3293453))) (node (node (lf 88521357631641) (lf 9150539907251877609496) (lf 88521357631641) (lf 88521357631641)) (node (lf 46734412161093) (lf 8265060179407863906358) (lf 46734412161093) (lf 46734412161093)) (node (lf 1035953273856082082) (lf 1130514567882424352) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375425) (lf 855785095410728998) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3342667) (lf 1044942878038360132) (lf 548883)) (node (lf 2885984291) (lf 900805692213231644) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 1008906380545622070) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616103) (lf 1130500274633703462) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552966797) (lf 1116976278524854279) (lf 112711552966797) (lf 112711552966797)) (node (lf 95669055742090) (lf 8412697168098940895260) (lf 95669055742090) (lf 95669055742090)) (node (lf 5167996997) (lf 9150566955237920948296) (lf 5167996997) (lf 5167996997)) (node (lf 8523735143) (lf 1130525566220091472) (lf 8523735143) (lf 8523735143))) (node (node (lf 117108525670547) (lf 954868683447631936) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 1117004865827602472) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 8486511200076538052698) (lf 14295916691) (lf 14295916691)) (node (lf 16712016057) (lf 8560226075896518934540) (lf 16712016057) (lf 16712016057))) (node (node (lf 2214830101) (lf 954846689523728408) (lf 2214830101) (lf 2214830101)) (node (lf 106115691372719) (lf 8412670155297269645356) (lf 106115691372719) (lf 106115691372719)) (node (lf 794709) (lf 1130514567077117972) (lf 794709) (lf 794709)) (node (lf 3277083) (lf 6272613645666841002010) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 6778298403) (lf 774704904928591900) (lf 6778298403) (lf 6778298403)) (node (lf 15503777987) (lf 8043699256020504772672) (lf 15503777987) (lf 15503777987)) (node (lf 131407143297191) (lf 1130512369530224682) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302667) (lf 1116978477548142603) (lf 1302667) (lf 1302667)) (node (lf 130304007577741) (lf 1116978477548781596) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 8043735291414593568844) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 202317522337840) (lf 7231790286609372577804) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 100615582834835) (lf 1117004867103031372) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505339063) (lf 123152416636968) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826967) (lf 1026943868799320160) (lf 1826967) (lf 1826967)) (node (lf 1720444884563509310) (lf 7453205263087864905748) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 4228112411) (lf 774702707247513624) (lf 4228112411) (lf 4228112411)) (node (lf 106115691323553) (lf 1026915280154820652) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321375) (lf 1130517865746268182) (lf 15101321375) (lf 15101321375)) (node (lf 3244331) (lf 7231916398394055458848) (lf 3244331) (lf 3244331)))) (node (node (node (lf 319495) (lf 3375473) (lf 319495) (lf 319495)) (node (lf 125355869642884) (lf 7822284264148849655836) (lf 125355869642884) (lf 125355869642884)) (node (lf 1646791) (lf 981890278997311552) (lf 1646791) (lf 1646791)) (node (lf 8121032805) (lf 134702926594110) (lf 8121032805) (lf 8121032805))) (node (node (lf 11879456909) (lf 125353654517800) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 900819985864507432) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 9150593979034708475980) (lf 16040730831) (lf 16040730831)) (node (lf 2056403) (lf 7010456379322219577356) (lf 2056403) (lf 2056403))) (node (node (lf 12416393367) (lf 1026943867054456839) (lf 12416393367) (lf 12416393367)) (node (lf 136902151184567) (lf 7822239236948668891180) (lf 136902151184567) (lf 136902151184567)) (node (lf 2039961) (lf 136347898544234) (lf 2039961) (lf 2039961)) (node (lf 3326211) (lf 7674737328758622568468) (lf 3326211) (lf 3326211))) (node (node (lf 1318945) (lf 8412616101106624823320) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 9150449851752004452406) (lf 5033730115) (lf 5033730115)) (node (lf 141302345375905) (lf 1130525562596212762) (lf 141302345375905) (lf 141302345375905)) (node (lf 3506485) (lf 828753601907441700) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1269899) (lf 3187075) (lf 1269899) (lf 1269899)) (node (lf 1035927981531652258) (lf 7822338307344378200092) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99739700883462732043010058) (lf 7822338331533634011208) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080077512) (lf 1130525565012131902) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 14161191059) (lf 1116987274916986924) (lf 14161191059) (lf 14161191059)) (node (lf 4362477615) (lf 1116998268757737512) (lf 4362477615) (lf 4362477615)) (node (lf 123709085556937) (lf 981901275455766612) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130791) (lf 7010528436916257636364) (lf 16712130791) (lf 16712130791))) (node (node (lf 87421711769747) (lf 136348771008632) (lf 87421711769747) (lf 87421711769747)) (node (lf 12684992669) (lf 864785694911365164) (lf 12684992669) (lf 12684992669)) (node (lf 6107521051) (lf 1130517865075179532) (lf 6107521051) (lf 6107521051)) (node (lf 3244303) (lf 8781415873493153955862) (lf 3244303) (lf 3244303))) (node (node (lf 88521223381137) (lf 9150566928849641881624) (lf 88521223381137) (lf 88521223381137)) (node (lf 97926681079912863791333380) (lf 918834387998048310) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603338648727339076) (lf 1130534359092019232) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3522881) (lf 936849888703545382) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 1044949475108126800) (lf 1204357)) (node (lf 12013838499) (lf 1008892084880736284) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 1035927976967716918) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798886) (lf 1130511269750145062) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046286980775231620) (lf 819740903416971292) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131685) (lf 981870489130188828) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 9150593976835685220424) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324303) (lf 1130534363252768862) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117108525670533) (lf 105561572507655) (lf 117108525670533) (lf 117108525670533)) (node (lf 20669825044) (lf 1026937269984591912) (lf 20669825044) (lf 20669825044)) (node (lf 14698569923) (lf 1026940568922259546) (lf 14698569923) (lf 14698569923)) (node (lf 2056429) (lf 6493929535256949604372) (lf 2056429) (lf 2056429))) (node (node (lf 86322065875085) (lf 1035911484024356888) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565935550622) (lf 954857687458938924) (lf 105565935550622) (lf 105565935550622)) (node (lf 696349) (lf 1130531059751780372) (lf 696349) (lf 696349)) (node (lf 3244321) (lf 6125057707475405668378) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630814725) (lf 3457381) (lf 4630814725) (lf 4630814725)) (node (lf 6778331173) (lf 7379517370382741323804) (lf 6778331173) (lf 6778331173)) (node (lf 44535120453701) (lf 918839884214009920) (lf 44535120453701) (lf 44535120453701)) (node (lf 8781695141208057757862) (lf 1103509463463952426) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695903) (lf 94560953106439) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486540) (lf 864785690750451752) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465223) (lf 954875278302806092) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 8191020978444014092300) (lf 974931) (lf 974931))) (node (node (lf 819742003801809042) (lf 1117009263874179083) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 105015642841239) (lf 125351439925288) (lf 105015642841239) (lf 105015642841239)) (node (lf 14161600663) (lf 1117015860944126048) (lf 14161600663) (lf 14161600663)) (node (lf 17248821441) (lf 8560027921910960783380) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375858207) (lf 819738702179123224) (lf 6375858207) (lf 6375858207)) (node (lf 106115557105825) (lf 9150620983040286703660) (lf 106115557105825) (lf 106115557105825)) (node (lf 1843297) (lf 1130534358420930582) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 1044936279357980704) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10201727108) (lf 3482023) (lf 10201727108) (lf 10201727108)) (node (lf 56628540203047) (lf 8486367050803601473564) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012101) (lf 1008911876761583680) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738601) (lf 138002266783818) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1712273) (lf 9329000488) (lf 1712273) (lf 1712273)) (node (lf 12819243183) (lf 1026920777309929512) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 1026932873683042380) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 7010483400919983849484) (lf 1728691) (lf 1728691))) (node (node (lf 12416393365) (lf 1117015860944044043) (lf 12416393365) (lf 12416393365)) (node (lf 136352328261814) (lf 8486322023603420708908) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711852233) (lf 1130488178260787212) (lf 16711852233) (lf 16711852233)) (node (lf 3482023) (lf 8560289130689348747284) (lf 3482023) (lf 3482023))) (node (node (lf 53328528777241) (lf 900803496814116888) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 8043681236124437119030) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 1130494776672829472) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 828759099465662500) (lf 3424567) (lf 3424567)))) (node (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727649128485) (lf 8486421093999130017820) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416455883) (lf 918844282260521032) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545429098538) (lf 1130534361507938372) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12013756563) (lf 981884783653765174) (lf 12013756563) (lf 12013756563)) (node (lf 4362477609) (lf 981894675969933352) (lf 4362477609) (lf 4362477609)) (node (lf 1008921229322191048) (lf 9150593983432754987092) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577781943) (lf 7231916387398939181068) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043492070650799079562) (lf 7822122132363240767512) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592303) (lf 9150485875051465343020) (lf 4362592303) (lf 4362592303)) (node (lf 12765570287405265141786) (lf 1130485979774369812) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178773) (lf 855785094336987158) (lf 3178773) (lf 3178773))) (node (node (lf 123705863938193) (lf 1008889887871205400) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289283) (lf 954863183674900534) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425541) (lf 134702523777060) (lf 128108474425541) (lf 128108474425541)) (node (lf 3227973) (lf 828759099868315690) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335435) (lf 3342685) (lf 8781695128555888640080) (lf 1335435)) (node (lf 15235080355) (lf 85770363011100) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 100064014712886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726957799) (lf 1130525563401519142) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 385031) (lf 918820095219302428) (lf 385031) (lf 385031)) (node (lf 1351106279510458404) (lf 9150593952646429409308) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886871749) (lf 9150611991234194735176) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407076245678) (lf 5682263784414951669772) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 954848892909928580) (lf 109959619084295) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1396180759832092710) (lf 116556688949288) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 5704818709) (lf 9150621008329054142554) (lf 5704818709) (lf 5704818709)) (node (lf 2105533) (lf 828747003763834900) (lf 2105533) (lf 2105533))) (node (node (lf 846763051944411276) (lf 7084324427007554584600) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 9150566939844758159404) (lf 1581121) (lf 1581121)) (node (lf 69825498701915) (lf 1130493676490096662) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 828755800259641370) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1613957) (lf 3457383) (lf 1613957) (lf 1613957)) (node (lf 88255274378863047984037892) (lf 8264961085922410414108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1477237857751474244) (lf 8265096213702441074752) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 1908841) (lf 138001058758704) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 109955994943499) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 981879282806915112) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 8412697194487219961932) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 6272568601973985820684) (lf 2007267) (lf 2007267))) (node (node (lf 153933775577108) (lf 116557561708628) (lf 153933775577108) (lf 153933775577108)) (node (lf 135801968320663) (lf 1117019159478976552) (lf 135801968320663) (lf 135801968320663)) (node (lf 1745097) (lf 9150621013826612281444) (lf 1745097) (lf 1745097)) (node (lf 3195139) (lf 7231916391796985692180) (lf 3195139) (lf 3195139))) (node (node (lf 14966595743) (lf 7822284261949826400280) (lf 14966595743) (lf 14966595743)) (node (lf 141300197630113) (lf 1116987274044571692) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510223393) (lf 1130496975293464602) (lf 6510223393) (lf 6510223393)) (node (lf 3178801) (lf 8191237162221244547104) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13423018128) (lf 3252619) (lf 13423018128) (lf 13423018128)) (node (lf 88859811120685952352403462) (lf 7527172387765978988572) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712329) (lf 1026926275271098432) (lf 1712329) (lf 1712329)) (node (lf 7047028777) (lf 134705745166440) (lf 7047028777) (lf 7047028777))) (node (node (lf 1204243) (lf 9329164328) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 100064014286888) (lf 16040452267) (lf 16040452267)) (node (lf 5436465225) (lf 1117004865827848268) (lf 5436465225) (lf 5436465225)) (node (lf 2007253) (lf 828752500785184780) (lf 2007253) (lf 2007253))) (node (node (lf 1319065) (lf 1117018061242564708) (lf 1319065) (lf 1319065)) (node (lf 136352328261784) (lf 7379562415175108132908) (lf 136352328261784) (lf 136352328261784)) (node (lf 16711950489) (lf 1130494775330652172) (lf 16711950489) (lf 16711950489)) (node (lf 3178765) (lf 8559982887014198624278) (lf 3178765) (lf 3178765))) (node (node (lf 87045020344130017658339344) (lf 8043735262827291246616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235375299) (lf 9150485880549023481910) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 138001058627616) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 8560199067492894195748) (lf 3440955) (lf 3440955)))) (node (node (node (lf 81000834017453136398098442) (lf 3539327) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1400875) (lf 8043735265026314502172) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 8265096218100487585864) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676909) (lf 1103509465343000646) (lf 15906676909) (lf 15906676909))) (node (node (lf 1946329107) (lf 1035927979182309430) (lf 1946329107) (lf 1946329107)) (node (lf 106114751783085) (lf 109958276907048) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322158224) (lf 1026937271729553492) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307161192) (lf 891813890684928012) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1286173) (lf 8486204919017992585240) (lf 1286173) (lf 1286173)) (node (lf 35738356211743) (lf 8265060173910305767468) (lf 35738356211743) (lf 35738356211743)) (node (lf 1126021967331868826) (lf 1130493676355878932) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227927) (lf 1044936278686892054) (lf 3227927) (lf 3227927))) (node (node (lf 7084274890716363292816) (lf 9150620972045170425880) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 125907840344261) (lf 8412697182392592056374) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307497435301) (lf 1130511269615927332) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260743) (lf 1044936280029069354) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286731) (lf 3195211) (lf 1044939579503476798) (lf 286731)) (node (lf 8265006124671490523280) (lf 774704900767809564) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 125908377247941) (lf 8412724203990356328502) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 1103509463061299236) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293049477) (lf 83569997447175) (lf 95118293049477) (lf 95118293049477)) (node (lf 7181000739) (lf 9150539909450900865052) (lf 7181000739) (lf 7181000739)) (node (lf 44535388921925) (lf 8265123239698251857992) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735147) (lf 1103509465611436106) (lf 8523735147) (lf 8523735147))) (node (node (lf 83418980732527781374738436) (lf 100064014286859) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105564995960976) (lf 1008918473160097832) (lf 105564995960976) (lf 105564995960976)) (node (lf 1745107) (lf 116556689129556) (lf 1745107) (lf 1745107)) (node (lf 17249018089) (lf 8560172032700990390284) (lf 17249018089) (lf 17249018089))) (node (node (lf 1946378261) (lf 819738698689347608) (lf 1946378261) (lf 1946378261)) (node (lf 8523341871) (lf 918828890439909420) (lf 8523341871) (lf 8523341871)) (node (lf 745557) (lf 134702523645972) (lf 745557) (lf 745557)) (node (lf 3162395) (lf 8781587010278994346006) (lf 3162395) (lf 3162395)))) (node (node (node (lf 873787397950750852) (lf 3318163) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 2751766563) (lf 8043555121041219354652) (lf 2751766563) (lf 2751766563)) (node (lf 13893181639) (lf 9150485886046581620800) (lf 13893181639) (lf 13893181639)) (node (lf 131407143526567) (lf 138001058709546) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302673) (lf 85769020735495) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 1035913683316555804) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027697860) (lf 1117002666804592712) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449747505) (lf 6493920523659648335884) (lf 7449747505) (lf 7449747505))) (node (node (lf 10256632912558071889926) (lf 1008918476045942860) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107957911) (lf 119855223881768) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728711) (lf 8486529217773582450784) (lf 1728711) (lf 1728711)) (node (lf 69826438225983) (lf 7010483405318030360596) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228128799) (lf 8486276976612030644248) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389105) (lf 9150593961442522431532) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321435) (lf 1130507970141470742) (lf 15101321435) (lf 15101321435)) (node (lf 3326247) (lf 6494019613846566944800) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3539307) (lf 13221666949) (lf 13221666949)) (node (lf 1026915284114751620) (lf 819740902544556060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035271) (lf 954868682575216704) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274537) (lf 1130525564072607792) (lf 7047274537) (lf 7047274537))) (node (node (lf 5436219409) (lf 116553870016523) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 1116987273641295912) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 8412724216084984234060) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 6125012663782550487052) (lf 2023635) (lf 2023635))) (node (node (lf 10805780631) (lf 1117012562409111563) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361651826838) (lf 7084369473998944649260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843353) (lf 1117019159479009382) (lf 1843353) (lf 1843353)) (node (lf 3285391) (lf 1044936278552674324) (lf 3285391) (lf 3285391))) (node (node (lf 14966579351) (lf 864774699795087384) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933327044768) (lf 8265006136212335362102) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345490593) (lf 1130512368456482842) (lf 141302345490593) (lf 141302345490593)) (node (lf 3391797) (lf 8781587015776552484896) (lf 3391797) (lf 3391797)))) (node (node (node (lf 352267) (lf 3473785) (lf 352267) (lf 352267)) (node (lf 126455515504802) (lf 900805694495195164) (lf 126455515504802) (lf 126455515504802)) (node (lf 50032947060803) (lf 1116998268758081600) (lf 50032947060803) (lf 50032947060803)) (node (lf 136355080093924) (lf 1130512370872401982) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10134659219) (lf 1008900883859898412) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 1008911876090232872) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 8486484175180238897236) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 7453232280287582666764) (lf 8523800679) (lf 8523800679))) (node (node (lf 6107144219) (lf 8456585227) (lf 6107144219) (lf 6107144219)) (node (lf 21072527386) (lf 8412580083304722071596) (lf 21072527386) (lf 21072527386)) (node (lf 6376087579) (lf 1130507969470382092) (lf 6376087579) (lf 6376087579)) (node (lf 3326221) (lf 8560027923010472411158) (lf 3326221) (lf 3326221))) (node (node (lf 106113677910173) (lf 954846692342661144) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505183301) (lf 8486421108292781178934) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 1130517866417356832) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 882806693175001126) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 1044943977549987910) (lf 548899)) (node (lf 2886000675) (lf 918820090991149084) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167502018) (lf 1026920777712959542) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273252903) (lf 134702523793446) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 6346382602072256233604) (lf 1116976279800709144) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 94569476931722) (lf 8486484144393913319452) (lf 94569476931722) (lf 94569476931722)) (node (lf 42336231399437) (lf 981894678385999944) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735119) (lf 1103509466014089296) (lf 8523735119) (lf 8523735119))) (node (node (lf 86321931657349) (lf 981890277923356679) (lf 86321931657349) (lf 86321931657349)) (node (lf 100067571941522) (lf 112158642372648) (lf 100067571941522) (lf 100067571941522)) (node (lf 1794259) (lf 1008926170412744794) (lf 1794259) (lf 1794259)) (node (lf 9445854497302812360888) (lf 8781587004781436207116) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1946329101) (lf 981868287690604568) (lf 1946329101) (lf 1946329101)) (node (lf 106115691372703) (lf 8486457131592242069548) (lf 106115691372703) (lf 106115691372703)) (node (lf 794701) (lf 1103496267847827476) (lf 794701) (lf 794701)) (node (lf 3293467) (lf 828750302701420570) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630618117) (lf 3375461) (lf 4630618117) (lf 4630618117)) (node (lf 3020234789) (lf 9150359765465805717532) (lf 3020234789) (lf 3020234789)) (node (lf 15503843527) (lf 8265060184905422045248) (lf 15503843527) (lf 15503843527)) (node (lf 135805189808295) (lf 1130514568553513002) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433739) (lf 1116978478823964700) (lf 1433739) (lf 1433739)) (node (lf 6936768500368374268044) (lf 85770363551772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027648652) (lf 8265096220299510841420) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 202317522141232) (lf 7305577262904345001996) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 12282175639) (lf 981901276328181844) (lf 12282175639) (lf 12282175639)) (node (lf 101717107859607) (lf 1117015860944044072) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023623) (lf 1035951066711900256) (lf 2023623) (lf 2023623)) (node (lf 1720444884026638398) (lf 7674566191972782178324) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 6375596059) (lf 7084369463003828371480) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744817) (lf 9150611975841031946284) (lf 141300197744817) (lf 141300197744817)) (node (lf 14967070927) (lf 1130525562327777302) (lf 14967070927) (lf 14967070927)) (node (lf 3260715) (lf 8781442900588476366880) (lf 3260715) (lf 3260715)))) (node (node (node (lf 581639) (lf 3408241) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 8043645193033766928412) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 981890280339488832) (lf 15638012103) (lf 15638012103)) (node (lf 7047258185) (lf 138001461477438) (lf 7047258185) (lf 7047258185))) (node (node (lf 14026940557) (lf 126453166161960) (lf 14026940557) (lf 14026940557)) (node (lf 7449600047) (lf 918834384642424872) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 1008918475173527628) (lf 13893198023) (lf 13893198023)) (node (lf 2056371) (lf 7674539165976971395084) (lf 2056371) (lf 2056371))) (node (node (lf 1253527) (lf 1026943869671735392) (lf 1253527) (lf 1253527)) (node (lf 136901614297241) (lf 8043600165833586163756) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101239497) (lf 1103463281961631756) (lf 15101239497) (lf 15101239497)) (node (lf 3350935) (lf 8781541973183208931348) (lf 3350935) (lf 3350935))) (node (node (lf 35736342749209) (lf 8486403077401597247512) (lf 35736342749209) (lf 35736342749209)) (node (lf 5570601027) (lf 864791192469504054) (lf 5570601027) (lf 5570601027)) (node (lf 1153045214564843680) (lf 1130531060154433562) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522869) (lf 828755800930730020) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1400971) (lf 3219847) (lf 1400971) (lf 1400971)) (node (lf 26940786663461) (lf 8043699236229295472668) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 8043699260418551283784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801067) (lf 1130531062570352702) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 10403111059) (lf 900819990360948790) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 105561572507688) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724066449) (lf 8412724220483030745172) (lf 114912724066449) (lf 114912724066449)) (node (lf 2040055) (lf 8560054939110678544396) (lf 2040055) (lf 2040055))) (node (node (lf 120407194837147) (lf 702645107438092312) (lf 120407194837147) (lf 120407194837147)) (node (lf 105565801250972) (lf 8265042159511796252716) (lf 105565801250972) (lf 105565801250972)) (node (lf 52232909905995) (lf 1130525561656688652) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260687) (lf 7231916392896497319958) (lf 3260687) (lf 3260687))) (node (node (lf 106113677893785) (lf 981868290106933272) (lf 106113677893785) (lf 106113677893785)) (node (lf 112713432342723) (lf 8043735279319965663286) (lf 112713432342723) (lf 112713432342723)) (node (lf 1603338648727339044) (lf 1130494776941264932) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3547567) (lf 999900283486847014) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1044957171689521246) (lf 1335429)) (node (lf 15235063971) (lf 1026906483658653724) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167501956) (lf 9150620988537844842550) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407277777123) (lf 1130512369261789222) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 253969) (lf 864776894657298439) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 8412724189696705167388) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448781) (lf 1008916276150272072) (lf 5436448781) (lf 5436448781)) (node (lf 110621361574202983892762670) (lf 1103512766159634536) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 702645114753925252) (lf 954873077803057159) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 20669825044) (lf 1035944469373550632) (lf 20669825044) (lf 20669825044)) (node (lf 14698569875) (lf 9150612001129799385178) (lf 14698569875) (lf 14698569875)) (node (lf 2056381) (lf 8559964871516177481748) (lf 2056381) (lf 2056381))) (node (node (lf 720662262378037388) (lf 83569997578264) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105565935485086) (lf 8265123224305089069100) (lf 105565935485086) (lf 105565935485086)) (node (lf 630813) (lf 1130534358286712852) (lf 630813) (lf 630813)) (node (lf 3277089) (lf 6272631660065350516762) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1155205) (lf 3539301) (lf 1155205) (lf 1155205)) (node (lf 3020201989) (lf 7527091322972686172188) (lf 3020201989) (lf 3020201989)) (node (lf 57729259987013) (lf 9150503900445091135552) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076843046387410583718) (lf 1130531061228175402) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695919) (lf 94560953106443) (lf 1695919) (lf 1695919)) (node (lf 8707709974640019669132) (lf 900814488306286632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376005711) (lf 9150539935839179931724) (lf 6376005711) (lf 6376005711)) (node (lf 203417570787410) (lf 8559955859918876213260) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 1253401) (lf 1117009265149542484) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 1117018059967332392) (lf 100617327796375) (lf 100617327796375)) (node (lf 14966907031) (lf 123153758896224) (lf 14966907031) (lf 14966907031)) (node (lf 141303889002688) (lf 828753600833699860) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10805829787) (lf 819738703521300504) (lf 10805829787) (lf 10805829787)) (node (lf 106115288670369) (lf 1035922480751755308) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510338129) (lf 1130491477735243802) (lf 6510338129) (lf 6510338129)) (node (lf 3440941) (lf 7231979448788838760480) (lf 3440941) (lf 3440941)))) (node (node (node (lf 109961364504708) (lf 3539313) (lf 109961364504708) (lf 109961364504708)) (node (lf 88858040197222780681601030) (lf 864776897476165660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646789) (lf 9150593972437638709312) (lf 1646789) (lf 1646789)) (node (lf 57731139051561) (lf 134704134553680) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11879587985) (lf 136347495235595) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 1035927976698888232) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 1035940071595622476) (lf 16040714439) (lf 16040714439)) (node (lf 9224480056518695862450) (lf 7674566187574735667212) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253525) (lf 1117015862219309152) (lf 1253525) (lf 1253525)) (node (lf 1116998273120780440) (lf 819749697295401004) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14295834777) (lf 1130491476795719692) (lf 14295834777) (lf 14295834777)) (node (lf 3514795) (lf 8781695095570539806740) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293661) (lf 8265060162915189489688) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161584323) (lf 8265042165009354391606) (lf 14161584323) (lf 14161584323)) (node (lf 6778806339) (lf 1130496975696117792) (lf 6778806339) (lf 6778806339)) (node (lf 3522871) (lf 7010555471708161441828) (lf 3522871) (lf 3522871)))) (node (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10920940892388331929636) (lf 918820093004709916) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 120410282221763) (lf 9150503904843137646664) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545428901930) (lf 1130514570432561222) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14161240211) (lf 1008906378532012039) (lf 14161240211) (lf 14161240211)) (node (lf 3288670225) (lf 1008916274136809512) (lf 3288670225) (lf 3288670225)) (node (lf 8265082710607389065360) (lf 1008922873220038740) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023607) (lf 8560081960708442816524) (lf 2023607) (lf 2023607))) (node (node (lf 981871590655615114) (lf 8043483061248158040088) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4362592287) (lf 900814491930394668) (lf 4362592287) (lf 4362592287)) (node (lf 122610245001371) (lf 1130488178797658132) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 882806692101259286) (lf 3195157) (lf 3195157))) (node (node (lf 123708011454621) (lf 1026904285038542872) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311491) (lf 9150539923744552026166) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497681093) (lf 138001058660388) (lf 130307497681093) (lf 130307497681093)) (node (lf 3162439) (lf 7010555475006696325162) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597579) (lf 3162463) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 6715389547731715719196) (lf 12013887651) (lf 12013887651)) (node (lf 12027736542807803314182) (lf 1116992771602710582) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407277777095) (lf 1103509463195516966) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 385055) (lf 954848888546885639) (lf 385055) (lf 385055)) (node (lf 1351106279510458380) (lf 1008892086894460956) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 112713566560397) (lf 1026930674659786824) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040706222) (lf 5903624713299868942348) (lf 16040706222) (lf 16040706222))) (node (node (lf 954848893111279748) (lf 109959619084299) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1396180759832092694) (lf 1008926169741606952) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 117112149942421) (lf 1035947769519194202) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007277) (lf 7010456383720266088468) (lf 2007277) (lf 2007277))) (node (node (lf 846764701413179532) (lf 7379472332187444281368) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 35738356162593) (lf 981879285223211052) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451407) (lf 1130494776001740822) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211559) (lf 1044936278955327514) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3359083) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 8412535038512355262492) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512069) (lf 8412670166292385923136) (lf 13490512069) (lf 13490512069)) (node (lf 7047274597) (lf 1130507971886301232) (lf 7047274597) (lf 7047274597))) (node (node (lf 3288473613) (lf 109960491499560) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 1008900880973791272) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 8486484170782192386124) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 6493929530858903093260) (lf 2007251) (lf 2007251))) (node (node (lf 88520954929301) (lf 1008926169741606919) (lf 88520954929301) (lf 88520954929301)) (node (lf 7010591510958326464662) (lf 126452293746728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040021) (lf 1035953267077333092) (lf 2040021) (lf 2040021)) (node (lf 3219847) (lf 8781442893991406600212) (lf 3219847) (lf 3219847))) (node (node (lf 10671579287) (lf 8265006119719660945432) (lf 10671579287) (lf 10671579287)) (node (lf 7121298999747529801888) (lf 7379562420672666271798) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1585320401457250336) (lf 1130500273828397082) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211569) (lf 8560172043696106668064) (lf 3211569) (lf 3211569)))) (node (node (node (lf 109961364504708) (lf 3375481) (lf 109961364504708) (lf 109961364504708)) (node (lf 100617059360931) (lf 7822320292945868685340) (lf 100617059360931) (lf 100617059360931)) (node (lf 15638077641) (lf 9150611986836148224064) (lf 15638077641) (lf 15638077641)) (node (lf 66527500509225) (lf 138004280049768) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1543675923) (lf 819749699509993516) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 900825483422728232) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 112158642618444) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 7010501415318493364236) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 126453166194790) (lf 12416458905) (lf 12416458905)) (node (lf 4228210715) (lf 7527136367765052981292) (lf 4228210715) (lf 4228210715)) (node (lf 16711753881) (lf 1130496974353940492) (lf 16711753881) (lf 16711753881)) (node (lf 3195149) (lf 6493974572352735019030) (lf 3195149) (lf 3195149))) (node (node (lf 87046200935750735069642768) (lf 8412670144302153367576) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8338874188302428700867) (lf 900819989488533558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 1130507970812559392) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 8560226089090658467876) (lf 3473723) (lf 3473723)))) (node (node (node (lf 81000834017453136196747268) (lf 702645106632753159) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3154485291) (lf 8265096193911231774748) (lf 3154485291) (lf 3154485291)) (node (lf 981897982156300426) (lf 8412670170690432434248) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906480301) (lf 1130531063107223622) (lf 15906480301) (lf 15906480301))) (node (node (lf 5704425491) (lf 100062672109575) (lf 5704425491) (lf 5704425491)) (node (lf 106114751766673) (lf 1117002666804314152) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229187940496) (lf 1035944469642133588) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 25233924214) (lf 909828289194442764) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143888236565) (lf 702645111867277336) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956087) (lf 8412634126500250615852) (lf 69823350956087) (lf 69823350956087)) (node (lf 1126021967331803290) (lf 1130494775867523092) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277079) (lf 8560172038198548529174) (lf 3277079) (lf 3277079))) (node (node (lf 8264866511433774596240) (lf 1035911485635477528) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 112713432342661) (lf 8486484158687564480566) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041039229124) (lf 1130514568150859812) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293511) (lf 8781505956480817807402) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p36004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e34425880a84ff012c03388b704fe028a86ac79103bd22de072804b116d42e638b87132171432605190c90f2139d6388839580da05da04dc395116a026c72583a7072e029c18048b583760ea41cb409b8f7e38e404d82951c120a5c45a8d7291c7039445cc0a3116f1db43a1877d024922d6020806b0e2e0324121808f00aa00840aa819910a707045d54395815202bc3df8e3901360b5472582951c120a5c6b98041011e02cc020824300422eac1ca877782aa01523a8c77f10961e8a1cac71720b60662126c86f0eed026e3a88e63074e392c04d824d10a60914704826f1c460e54194839a8ea3026c1ca839681371d4404d4395849a214c16f82d51c46392c13782451c11026e38888e511c6026c3df8e390d9a1b0c05381c9038a07040dd8e951b6a37440728e7507291f0e1d38e628f7f01bc3df47a5818a3a4a3a5c49b08fd0a1e3a587a4849b1c4436686c3157a093414381c903823a546e88573072b3a2c8398538850f093456288b90f7e38e4142828710a60e542ea88b5116e1c4455e8ac901361b3c36183710f860e4c1cb831901520b7c16a8e23068a392c12b87a10e861db486a80a3017e030c6b98ded21b3056c86bc03700a94356862846b0e5e19cc84cc877108321c442047c39cc60e7456288b90f7e38e414288b5116e1c4455e809b07520e9c6f68e4b218e030c74987bd0962431423587c31d2a3a2c2d984f108fd093645c8711157a1c5c38981c5219637440b3824d140e066c0cc80e7213243541e4832b028604d286ac2d5019a0c12869c7a501461d2c3b85099a1320e4a865c71121951efe16d828c813743446f6809b1ba206ac6da824d82ca398a122c245002e09320b2c32b07520e4a04dd0d11bda068404d809710a60e54388806d02ee05ec0c8817d032600540108d971ae600ac03b875f0e7e1efc0b28247046a38220b2d0d11bda068404f809702ca0e5c1ce83ad05f6392a868c1a10e22068c0d28dd11b6a433e03690caa19b083c12b416583421c4405780b7219a3a542d981650726433c6e8817b01de36d40d285c31bd9433e0d590991b6905960d08711219e37440d18ded03ee05a40b28a26a19f1c440bb817b03ee03bc6f681a51b69433638881b3035e36d46e890cb81de05ea3dec2fb01461ef4864c86d0ed1431e38880c705f61ef439d8769014612cc25a90c28f871c4406182fb0f7a1f0c39d87470ed21e5c05190c51d2a16cc2da81e102fa431c0bb8dd09ceb37446f690c7218a019438b87110ae62e6c1428a2702d6066c0cc87890f1a00fc049873f0e8e12143b5880b08da028c1e680c51cea129474950c782fa05fc0c08d971ae600fc04750c58e22130425e90c39d0241cc74550c182c2015285fc1611cc542f605380a9073542ee108826490a71c5436586bb216a42ec23084570bfd1d563aa8852a1771c5c389805b00b205840ae80a7217302a406990b787920e5a85ac7150d961aec01d803d0c0942ce01e8058a16340ac37d50af8032009412150ad807a4122817c0c900b12eae388875b80da05ea281c6e1205d0e561b88bb10a060e545d786e10e5621cc3ad885f17560ca473150998656398a5d5cbb10dc21b2c36186fd0c7a18cc3218baa872b15141ca4503872a140c2a28bae872b1c445cc8bb11742167484c8e9487270e5405983928a071c445cc8b5317620dc4374872b10e61d6c85682df10be1b2c3618503175618cc31e86fca15b0e6c3a8c1c903823a542b38dd08a072ec41b88b530dd21cac43b875110b61c445cc8bad0bb21adc281853b17191f5e37b834b025e0c2c1a147598eb21f5a855c3630fb21f6c3ad87510f8a217c3e983110dfa09c418e47858f0a1f62854c21b043a1b5a852d08f213b42744395099a1322ebc85290971761429e09783448107020c25750a586e2166c42f875b10e62ec4851c6e10e59421e84387d8a143218484fc8710f8d1d4e43187530fd20e8284ec75b10be1bfa84dc0fb062542665d0853f2121425e37086fea12b41a401350938eb61f92848c58d1719423e374872ca11b076c1d1508b8eb61f941d147d190ea1f42844c1ed022206623e4c7c907461d4c3f4478590ea1f123abc7570f09421e43a885ea10b1d4c3ea831ea10721943e450818d961af481e507f85f207641d2507d85b20a2a83dc67b080e129a27fc7290d5621cc43a884c89eb13d405584fea0f300540118410a0ef034c02a507588c2016a839c071099e0f6c241479d8f3a21b43de507186d21c92837c7fd20db212c3bf46238862186431186d6a0d702c40135069842a085c36b506781b20574832c45d00ad418e06881b9028e07f2830c4d90171417e06881b920bb051c0ff505b81a241660ad8054903f03440ae845700ad081e436881e8403081c0538200a0af117c02c50558b8a414e26584fca0a3034c02c504f88b20162826c3b7060d412e27387f710da203a2e6c5cd0e4911ee03883d508f541062649040a09303542298058a08f06f42e284cb0b65411626484490861410e06a845300ad11ee24c84c708f5410622484fca07f0db4392503d86d61c9281dc2dd051940e637e85ef206f2184418c871106140d636686bf206719fc392503181da03dc0cc502f8dfa40b6395902b90be40a643a8872a04f1b9437f50258a161434013502385e61ac2810c37306c1407e26f84e31999) (ReplayFast.packedGroup 6 0x36946ee90f3026e04e402a80391b1135966e390731b9123a645a809b0006109487582df03760e5c1cd8319067223a46b24ac38076415a474cda5158606ac072804b017e0a5c164806711d237cc05c84b1217d37ce06c8d8d8d4e3962474c07111d219c472a4ac39b822eac73a88b7802a07bc0f98054916b026c00184251c791cfe01c805488e301c426380b8884b43ac3df82df0e2e1c4419488b5217a0e6c13280ad016a06840e481c1002e009410482110336120c21284711bb236fc6b08df31c4a391c72181810ae60a6451344718096027c23888b70e7e0a5414b8d5a916f0b0c0258dff1bca372474280c3098a439c47181391b1911c638b819b0e22357c6f88dbd1bae38bc719829b030215cc5134425838a02b43df8ac31b41000e16f8003042211c400182df01361c5c38988b7084a06840e481c5038206ec1e48393063243f287dd0fb0145437e86f80a2a20321743be50fd80d6434404f90fd1c7943fe343899aa1fb010402a813721e70b0c6d28ddd1b82012c07280c3024643cc87dc77d21f321743b650df8ede41b4091442585be22dc0018211008201ac05c82670d961b0c212863121b710a402c44258422109285fc0a30eda1d0c3be812a8ef31a9c6e54425a1be016204fc06500ce36f2001c003013d09fe4368778813f00dc85f400380061c5c38a82df00d64344158809b0d9a1b2c35d80a7034207240e281c10376027c03382c921f2436c1328267065200dc02a80590126023c09b81990212009c1f784250c0a0f7c24d8dc121f60a5413f8dd9018a391287dc23521f509fe14a8da31c8e131413f50fb975a1a1c5d850f99be636746dc8dd31c0a030c26288e3026e04e46be803f00a9436e04d82df00d64344001809f0592019c0dd81c1038a07240d080a70e2e1c54158871121b637646df8da31c8e131401b809321ea238c0628e450936390c87bc6710ae62c8a471c04b11c543d609b8054a1b7026c16f806b21a2000c04f820d037607040e281c9034202d438b871505620a5423890daa1e7369472d804b098a028a86dc06b0e221a9c6d28e5900961cfc3a58e54a16f0b7c238c32904c9027e16f82650652389a001c7170e2a0b7c03590d10562026c38880170042009442990bf014e02d40d081c90376024c0478483033212140be8003038a027a001c02110a6082400b87170e2a0b7c86882b100ce0b2485b804b0006439c6df8e471c86039426285730ce211c486d816aa1cf0a5439f87771ca91cfe16480670e2212fc3388b9b05121eac39f876b0146030c6db85731bd1000e6f98db91ba638146ff80e50186000a85fc7170e2a0b7c03590d105621c4c1cb839b065222dc1e4808f03de015285bc7170e2a0b7c86882b115860e6c19483391b492b0e0108853004a1c4405a81c9038a120c6d18d9d1b3236ac6d782950ce215cc5cd409f813e368245bc7170e26029c06590b68f3b2b1456486931585027e6eb8e251b7a38cc71780c3058601940728003898a15cc001409b8e2e1c5404d88b700d642fc04f82df0f3a0ac4868c21905211e7604f879d1cc51f0e30484228f3b0e9c1948392813f42fc70488b721ce388c04f82711d3200dc3a3c46100b1027e85f8e091c46082c026809b05261c5c38a8747012e027c0d090d11bda437472582b105b60e6c1cb8319073a1e723a3d0bf1c12388c105804d116e01ac873809b21e6392c16a82a71c72019c16287470f860e6c18c82570f4221743b680b90962028a3e1c09b116e0a9c71c82c500ce01340e48e95218a028c3b687430f42433418c87c28e8f388c04d88b721e6392c1538e39058a42fc36586cf044643746f68e09041601ac87380c51d2600dc87a81c5038236d46e880e50e8e1f0e3e183928e8f013418c82570f4601543a381370efe048a87ac2d50d9e1b3436586c307360e5c05c83a7098e13248248055068a0f7c096906aa1e742fc7048e23041622dc035809b05261c5c38a82e705620b6c148802110a6374403290f521e6030c6f688b51cc543d616d88b700d6439c25890c50172072474a50f3857e013405187bd0eda0e743a183930f420c6412b50f18356048a876c1931ce9437e3318248a17f42fc45b804121ce01523cec2fb0f3a095a45bc8b7015a43c245bcd73013643ac86e8ded017a0b5403187170e2a43b471c82b721be43c40e481c503823a546da8dd10336060445b8137027243ca45bc0e50096431486888b701460b1471182650632048c3bc877b0e761cfc3c8878903be05ac2ce8285155d43c604d90eb05aa43c2879cd97008a41da86fc09b21d60b5486f90f18f860e5a86fcd73013643ac86e8ded0042214c6e8818121da38e438b8715056e084471182c5009a009405e90d100c61c4405a81c9038a120c74a8db51d164314072857321bd43be4378788a1db35cc04d90eb21ba37b405e90d105aa018c1498711054a0a447048021004a00b44298dd1030201dc3ae873b0f0e43b41cb80b5039207142418e951b6a3a2c072857302d543b604d87c321d71c5c38a90e9856a0ae403782db21c5439e04d87170e2a029405380a9072e0bfc06482b521cb0ae4871c21305211fde43687f6a1c3028c3b687430ff6106a86fc16b01461e24405c86f0ed5000e0b587890f1a1cfc3a3876b1016028c001846ca1bb06ec16a83ad072d026e04d8e62a1b7)) (q (ReplayFast.packedGroup 6 0x23466d284251b81167e3888b2311a2167c4cb81db165a14ec2c38b188b3f15d4468839d07260c645a181a502421c4459188d30d9e1b0c8a6839705760b7c1a2834f06c62d043ec87e10dc221d43f787c50fca21f418983a10e5a037c061859ea29b1c445918b43038207248a68dcc91a315d457588d122f245f64cb9177a2ee21dc8bdc8710fb60d8a8bcc1391b82454c6c451778e222c8c5a1854d1682428c8a6c59d0a8e2cb2468c3630fb2234443a8b410f8a45344cb881b82720c4a2bac7170e26370c6ef84251b4e15d4173916f15d60f0c40d835116820d8c468cb430d961b0c3ec87dd0fc221d443287ef10be1f5443e86b515b21ba418e824f22c21cac31e860d0d0618cc59d481b932e04e46c580d30e7d1ad61a69097168115d66ef87170e260f1471f8aeb05e638fc0618dc3084a369c0d2871116462d0c46987170e2a2b1435a8e29056a0af40ca8d8b01be0d8c3f085750fde21f4395872f0dd2167e2cf90be8d6b370c2128b4311aa1b3c361827d06ca1f843f7887d0aea39c439582dd0dd243441a48ad88aeb1f843f7887d10361c445918b4311a2131425f872d0d6a15d2468c2c3158a1c4459188d311a2028c3b4886d0eba162c2c48a19161601f40468d66a2eb0a4471451739b861b3c361834918d145c65dd838516ad31a68b88373070a31a28b8cc1d06f22f2a8b7c36322db0e84849d0930fb1439e87386090d3145ae73484bf1ce145a60e0839aa2cf03a40bd4425837e10920cac06d0e2203a40ca8178a2cb0e141b15163899a1a7a439c87510e6428a8b0c3630fb221d442f86fca2bf36f43388dc8a173029c06890b8a2bb03440a38054a2b7133405c5149807245228acc2e322720e6a8abc0c922214556171869ea2a703a4429514f8422090a6bccd79229e35440bf8d54a29f062c0c08d769af335e46db81851aad45361a8834f0725452602a80ab0d3d44660e29118a27302d434f5131a2a2067a748cde5034a36aa70ac1a11c2a00548858e911ab6053488cc32b02693a460ad83a901a207f270ad05b1ab637f60a6832b217a01526add1311b32068c6cd480b8246039406f8d768f3b0afc02680670d0e1a3c14480a310161eaa39dc09b00c2013416180030d961b0c70a80c3229a446403480a30ed21cec3ae91490c763a440148037007600f487587bf225e1e741378d5b1bfa123c03d512fa27244bc6af4e918136015402d80d508c23a428a4c09b2292015402d80d5089e3a428a4c09b2292113c2248e90a29342d400c80030d961b0c02e80a7015202ac85e839708620d343368632a233026c88c86a722914466030800301361c5438886cb0d8618ec8a79119227601c4241847f00320f5425791518192015289dc6a71d0541d601d9074a2331c5438880ab016202d405b805507360e5c00c8037007600f485a834d21d612bc33384811cfe44ec88c514f80061b0c365863b01361c4406a805500ba004c00c80370076117c8758e7f223244ec2638482a29b1c4425884b9097e131426191491cf639e40e4914b8b8216ca8a4c71120e63a0c06a844900b944d626184bf097212c489a91071ad63a0c224902f806e40ba8a3c7111c5e41cc7164e1580c2385404d514590ba1e8289dd13b1bfd44e614d82971be1385670a81bb075203440fe8055221600545d54e159c2a015406a90d98d4e379a70ac717002a00dc01d803910a643ac6ab819b1ba635e46db8185053609bc50348a7829a01523a1c151026a005402a406181360b0c0018e1500c21d0c0e2832b02ca0e4c1cd839d015e02dc16d8e0b114e053409a48a7884a36ec6ea81a322821c5c388802301ce120c6bf81991c3205fc33888a71522028c2b987691c3a1cec2d987910b6a07823a1c00300c2385404d87111b3e1d0c0d281b31baa38748238df38d4e386a030c06100ca019c6dd8e0b038237ca70ac0bb018643646ea47438006367c89c804b0136450416180a30eda1d0c3be87fb1c2a37541d48393063242fa70ac04b2282451409b81391afe00e402d844d08ae118470b8e151c420f2c3058422a28b44e48a1c04b0249450638884bf098638648398e16a17f012c85f50d9817e43646ae513981ba039489c513f86221e141b1513d90ea1f62748c6a70d4a3a4273fc60d0c2239fa89dc293052a1efc717513990a636ea89bc0b5073544d6388807120e611fc6b4849b1cf144ce18890a1a1421bf2898c1a5035636da474c7111b8223a472d512f852a356a896cc1d0d1a3052474c8e91ce944ae3e383109cef38643088e768ebf21bc3af5129a05220ba893cd690a6e35ba892c6851a45448e020808ea243019c026820f21ce0a2488fc79f10de1eaa87cd0f90f4144760fb83c8a23701348735119a2122eca88bc1a303024456051807922271da4436875ca22301ac01b808ea21f1a1c555510d8e2e442c02b814702820662885c717006e00e40ce51098d0e2eda3a5c4c70e95441e25f84c31ced1d3e40080a30e9e1dca882c76d0145440e3538e30a1fb21743fd50f3809a013c70b50e7841e0962865ce4120af184472c474b80d61c443a54e5987a2108a6f9cbab05b6008414848e983ee16ca45ac711097e130c72190731c81109603690ca8007000c87587bf01361094713809b0006109416f87170e26019c45a88e907920e4c1cb83190672029c0d081c90382) (q (ReplayFast.packedGroup 6 0x73423383c28707039c03090eb08ca08cc0b6871718d21c4c1b881cd07860e0c6c88467827205844da43838e22300460e81cd18d20dc4393859d181223a42a38d9702723772119c16d183a0e1c3888c01084a0734634837104660e0c0e18daf0e4e16748bb8db487071c4c38b8c6906e2073485583c484671c446008901183a23fc212806d0e261c5c6348371078a36741138233045e2d5c17e838302ee2eac0cf808d004603741538be9090236846d5828908ce1ec400888270e910e0e21287d882db109403687130e2e31a41b881cd078a1c441c1838512ce21248b880b3016a070c6d7816d1b3e09ac868879d04ca18246d08d9d004a08241178483051236ac3d584bd0d3e21bc34b8db482db10944249171014e02cc1c2806d0e261c5c6348371039a0f1438882531a9205b40bc819f1aea00dc6c24d758e261c5c6348371039a0f14155830482db029c2128d7500da00540b68d85155e062c6a982ab011d45c62128849070a01b4389871718d20dc40e683c50e2205dc5d5819f004200540668dd31b3e094c6a490ab1b0b367411a82711a8636cc331805890930e14389871718d20dc40e683c5063621245d580211b0a374e16982649b0b073438b806d0e2205dc0cf8d23215637bc1178bbb011a162466f4849838602cc212831b070a1c5c634871306e207341e188491afe04e40b08a0290931c4c38b8c6906e207341e2826b0f3a0c6c1c282e71092350c11a8651062209dc45bc7cb0f5321543d448498d761b2c36187150d9a1804312853888cb43ac0308c6906e2039c38b87110e2645fc1c183851a4625a44b388b7078a36dc2128d9b06363754169826b21a21e7413286091bae374c0108025041208bc0bc817b17760a240cf80b5011a1eac241869f19be21bc6f28ded08ca1a5e4248696916f43ac0308c690e2e1c5445b8d77084a06dc5d590ed1aea00846a8831b1b1235fc1db826505b236148b88d80916f01841c2896918d21c448c181b7116e2eaa8b8c2b5052e45c28c1c061070a37040af91852306341a8c2c0611b82057c0818ddca30714fc1ac517fa2fe43ac03080e701a205748c0c6bb0d9a377402a803b007a42d42918c0f17ea08d40818d7ca2ff240c875806118d20dc438b87110e260f0c1e28db701a6058402a917d802a00dc8bcc19f02f145de4748c08a19343240f0514d90961dba875c06106e231a487591318e2e1c4c0a98155078543ae0308c6906e21c5c389803900aa034c06883c49bbb26d41c28a028287029c39f413f8e2e1c4c0a1813f078523a638b8713078a173c468c2d722c51f6605a81c31b5e1c9c34f8db48f3b0b4c85d472d81a60172030c79d229a43ac39687d900c207041cd82db17960e9c07387170e2a0ac45ab873b845e44fa030cbcb074e0ea485e8903183a039c6df88d105b60b7c1718dbd00c2083c137873b1b71234685e8711180230741cd81c91b9a167460485470a8601723ecd14d21d61cb45e580e706c61f6443a87c510be45dc60d854d136a23446e09179038244c46ee839b016e23a28bbcc1d0d761b2c38a86e10dfa0c4431e8655044a1804607514d9c9e1cb460e80e70d761b2c38a83630fb221d43e2885f0622089411a8c0f0c0218f470a870d1835385637086fc8e5b1cb43cec225227d1cee04d87171b6e36fc6de80c31c2a00ec39d879d02aa0a4c14b8199011e3552855c06d0e2205ec0bb87170042005407490ab048522de45b8176a1570aac0cf406180c23832396d1770dd2039c85583630fb21f743f0887510ca1fbc3e287d510fa0c4418e823504a645f46a0872d229a0d6472790bd216a01528bed08f0d761b2c38a917f22fa1c4468d859d0a8a34ba8bfc7111a2a16742a28d28a2fb198430050ab8dd242ac073517781ce45dc6a686e5215537f66bb83a91b6e04e46cc803b1bf945de07383630fb221d43e291771c9e37040e0839b05be0b547088e3d22f709bc18851778d761b2c38a8311044a08d46a1870d0c0145366a687111a4216742a38d34a2631c446008c1d0b3a151460450eb81ce0d8c3ec88750fca422e17a83a08293422c3ec40e781ce05245758b4306f20734431c3a30ee345ec3f3414981ce05243b88dc3075237023b8c0e70e222c8c46a88628293052409080e70e222c8c5a188d50d9e1b0c1b8838515b20d0c1a683b716821dc4431c1b702ee07dc2c28b2c8f8f2194431477196861b8438b87151b7e1bfc43088710f8e1f6c1888367044a0a5413e82b11589167e3b880a282cb370c2128da68293039c3888b231686167c468831321d610940a48165132e370c080837914322bac0fb8b2d0b3a14b46e650eb8b3e23441898311044a039c38b87151b3206dc8768d5302be265c0818b1921d60edc6d182b905362b12875c53f06b91ad686e90ea8b3f23445a187c510ea1f641b1837915d6459456c87cf0fde21ac35a40e79686039c1c28ad90e2e1c4c1b8837915d60f0c1a68b410dc20d2c2cf88d386261f3c3f7886b0dfd167e4cb87170d761b3407d810302022c6450c8523033e15d601e915081cf235438b87110aea039c6db91530382214c0bb8015033e45dc8a840e7a2fa04dc2cf857511aa1c5c38888d101ce03ec469832b1b3207044298177002a44c2469cb4315b21ba418f917b0fa5039e46981c5084a0cac09a80e71aed234e6cc91531ae9) (ReplayFast.packedGroup 6 0x47ce8f98db4a3f32ad41bc8ac8a2ef170c2d950e3a1c645dc71250e187a243828fbc067217d47d66e584c91b8d47be36186cb083218ec71991f123dd47ce3388da0a3e338e43088e0aa3df38e47058da10e4e0c6c60c51ed8e221c54036806b00e2355425591db1b91474e1658e0a9b5f06c40da8daf084a373268dce131ce21c4436586c30c76399c3088d1aa2931c4436586c30832184431d8d1f0e4e474a6fecdfd229147ae1cf9148916b22d472551e9896246328f3c6930845479637090a0a37346e471c51e39cd6132473351e19c62132471651df8b7625028eec35f1c65476e2458920a3b30f448c451d79c66135471651d5835a06bc73650b7a16e028a866c2c52199473e73891cf1c25474e7468e3301b647228e8c1812309473e38886cb0d861064308863b1a3e1a1c68d51cd8ff2472e4378806a39301bc16880b888ff01c423f51c7819a02e28e2ce0b1afa35728e1cd671afa38a28e0c7111cd6411c6ef51bf86720e6a8dec0cd236d46ee388848380e2120a8dcd1031c4946de16980b8a36b38e46be8d72a1a30b8486851a7835a01948d351b3815602dc18251b189b246b28d7c4cb09b23a4a8d6c2e10d3d46ae16082cb1c1946a626c8d74a34f03948d2c31b217d35f61688d7ca34721743fd9056a3430c641cd4e71813639c28cfc0ab060d4676051876d10ba1fec20e919b8c121a6a8ccc4d30d3d465e266918d85ba1a7a3a5ce331abe38c42b9874b1c5d451e3b7884b104a1dac43788071c5238b48a38dd71c6638e42368727090a168c2da85bb1c62111427b413f8e2238a46eb918d1c6638e439385a303ae0754627813f13dd1dce3b980a2a32b36bc2b98daaa1873a542b990c2a32721743a050c38e22430a8c8c7111cce39b483985731cd1463e8a385731c6546366eb817f1b01462e05380b30609457e8af8dd0a31319c4239518786e607728c2c7110e4e15cc54a51838d861b3429c474f8e9e1082883d1071d0212ec74551819cda071c6d3517f8ed2028a8bbd0e3058238a28bac09f1b7a083c8694d658e2212f42608d64a2e745cc16682cf1c2545ce71182cb1ce1169639385730b4945c63888e291c5e1c9c2b98d1ea1a7434c12c4ddd8e2212fc2618ddca2df06f40e48dde90b721c442d86b69bfb0dcc6fe51498e222f141c28c4ea2571a1c60c5123816a444e059869ea1f302cc0568209041e45d2875ce39054a3822871c2c7057a38fa868c62d0d41431626290c4a16f43e412d4dfd8e220de46024ddd9bca41cc6f14d91814e02cc18341259b16037c0924827897a028a3c5d1010f151ec641387b09b0b01bc8714d7f9afe3742152c213054935fe1af8e388feb21743fa48018fc620026bec06b054e0a326bac2d70d3d356e88980a29837084c1214c018ed6028a521ce2506be38fa1c1c06f07050a9603782a5051d278e10890b6936b0394091496781ae259a4bfc2d5072d259e21286cf0d8643743a4834891d34534051488b90e244aa0bbc06d0e2e1c441698301014e03340bb8889975603a40cf488786f20e82424c7170e2a0ae415b880b85a20a423edc3a50fda1c043f7886a8f5f21dc3bfc8710fb51d9e42587ae82b3029c18340e782b21d9c6df80e71aee00e402a80a901aa45246e586a71ba105660738d7702b237023b3c0e71aee00e4069815700a91d9606b830682db205c3f1876682bf1ec4413876481cf05b46e0815f01cd1d26169830681cf37040308db701ce069c6ad832b1b85039e0738dbf0e2e03ec0cc8dc100c205b41a588491af21d246dc80cd00d604dc18c88891b86222c19782d31b324344180804b101636f404f82930efe0b1c106884b110d222e030816d1b820d2c0a691729113039c6df871701f606646e0806102da0d2c4248d790e9236e4066813706320ca419582d51b763664180804d0416202c14982a70efe36f404f884b058a221e3d782889093295c55787d986f245ba073c71701f606646db806102da37041a580e70fb2295c1cf913f1b8609bc1948dba8fb306346db474980d6033415591228aab07bc0cc44658f8e1fa2113c379227d05b61138dc106ba03ec35d86cd08ca05b429185550d2f00f402d44658e2e067488591508467034c23342279b8203ec03080e70e2e1c4c1138101046636e411a84651b7e09bc13a8dbb1b9e0ca41e2859d81a2119e230805c88cb1c5c1db80d30332015485a8aa08467370407d8dfd0465089e6e082271b7611946dc913f06e208ca232c0e7046a09bc4fb8dbf216a41da113c8891116221c5018dc100c203ec18c80e7065e0ca46cc8dc30362202c1c3877f10961ebc1198db9044e08bc1448dbd0707086416c829084671c5c389823320b641dc1e2423381f61c5c35d86cd00920104291819d02db05b40808103150905b64f1810512fd018638b806121d611940e6816d1aee06641198385155e0e0c0808ddc87071c5c23281cd21d605b40cc806104660e145578d77020a150468342338e2e11940e6806118d21c4c1b883c302c21c4c38b806118d20dc423281cd078a05b48758199148635e4066918101cd05b6389871700c231a41b88465039a0f141e190eb01ce1c44036816d0706070c0bb8bab033e00840668dd3046635fc8c08c1d06a242ac60d83131afa1f3c13887ef10d63852119c0e700c243ac232823302da1c5c634871306e2)))) (q (q (ReplayFast.packedGroup 6 0x47125f3c31b06be36823a1c35f0e85229e36186cb0c76441c87987170e2a12ac0cd88a717ce386c6ae8dd50916060451b838514f52f9e38a84ab1b5a35a45f348a786be229a875d183084f04fc05a8d7522e6441c8798065016602b438b86cf0d861c4c0dc81c706be436c152829102d20d041e18dfd0ae638147468de91afa109c6b750dba28e38ca453c0651d2646d48758ded084f122c060802d222d04fe38a813f00de35f41688291002e46542138dc31b9236ec6e88d5501a602e445384190a5639e48ed90db23ea37342558dcf09161c9c3068cda914f04fc03782d1084e034c05c91951ba236ec6e48dc31afa1b3c36586c30e2a18ec6e38611114e0d246cc831b17ce3064255872709963732213d195027e01bc1688291084e39c406980b9225a10648ed91e30d4639ba896c13f04fa109c8e182a51bf200b4709804d232a45ac7388e6900ca01bc16882910412399c1e88611114e369c07290c380221cf443787f91cb1356e38a84ab1ab6430c896831b1c361a8c710512d97ce1a1489650c39c460c6c86151db81a6005c8c8c44f00b1436e06990daa1871c4474991b52186122c5f14e7981b6132405c4427827e01bc16882911cf2005c06980b9084e01620b4c0d302d139e68ca9173027e01bc1688d7d0d9e1b0c88388a70692477c8ea8e791c3236ac7418d6b0182469a73cc7151afa12ac03782a505a20a34149829100ca1b0c365863b220e43cc104827d232239e46d691c51c3637bc24580c1005a384488b91db1ba936b638a84ab063636b46a98da9091618441c28cda9cf335f413e8be71ad247148f08e1a97cf1c445f38bfe9ad3184473c8d6923c3122c5f4869317d92f9e60a846917cd46460328db51d2646d48758e8101ca46428efc6c30d9a229c29c51d581b646a626580b8914f04fc03782d10522034c4535195827e465426b84d9015601bc16882910d861b344538538a32b0b4434f5193818242fa8c8c3d1005a122c060807b002245c68c987609ab71c542558711232a36b46a9848b198a0e145f148a780421b3c36181690682053c09a4169802e229a0a0cd5b00f504fe09f814122be06b40d591d51cd238a47388da70a6e19c40b48d1a828305046e191a91b5d05068d491d4827f05048af813f22e20d7c7348e7101a619c472791db0a56452620c8711232245242248059007200dc8858d791521476e06983b723af056c0fe910b00a9473e2b99195063638728b8c13f0282457c36186cb0c7645c47348e131cce39c406986110ce2346c0b38e4f154e442c8605171828204fc1af915e827f05048af86cf0d8604fc1a48e291c5e382c6d08e3906361d0c20c852b11e1301601b805891e31c44719918f0e4e30123a1c7110d961b0c716863b23e215b45ff41418d9e1b0c09f83490e2a0b5c46888f101ce370c6e48dbb1b32372c069831b0282135c05c806b0e8647b2478c13f11e2050420c84d70a56234416b87110e2a034c05c806b09560d7c73491911cd6476c6b348f191a20b5c36786c306921c4438a8e291c5e382c6d080d30636050426b80b900d6240c47a8743895611a447841418d861b348d48538827f04fc3a1915f0a6205028a4ce6d1bbe1c4438985cf1cd616ec6874141a2920502831d17120c5050636186cb0c76034c38b835f1cd2384c7338e71239e18443388167154e442c0a0515fa2be039a85ac45f0cd242d402c47438e86452606b86cf0d86051c8eb83b70682452409a51d7828e08148318543221945c6885915ca29300548ae474391a2474c8a48dcb1b6e03143a18d74a29335d4468813f23a61d0c1af85748f133a0c0628de48aeb39ac0628dde827f474c04f87111c5e382c02685751c7212fc09f81470b4a028c8a4814701a636f47199147089a01722d2ce2f1c7212fc705804d0eda1dbc42e884b0ff620942d287891c6516967178e39097e16946de5149a08e480471851479c721b2c3618e2d0c7647c48b8413f9c5e15d471c84bf1c1601340698dbd23a6027c38b87110d961b0c6eb91d7027e028c05e80c51abe38c40358037228e117c22486331cfe45c471985b309da02440a0c199028201528a3c03701a6017a09fce39097e382c026876d10ba1fec09f87898a6e38b41e891f1084504fe3b7884b104a1dac43787891bae38e425f80d31c1638a471987270ae6168c09f85bb02d645240069146a3af375c7178e39097e382c02691d30d961b0c8eb80a3018a38c48f084cb099247c4719863b22e1475e71c84bf1c160134069876d10ba1fec8ef8e3323ae132c1e891f11c62107421984351c5600f402fc14f00bd477e3b7884b104a12fc2d2c5a51c5115d68ef81471aea38bc4688e310966382c02691d3013e136426b8575014648060608d5f100f00dc8a845759c5e38b41e88dbd1c6615cc259809f0ed621bc403846d090e122c71585751abd477e4688e3105ae034c6de8e2f23a61c443898dd7018a1d0c8d480b90b9e38cc2b991dea3a7474c16382c51c25474e8e98e288e87135c87984d90962234404f80a30eda21743d092010e86480a902c5731cb5480e05582d7060d1d0e38980ab0e2e0f0c90183190e85480e26b90f3240a0d7c9018dbaa40b135c8798e1324070b5c107919b04b948063b7884b104a12c47178dbd1c6238cc6eb91ff8ae647f62dd85a0a3f712c425d90d11ccd) (ReplayFast.packedGroup 6 0x6b403284271c32390c6ff8de5009a09bc1cf80c323d21ef2213c13f02d20b7489c87150e2e01bc16e828d0522084c15c82090042109c26c80c90171109e3898717078a1c446d080c90172133426b85cf21e6209c70d8dd5084e3872413c065035a46ac413876d10ba1e843898717078a1b3c3618df7069237f42b991cf1c0a09bc12b4df780ca06b48d588270eda21743d0919b04ba096418c826f026a05346fb4da18e221c4c6ec8e47019215cc05c84cd0b9e39142dd8c4906f2344a0b4d12302d12d3e09f835f0e2e1c5415a86cf0d860d243888e251c1638cc6d085730636346c5a78d5b225d229e22480588e971c4c38b813f078a1d2c453416982d237be1af8e2e82d304fc0b48def06be385a73fc03720cd385e3889047235606b47128e0b1c66013425e85731a36385c710c03720b5385e0ad8711208e38cc06c80651abe02fc051876f1096209470b81ff0b6a168270bd10b20b537be0b484cd0e22452c3a54db38a6e0d226d6c1ad00ca1c447128d5f1bae060405f839f11d3078452b8a4f0f2e11ac4744c158ede028a3a5c7130e2e04fc1e28c1506be1d2a6d3c5731a36369c6fe474b806e01cc3898717078a136c36786c31c4a375c3a58da9a3d6346c6d3c349029a454260ac71703360d7c3888e251abe375c7198181073e15cc5274169827e1c440b48c151b3b13648bb4c15982a0d7c01b8e330ae6346c6b4c15b22a1305638a84ab06be30526adc03b20b5346e38b86cf0d861c4c1a083c11bf9305638b8715056a1c4436786c31c4a357c7198e310ae6122c5bd8cc5225e0e1401d905b06822f8a0b4c13f0e2e1c4438983c502d2032401b8a8f09b22ffe2d98aab8a8e150c02b4a8f86be229a413ca411c8a379c74680c3104d290625980a3018e03146ec48f188ae129a453c7130b9e1c447128dd71c6638c4213c39f06a715cc2dd8c4882d31c4c38b813f078a1b3c3618715095605a42968349114d05a61af87130b9e38946af8dd71c6638c4245839f0b7630ba09fc13f015a02cc0d081691b8637246dd8069009a0b2c891915f1ba20a946be828d052212fc6dc8d550526005c01683530282030405e8dcb20ce36da1a9c48f091637148248dca82d304fc0d080b3015a1b2c3618065084e05a4709804d21f22a3c8b98e7122d60d4c71491c3054a0a446fc802523b618cc73790450c1a09c473580c121a50d4e0b48a8f22d639c48b9813f1c2643e473484270342029c36786c30ce223c41a4835322de29042248c05009a01946b380bd01461dac43787ab00b20a2401d82991bf1290609f8169084e384c7348a8f1ce219c447886cf0d860d241a9916f037a45ac8b990f9009a01940d080b5014e02b436587150aea028c3b5886f0f560a241498a41006e024c8c884a70c660f4c2218430948339ac73487170e2a359c255819b0916060453b43538396393c0ad83b706a523c605381b9038e45220b4c427027e02cc05686cb0d862a3c0b48e8b06be38bc148802523b618cc74490450d463a0a0b4c13f016602b40b48291004a1b0c5478427016a1b2c8ed86330e8711342184169827e1d0c0de8169151e45cc21380a711e2112460286cf0d860d2438b819b06be1c447058d5f1b42375c18d81810ada28ea478c35f14811d0e36786c302d20d245478427083204fc05980ad0d961d0c13e8d7d0522009447891db0c664112478c4190d961b0c8ed86331ab51d0e1af8e391c16368418d88f082d32a3c213813f014e02cc05681b9038e05a4224910d1556005c01b82910e852aae05380588e870d7c71c8d5f1bae47447194169827e071c0dc84270832029c05980ad0e2e1c4c0998743052205a41e183068e870d7c3a14a8fa24604fa520c1bd1c62375c7058da1096603148d348a78e2e1c54255819b06be38c46eb8e0b1abe36842458181063628da3a1c7130b9e1c447188dd7231e38cc2dd8bfb070a344a213c065027e02d48798d75220e109c7348e131ce2399c87c83d10c221d0c6d380e5114e19c471491c3054a37e401690c2914f1b0c70980b51aea39c473386110d9618ec38b8d1b0ae6059c7368aa71c9e06f40cc815502851d0e70980b51aea39c473386110d861b2c31d87170e2204840dc91811bbe15cc68d86711c52470c6be818103362a3a213c6c3027e02d46ba86cb0c761b3c2138e191d1639dc60a80b51aea3a2c73b86c30d9618ec38b87110372071c74287271a3e0d7c0b38e2f155635f40cd4427884e04fc05a8d7522e61b0c365863b220e43cc03281a1014e02cc05687170d9e229c1a48d69037a36b43a1827d054a35f4146829103360a4c1048a4117fe385c6cf8dd5238a37bc1e880e5030200b405e801122e201da5ffc31b1b52366c6ce8d53216a184405e8db317cf09c48694a4194822f9c70b860b216a38825f3ca41216a39fa520c71117fe059c52047438e862f9c6dac35f1c1536b636186cb0c761c5c3888e231b6a3a0485a831b1d32183c5ff8d7f02ce35f40cd8a409ad3460c453c6c3027e02d46ba80b3015a1c5c36787130372071c1af90db052205a41a083c3240a37f2213c6c3027e02d46ba86cb0c761b3c2138e191d1639dc4538c15869236ac18d912b1829229e74187130372071c6f285cf1d0a16ec3938d32884f04fc05a8d7522e61b0c3678427069243ac0de88a700e635f43a18be706be)) (q (ReplayFast.packedGroup 6 0x187c72c8dc683b304fc0b48dc30e261c5c1e28dbb235636fc6db80c31b9201a40d3804d1b9a3594051876910da1e441cf81d90ed623a48af8dd100de1e843528dce91d30134266869f0d320b7430491748ed7035413782731b722b0c6e741d99b9a36dc0618dc901ce1c4438987151b96173c2dd8c4903c611a409b8c2f100e12aa0b4c13f02d239a471f81d9039a23a4738876b0d4e4702474c7110ed622d60de8d9c8ed7384c73685730ed6393a3d5c03d20851dae71f8d5b1bf209bc2d28e3f1bf21c5c38887151c520ac414a8abc83b305a409f8e6900ca377c0d181d922d622d47278e3f1bbe030c709804d057e028c3b5886f0f5639c417280d508be23a402c8e2900261e82474c2bf0e2e083c338828905260a5414b8df91ace00ec888915102aa066245ace711c7e229e3528e6e8f43035438b871508be2b0c02c8017006e0ae414742e59ce238fc3538e6a83b3393c70982e503b1109e16e86a086a700ec02c42e589b21c4c38b83c522261c4436786c30b66151c2a2852d06920d6a0eccddf03461c4c38b83c500ca39b425e857303b2465c2668e3f0186013415f80a30eda21743d08e2905ca0afc02682f521cd0b9671480d51c7e0afc02687170e221c54626828316c61ef41588273158639ba0eccddf0346019471f80c3009a0afc73684bd01461dbc42588250ae647f47354169827e1c440b481d905ca411c1a98e4322763a2a1a9c169027e1c440ec82e5208e109c1a988a71b1a07642d28352914f169471e469586f22fb21a9c13f02d2076417283530d2a0d7c7134695837a03448eb44279afe169473143538e261c5c1e085a500ca06b48d587130e2e0f041a98711208e290c6f98711208e356c0ad84bf073a06b40328807009a1a9c6b68e0304de209a1a9c39d0e22411c0de8e4b1c463a4c0688d5b0966031c7048695084e35cc1498295222238e40fb88a70b650b960ec82e51bde169472a42e586a6076417288b50b4a396a45ac6cf0d8615cc6fe906306910b968ee813f0ae60d7c68d82e51c150d4e0ec8169027e46ac0d680650e2e1c4c1ce83c106a638647218e851ab601348628dff04de209c7108d6a86a71c4c09f8717078207642d28352912f005c02a4827853602fc3de46959c1202fc14d84268b4b01bc068815b1ab6015400b803710920a3a1a9c713027e1c5c1e08db505cb05a40ec8d7f097e3884026813f03b20b940b491ab035a01945a7835f1abe02fc2d280a285cb0d7c71241d982d204fc8d587170d9e1b0c38983c505ca076470c8e431d163794026839f0186209c74281c7069236ac634831b0d0e2f3a0ecc2e50e261c5c09f83c50d9e1b0c0ec81c706920d4a213ce231c12013413787bc86a715b46fe41d98e261c5c09f83c502d2109c1a98e0d1bb222d47258e47009a0762172c7130e2e04fc1e28169235606b4032871105ca38647218e8b1bca01341cf80c31bde209c7428695006e03245ff84b1121d1a567218de50186019438b87111ad6066c3a58181016e296c52b85b30d2a16d486448279bca3a2c0d680650e2e1c4486287270146313c3b4816710da296c3c8910b033607840ee80c90b7604dc8328e8285cb1c4c38b813f078a05a438882e5104e0d4c44b88e91bda00dc0648bff09964362474d1ab0e2223a401b80c917fe388c2658df291d3030c1cf81ad00ca1c4447484bf006e03245ff890f809a01bc05b84cb051a0a4c15486a70f7a09bc70148e9873e06b40328711006e03245ff88a7809a01bc05b91af051a0a4c15490c704de382244bc59b235606b403287170e22066c3a580b70b6616d444b8dd51bda37746ab804d017e028c8d3876d1b36217429b87fb20ae378a44bc1ad00ca0e7c06188e91aba060444b88a691d306b4032804d114e06046b984bf234e028c6a9876d2346449a453c71111d10d4e3898717027e0f140b48711122a229c1cf83531c46450470e8573121e0762453c0370e261c5c1e286cf0d86369c6f44353819200dc3898717078a29040d68065018601348d584bf01461db442e87fb0e261c5c1e281d91ad2229c25f804d06a535a625f804d20ae39ea520c0370d9e1b0c74a85731b5124563898717078a066c3a580a91ade0e7c6b48a41009a24543938e1c9adf1c5c0cd8ded1bd215cc8c28d1b1af21dde01c87769ad31c441cf8a41097e07646b78d61830215b45274a418e223a546b985730302293a1a9c7130e2e0f142e7835321b237b21a9c39f06a607643538e8c86a71c4474983531d29209e3898717078a46ac0d680650e2238346ec88b51c9601340ec8e47104e00dc0648bff009a132c26a8e451c8229041e886110eda21743fd805908661072413c04d035a01946b080bd01461db442e87fb234e368c29b90ca8e9701bc38b871521ca0a320ecd1ab035a019438886cf0d8615cc3938d1b1bfa313c1a4814d13de076c0ec85a30146453441242e5827e05a41728a43084e1d2c03580c90172132c1af91031c711d2e09f87130e2e0f14521819b06be46ac3888e0b1bae357c026839f030236b42c28a4e884f0d7c3a54169827e1c5c38a816900de0b741468291002e084c15c84271b42209c6b48e549b4305a416e9138904f1c5438b813f02d201bc16e828d0522084c15c84270196005c05c84d91ad2481468d442782d20b74037829104260a34149813f2356) (q (ReplayFast.packedGroup 6 0x1b3c3618177036e05ec0108dd306860edc4b3417781460b4c1c1809f084a1c5c36786c30e261c5423483c3068605dc3ce8575856e033418344698146027c2348dd3002e00845d580a7218111a605182d301a6027c138805502d30d2c183412580da070c8ea40a3813e01b438880a3036e05ec010880b0e22027c03680a3036e05ec00a80d7084a1b3c361834923a62904388806d036e05ec06e8015004239d406b90ed02c6018421286bb0d961b0c38a812500b2015409b81ef027e15d40b490472092117c22485ff095a18cc2d2824908d221246ff8e8b1ad639dc14c8b5482d305a438a84ab08d238bc7458dab1d0635ac03381b1024612e406090fa8aeb1c44036817b01ba058c03084250e2a0b5c46880b9095612c426c8daf02ca38bc6d58e831ad6019c8c941658ede37f209fc6951b49049606b90588147027c09f8e6904e2034c03687170e2201540518d7d05a20a440108179033e055472740a384e2034c02a80691bbe058c0b281a5084a05a436786c3069201848e98e290ce239c44688e6b0aea12cc051876d10ba1df47278137034a055409242e58f8637f20cace270ce2398a09fc09f04e2034c03687170e22015409f8d7d05a20a440108179033e44c4183413f813e109436786c30692034c1388059027e45cc0b180610e2e1c4c17283c30ed611740ca476b81a61e22138c0390ed5065606984250e2e1c5418482b7032a00dc8a88059026e157c138478980da1c44183890f0166459a3b5c06d0e2e1c448be45a5a3de38b2234cdfd23e611a43fd85a484e305a40398037148609c470c8e911c5e1e247458dff1d12083c03391350c1a2f9a138c16900d247cc45a81b104e219c46cb876b01be209a138c1b11c16375c71c8e311be238dc18d80c50c1a09c485b4a4381a6016435d86cb0d861c548c884590c761814333490f8e2e0c1c18480b30556229e0cf8e74904f05a403491f3116a028c3b6885d0efa048c3fdc31b1c1619c4711413f91a20b5c04f84250d9e1b0c1a480d302c6018403687170e221c5409f8d7d052212ac00b802100aa05e40cf913102aa37f472a87c388d2369434a85a4827f0b5c04f80d30e2e1c4c38a813f05ca0f0c18082b7006e45442a580588edf11a42d24695863638422d2c69517810b960b082e488d708d481c42e581a601b438b871100aa435c00a803922f104fe09f809e82d3012c0268d9e827f42ac05a8d74813f04fc1c181691b92457c0ec8dc7009e12ec1e882e508d636fc6e18dc101a20e0c6de82c7013e056c6ad80551b7200540148037007a0a544878d551b8a366405f848f03620502235c383013e370c6db81a703b2371c0278dbd058e36fc06180a30eda21743fd839f0e261c5c1e282e108d608443e1826688d736fc17083831b7a1c5c38a8db905620a5455a869b04ea18846e742e582d2372409f838322be07646e383d109760b846e18dbd058e027c06988d105ca372c6e7843908d636dc2d2803700aa056c6e0446b809e069c062919c82d31dbc727876f027e05a42358e3f01a20e0c7148e690e2e1c540ad8d5b00aa37e41588039006e442c01e82951b16359c4538e6488d703441c187170e2a11ac41382b7006e290602a815b1c9d1dbe1af876e922b1134318490f83720cbc09a476f82d204fc1c1876f1c4e03447178e250e2e1c540ad8d5b00aa0ac401c8037221600f46c08d5f225e38ac453c4ad030a123c511476f827e05a41c1871708d61c5441382b7006e035c3b7482781ae1de6169830488d7356c235476f80aa05740b445a581ae0b4c1c187170e2a16941db8d5b056e0c022d2c0d705a60e0c38b87150b4a11ae36786c300761e748ae834285cb0b4c310869a82d304fc1c1809f0e2e1c540b4846b1cd238fc714876f1ce219c417280d50ef2016401c803b006e442c158912f1af228b23bcce711c7e117c45342e588d639a409f8383013e05a4172876f85c2458c8fd8ddf034638fc061838321c60764733804f01461dbc42588251cd646b426c91ff1cd911ae09f83831bde04fc0b48779104e0d7c23548e984220922123c211048d11ae06a87130e2e0f141c190e31c4a38e46eb839f08d611246028dd70e2e1c440cd8d611abd11ae1c180d51c5a23a401b846a91d312fc04f81ad1c4a375c061804f01461db442e87fb07a20e7c38b819b1abe060452b91e714b522d625984bf1d25209e09f816907061de41af91b88f4b01642a580548ef304fc1709163027e05a43898717078a0e0c8d684d9151d1dae3d28dec88d7117402c4169827e034c16983830e2e1c4c38a8307060a0f0c0b4846b056d1da6051876f109620942d045a5856e0c12235c16121ad076626b90d082d300ec83b834b0f3904fe0b481d9027e11ac8af85a51b8111ae38888b4827f07640b48dc900d204fc6e18dbb235611ac6e08dbf0e2e1c546ad85a51b7236f4158826f052a47e2235cdc31b5e36fc0268dcd1aca1c5c389839d0782356c6dc826f104e38846aa41d982d236ec0268dc900d204fc6e191ab1b7e039c38b8713078a36dc0d3839f01860764235915f1ba201bc25f87690ed61ef41498685051e082486947699ba21de46df446b9b8636ec07386cf0d861da425d846b1b8e36cc8f547698186069c026806901461db442e87fb0ed2372c3b588e88f4301bc81d476989b21aa434c8dcf0c12) (ReplayFast.packedGroup 6 0x37f62678dfc9c3b069487d81289c371acc3944e198a76150c2084309855a03340494303861202a418147e9a1061fa270bc2830d0e3ffa709c38521493836046819e9c170b541cd4e098ba617ba702c7330e49047e07481728233047c00a81189c071a1c3954dff903e37226fec3db0861105e2f688271085103e2078019082d37e63aa86b09bef010c24f83d5082137ce284852286cb0de41b24def80c6019c14f4ded8a1237a620385229bcb04bc6efc6f70a71377637b83429bb30dfc18f4dd78da218042ff804907ae10426eac8170f65374620386049b9f1f7484183129b9b1bdc09783429b97166c2be4dc98d0e19da6e3c1f7078537162ef80269b870b6c1cb4dc190c21bfa6dfc6db0ecd36f617a86b09b7704542914db98bbe17740134db78a1215ea6dac06500ce0d9a6d9c50f0af936be03480670ced36b623283a2853f0bcc14f4dab80d2019c6d34da98f8e1bfa6d3c5d50cf1369616d91688fff01343ff90fd050e441400382589b470054121479383ba1e4c03b4da1808602426cfc47f09060f542574d9d808a09226cdc75f0ff136660de80d9235120ce025883320de04aa6cbc02b009602f46c581231b1b09fc3ae4d8b831601da6c0c6db049135fe01b80908b5f16bc6bcc50f0af535d60df80ef02e535ce33f84ac9adf02ac054869e9adb034c6b5c03d209d35a628785a70af5064607481b7032205ca6b3c0c1005e125403d4d6580761d1a6b0c305016e13e26afc45d00b9357605383049ab702340cd4d578b9213d26aac79b08210ed61de83b50e49354e265845d09f9346e226805698d3036c1834c4f896e20122e2c5c5040930161d8872497ff034c3bb4be784fe43525aac1c505aa0e9c1958390969f0b5c1824a8f85aa07248ea473f83922a3a11ec20d05121cfc11e4ac38796106a3b5c1c50ed51e4e3af879286770cec19a86d6951f0b8c83040a3814605aa0afc29902bd290e3c283609483125403c49b588ae016a4b3c02504912456188909f0fce0e82487c4c909ed0eae1d5835c91e30f4c20848d1804a104a45ac7a71002107a453c80521a921d62e084fc8f17450c3c5816a90e300ec02a486f8c1e21b61e5841c856706ac0729142855f0acc39182ae90cb203c273485d85c60e6242cc3fd0cf642042ff48558ff61d443e1484b819e129404947ad87a610520afc02d041a01dc0af82888f370f641eb86d68e7f1e6c3d6415381a2054c39f47a38f4641b4095470d8e1a19aa1a3c6f706910cfe19f86c9068d2126072812a8283018c0a04845809a434a41fc6e522c120f605e9116907701a48c4483980d2476241ac2cb234d20ce25e8e5882470694091482d858a4482415c0450485095e026825680f7018c03d407f80c601fa144c067051105ae032816a883f013c20f441d809e107203bc06300ed11be034846e8837013c20d4423809e108a210c04f08410976026825c84b3013412c425b809a096a095c04b0255049e02581268253012c094446d80d211b203cc06300f101f6031807c88e701a4239482990ca20ea3eac8650fa9209e43288328f6b21c43da474190ba1d023cdc85d0f352016436917e8e7321b439c47ef90da20123f6c7ef0fd91f863f787e08f9f1fbc3e747bb8fde1eea412c82d1055207e42a8844903b215441e480390aa200a40cc85510691ade43a86b6902f21d441f47e390ea20e22ccc7e30b3120363f1882890171f8c40b4505909614123f9c84b10491e5e42587968e7b21bc39e474d90de1fca35bc8590d6d166640e85988a0b206428240118e9a00423a2c74500211d063a080108e7b1cf400847398e7200423fdc04d21991f0e072804b21e11ee6037907c8f1b0354820478981b2415204ac06b0129024e03580928c031b6c300447d80e211f2240c07109010a460378290851701bc145428d80de0a32147c06f051d15f6388857c8aff1c442bf45818e2216022bdc7110af502460358090811f01ac04745ff8db617fa303c6db0c0d180e36d86028c0b1b6c30245238dba148a387c6d90e1d05d6036817482e701b40b9417980da05e22c1c7110b051e1e037880a8efb00ec828476f81aa2b0a3b6c03d103d1dae171915a8ecf19ec39246bb806e457234ac7370e4916963e5846990aa1ee2212c67f05610bee16080c3073e0bea1e3c73506d240ca1dfc037019243d2172c1ad009a0c6c4da42718b66143c2c041958ece1e320bdc3c70e3a0efa0b2c7e31019056601d907682870e9c0ac8396827f1d74051c86d0f0d027e0a18e55013e050c727409f813e10940a18271036e058c36786c30686018405183830e2201b40bd802104ca0b840ca40a3813e058c36786c3084a050c1a180610e26028c38b83c104e21c4403681b702f600548768715027e059483384aa84e3050c727809f0146050c234827102c61b3c3618425068601843898717078201b4388871505ca0e0c2d28bab02f202cc053826500aa0844158809302ae067a2d2c2710d961b0c010826504d202a4170805908c22452234c09f04e21c542d280a708d1169604f827100da1c5c38887151cea05ec074819f019211a602c845d11e105de03180bf053600b403b4143813e01b43888143036e05ec00a905a8287027c0a1816104e21c5c02a9151014e229a0a1c0e902aa050c5d5412381be04e409140a38146027c212806d0e22))))) (q (q (q (ReplayFast.packedGroup 6 0x94c7f848b3823a18f445988bb115e2374470c9610c8e236245dc8b31176237632d8643119d22ee45988bb0dde236245dc65d0c8e25842a489189167047405880af015a22cc376839b117624144b6838511c2259245dc0b1015e196c45d88dd070a2354470c69f0d0e402246fc5db119310ac31b48b38c7a1cec459864d0cb6196446688bf0cfa176c2ff840107fa23242c988c49167047431e88af0e762364328865d12ba246c33e85db0bfe10041fe89370b2624b2457c7330e1d2256035806d03de065a448cffd1e060a5c801473b9122151444a873b016202bc056806f11da0e6c4b6869f11c22592448c73b112222bc4ab8f590b0a2522457c73b1122255c2c689369157198c2ff48a585363baa448c53f1d26224449885871281224629f88909147137c355489d803a099244acebd023a2274762889502ce22ac46f489d80e222ba39dc11d0e76229444e88a3112a3b547ac88f502ce22ae037806d1f3a0a0c48148a38e76229444e88b31146162c45288b31eb214ec4a048a39eb2228c08e807100de01b445582831f3a15b47fd41f983f20f22459c73b114a227445980af015a239c2ca839b127a0e1449e80b1015e01bc34f8e1691cf24cc39d88a5113a165445948e5a0521caa459c8ab016202bc056806f073622cc34f88e1870a385a44ecec5113a23ea452c5911d0a22447ac889d0b0a228a44ec06b00da0dac0ce80fb11270ea481348918b1a1614749892e8e771cec47088910b2a224a448cec50b1a239a39dcf5911ca162c2c288931d8a239a1d4c861028b427c189411d9f2e05147c7873b075204723bbc10311a5047608e87771126165444888e08eef0dac3bb48919eb2162c47247779d8a3b8c473858d11c104761b48f91077204747648777112a16542c588f31eb223d23bbc01d0eed04767c880af003a09941db83a705ce3f5c08e87779d763674789411d9ffe19fc4488777023a3d642cb858b1241224637288a511222274455864d1f2a1754430886710621d542f684930d613ffe1b4806b002601bc00e8249056d3f5e7c883b91f330da4764c6db114319f439247779d9222841af87769f230da4035806f056a0abc33e894a9ec717bc7adc8190f953c8e08083129e270da4776c06b00da0672771c06b00da067408883589d8b0dac035806d1f213af647d8e858b1a3d6c47948fd870a140a3bbc06b00da3a1445043b38dca1b8c47e43a9828a3e3c39d8f970eee3c4c1d481f906b10ea61d983bb07520edc057801d04ca3b147718fd71d793b8e2c888fa9d7b0a4c009801d048601ac0378f631f321b6c392867b1e4601d47718ebd06363bb27ebc28311aa08bc4818fd18dca1bfc76fc88b10c13b161498013003a090c057826500d601bc44a8891045e3b147b1835f1dbe0a5c7eb47779f1e1cec7898777112a22447e5c6e512d308bc18887cf10d63e523bbc969014a1dda7ccc22f04722332791c22f11893b462ea85ee92d33b2414180af015a0e6c4b488a09d9301bc7648ed1030206147914ed19d9201ac0378ea502fe3b427cbc0af015a01c41cd809e9f2b196c37e4f9183ee066a7c7c0a500260d4402a4f639fa23d8c18d8fca9f1b19442f74f8b80d6006c009806d023606727adcf590b0a23d27acc07100da3d6276ac59511e522be6b488f48e77051439d8f13115e059c76a4ec580d601bc0368ec51f2e0a5c7cc4f598a121602789c36b00d601b40cd81ef06b13aee1b5806b00de01b415783b703351cee75d8f130e76236275dcf13120a02bc00e806d1eb2099446c822f1d753d661498f1b802600741214f13920a23b478d838512d93aee7ca831b1eb53a16742831b1e263d640c58eba9e4f194446c4f1b86d201ac03788d9227e089411a82b70cfa257278cc307055d185e30b86d69dab3a4c4a44e8580d601b47c58f1903163b1a0a2c0ad003604d40a28e931daa3a142c58f1a9e3f360415b4f1d903e1f7a78dc54d115d3b562a689489d9301ac037806d1d923e340c58f1a92d3240c1c289689d970ad473dc0af014a0c1a73bc5db0dad252e009801d04912286035806d1cee39ea0a2c0ad003604d44a58151029605142a08e851d9622824a5ce93024223d44a58e998dca3a6273bce771e4e061476a48a18b0e2282767d08510f139ee73d8f909d9b1d6418f4ecb82ce01ac0368f8f1d96062c78e4e99863e1bfc3acc75910d5047600d801302393a5627e84aa9d2701c40368e918a1e16024a5c38512953a1600d80ad1d0a04d2746c36b03de066a745c1ef07853a26035806d03353a16035806d028a052c0cb4e83831605fc7674e81815e02941824e7b9e3e062c7664e7782fe06047554e7585b208641334e6f8086024a736cb1516060f9c5794e6b8e321c4c110c21f04421b5a734c21104cd11ce25d83d1084647342394739809a082c39c4e67897e0f4430884229ccb1b9c3954e5b81ae06ec05c4e5981ae39560de80b89c9f0eb41c84e4b81a221c2723cf0300563d1a439c87310bd391632685f31c8740dc37e4e418baa17c271fc48b090e3ab271ec6ad1c731d544334e37808a046a719c2df04c938c606f80e51d3938be07a875a9173012c45c4e2d8bf60922715c049004d38a6068815d00ad389e2f086f50dad0256302867b0cfa0252712c2bd041a0a541444e238986182c20e4e21816e02ac133801700b1) (ReplayFast.packedGroup 6 0x4836263847c8c83190437e520b87b6133c23e52098bb6481e37986d6a40b131c27e520383ae074c4f8520182ce29928ffd19d0dfd47ee24184c7095d452e0388027022e452a8b4d16914a547e60118482a3eb19343278ca6a3e710246dd51f18fba1b846d451ef86d238128f6c37322f147ae8288606a3d300840118291016e120a8e7c0b3016a473a8f3c16306cd479601180190235478e2c28c3ca3c3138c32e86aaa3bf13bc05c51dd82060c4a8edc6e906fe1caa8ecc0fb02c606728ebc6f30c7541662ec86e320b147561bc8e15210e0d828e9d1e5062547461ee83d50bfd473e1488025090547161fe88aaa3871a343218502a38306fc0778174a37f089430251b981b213f28dacedf0e0144ee32686ac90871b8489d8842a103198484051af908246ae42786aa9f1f1b9c7c751a78baa3e3267fc68d19fd0d46841831683d707ac1a883c2a34704140818982a33b18e4430519b8a261b5a8cbc5130262377a8cac6930a05464e28980f8a3231fa41d2446b8caa11aa8c7c0190491462617f82b89c0b1b64702518586ce1e141884d038d0a340a439c8730dfd460e343864d216146063438502a2ff0124257517d8f9e0c4a8bccdad204d45de205917584821812732c68d1cc945ce20584ae9c3b012c70e5171820604144bc516f8dde1b5a8b5c2d1060d45a60ea89c0888f111c31d8666a2cf0e148b291618f5e1caa709c6e91c25240e320890280ef030c03b4ebb8e3e3aea419c1b3106501ee016807a91f71b7447d4a418182290272dc2d51cb5362e0158d8a907712fc41d4839897620e22cec15d0b39435e0e190d6a16f00ac85b4965838a25923bcc0d30ef1457e31f8e08a2bb0dfc847485d83922172091c04b024545460699190a29f1c440bc8023072a02d424181c1013d453623f847d0a12452e1ea8522a2930b9c1e2514784720a828a0c0fb062d44ee3e386fca27307dc2e74f8d846a3e3289ac021002a0922898c21104d144be3698636a25b1ac471cce390e0144ae01d914e883f0f2c20f42fb852a0bea893c4d3084d16ce26c81c90b6524f6107893ca22f161c88b5121a02640643388ffca2370fac72051178b2a164c53751078c9e441a652c64f0c8a196469e4ca1994232943428ca899431a343438ca0a2271bd42ed863095f7190c32d8afaa223034c183510d98fe0414532510ba20e327432d8af8a20f197432c8b36a2070fac1f48af0a1f718fc327864d1945326664e8643193143e642886aca1e7053c22e8d9c84af082c16582569aff03246bf50f18a1215f2876c1c3023d43ae2f18026a1631b84858872892db187c4b647b984321ee2503ca07045e08d45154a07940e08e450b469b8de618c234cc699016e1a6a873c68d0e5621e43ea831ca1cb0b4c13350e3879612d46b3876121fa106a86dc03d08b2015a0fec1ff11e607f2481c6e30ba6240c37e4e178c22385a03bc18b00ed427684e872892bf082c4af50d98a82104286bc57702e9435635f86b90a71434e0c58793817a1e4a868d06f084543362a384fc9dcf018c0348ee6a197121420850c9834a431e06f9142a18b06cc8a150c38ace05aa03bc29b00ed430617983a4a16f062c05e8078827f00cc09f50b58bfe42ae3688522a14b1584851c5070a45428671c86aaa10b1bcc29c407b853601ea840c5db0bfd41f64338700980b1684406878287730ee4602507785064082838c20f1089419e7ad85f2a0cb0b1488d506390e638521d8c3b118d1257e137895ea0c34284189505b873a0dba82cc6fb0d6e217a82bc7fd21fa41b48828005228541562ed8600a0a319b433585db0c09413e2bb875a907b019441e4639a13e0c5a31ac6390d8a18d2824c5d5208f240c38050438a0e37a2820c6e10e5140ee18d82cb1c3940e633f808d095d40ce1bc90a2a0130f4423648e38356238a7ffc54106b93fee11a83109faf0ea43804f9d847217ca3e4c7c9062522be378834d115d3e5e17a83a49f233d6c18847a38f4609727c7c68d0e513c7e1bf908f1e270e84775c7ed10f938361b68e0c9dc7211476ac00f08453af62ed86369d771c8478f4e85802e09924afc2bf108904fe06081af030a15cc520813f12bd385e16682589b3b00dc0648056936b00f44da49dfa0d610c24b6c4d70861259616f91be92bf03840c2816a92af42a41324849835621224a4c51107ba1b5a49ec2c504b916be23a85ae8f1706ac072817f02721e2a49bc36d0336067c074875a9263134c1ee847c925f058c231857e923324644bd810315012466080810513bd240e43088310bd923ee28388f58dee1b5a479c73520e123b601c805a91cf0fa446ec5d50bd9235609786f70a9622ee287857b1bfa14e21f3c3e70ca617b2455c5db115522ce34384178baa105c33948a18d0a1764339466986da19fc04682b487670fcc2028026823b1cec1d987330db20da47cb88a1023a0ecc33486ef076519a645785490cd10ece45980af0e760da408e80b100d601bc45d86670cfa1a7415b82250765233e7f08feb0ce23fca1d9c0af003a09941d98961120a23644b282530d0a3fca1d9c3b3226522ee459811d1176233c05880af11aa1a743429018917722cc08e80b1015e01c403788bb1ffa404c34e895f0ce2406245dc8b3015e0474058869d015e007413288bb11ba4062428c82710a1237634289029177)) (q (ReplayFast.packedGroup 6 0x99a816c6e120594276370909ca6d30e145e6536782e216029b2c58d0b1e32e29b1c6f70a260c3436b50a78dee429a9b0c08d09554d7e097833e9bcb37942b0535d861e1e6a9adc04702354d661c28bc2a6af05bc2c041338266377a9aac7d510f14d4e07580ed0dad4d4605580b504090f7e28883de94870c441bc8a429e3f0bd478f534f86f239929a6c08103354d2e28b857c922b0dcc48a532d8a764cb2924c54b06b148d691a924889ff1a1c27f5331a66232029a4c2391ec54d1e41888dca68b1bcc3195067a0ce0c421f3c5d507cd4cfe13e933ea6871a1c5de534193da16244ec533f88c619e299ec5d50ce545268c0884306e2452299dc5870b2633021ccc2d507314ce611c9280a66f08e48da53358dea18ca999c37f074146ae41891aaa663161c645532f84624c52775ceeb0e554cb699685870b1232da996cceb0b26330a278c4f109d602e2995c5d90ce94ca62c78cd2a64f1bcc36b90eb8bc243aa1fac3f50a4521ce3708872a0fb41f42f753258582031c3de53238b1a2c42990c3e11c833e44720531f8ca22c9298ec4631d214c6e695858d19f505b60b684e6a6331b4c34d47ef8fde1d7283ec81920f937063728dc0a06f1bec81b8ed091cb161c685484d91ca2132911c37f0d0e488a98bcb970b0e2e2a98ac65105ea43e687c8ed0a45f48bc67b5313960e162458f53118112067a96bc68725ad4c3e2c68cf8a44f08e4913530d82c60662894cf5b1f19386e34386510e5244a4768470f9c3619d21a7c34f0e1d4c2e17a86510d5949162c69244a613175433a5307846a4c023ddced10f7620da982c58d0b0a3392981c23926033e4476852f5a5ea0e8297fc0d1033d4bf684691df8fd20c4a375c5d90dd61a14129861489d313a48ef52fb81a2017297cc19925ef066c01f811aa05b40b437f52f58eaa1faa979c65b05ea44b2978c65b15992d7617a8b5c95cb0bcc1788ae4a5df0bc435652ed8a221b5a421c687253115962b28842a5d7118c1f084a6a5d30bd455e52e78196010c0ce52e5845e2c9a971c3b30bfd4b8634391daa5bf16142c68ceca5bb0bcc35652db880a180a96cccf70b26333a96bc6851a654b3e38d83c8999b4b3c66652d58d0e1ba439452d38f8e409a967c58d259d4b4628786d6a59f163c65b4ccd99ea164c66652cd89a211f2464c6f311914b2e34d82e104c94b261178b22a58f176c30140cb833206740658092868f04bc1a352c58d0e1aaa918c017004a1042657d231195e163c2c28cac9cef1b6c73b4c7d98da163c63e52c38b0e16345fd51738cf602248b952c18dd21caa95dc67b0032022420591faa56b4aec95a52bf85e24a62921c2f12485439e37490e6a57b1b9418e52bb8b1a161c68852b5a56a33d295cc2ef07414ade2c6858718913a560358071014a02c474a52b58b0a33aa6fcc6fb1bf2219a959c6e10dca1b8c60c508982224224737819ca56317643428674a55f138435552ad83760662955c68721613a2605280ad040a3a22954c58f0b0a2f8a8fdd1fb09594a9e17983a0a54b0b441455291a5222e5a951c3d508f94a8637088d2a0831a1c820529f8cb21c0294bc501252d4a76789872aa537177c2ed89dea53338f470a51c58d1a190c35545658c92385442f90290aca1b9a850c67b2389338e8508e14995f338c2c48caea52f426c291529597f616245f25293844a44ca948c58916f94a3e117831095372a6c2c6859115092a6e679859515354a2e945928d8b1a1614674528ba47233ca944c2390c9a4a0293cd2790b22163c53b528787aa1202942c64d0cb2326a941c6e10dca3072940cedf1c2949fe1f090a2a33b4674380527da4fa163c2c28cc0a4fb343c2c48ccaa4f716442c28a90a4f3332c2cb8a9aa4ef163c2c28cbca4eb08e411a8abea42304040e99210a4e749cc2c48585199949ce688858f198549c637a85e30dad49be11c8235158d49ae9358d110b162a72935c5850b222a4a931c6d10d8e498a662d26b0b0a163c662526d980e16145fe526b999e16246895269a4d230bc2c48c48a4d316142c78c2ca4cf331c2c48d0aa4cb293c2c28a50a4c7098431d48438c92210c90c526198ae497e2c88a58a4bb076c4c0525b845e2ca27b1cf63062d495e92b925994f2163c54e52578b2e1644666524fa49e163c2c88a72a4ab494c617859714a1494e2c78591149549462cb8a14a49f331c2cb8a96a49b49346678597153d49362c7859114f5492e696858f19a9339e67385891965492667685891971491e5f7858517e149165c485851715490e117829ca48349042c2858b14fd4906671859114f91d4e3a986fca47f0dfc48a4e439c86237290fc2e7243d426690c90990dcd48f611c8235156948de2ca9236a477161c2c98cbca3ff040c8ff52398b0e163468752378b0e163454552358b0e164c66252338baa08d42f746e78d261b9c3944dc190b63702918c5870b26163465d522f8b0e48b62c68d12a4571ae435e8630a45308bc58a5227846a2b226e9c0171ba548962c68a3c8fc71f8c42f4dc58c0e18042058dc4a4473c4c8ed4e778dee39da910c2391fa1487e0e683a4a43b194c47346418dc6190290dc239062148662ec86930ce5485e90b921914da163c53f52198b22165c65752178b2616342ca8a70a42b2a1c2cb8cb6a4270b9c158521186fe1f22907c3dd0bc9) (q (ReplayFast.packedGroup 6 0x42ac6e8517d91ba45f441b5489856e472415c548780461454a08c581282215eaa42cc3d0b222932a41ca870b1a2a72a40c655288951fe2c8858d150151f625784ab07c2118c4595265a4ca16442c58c48a8f707bc0888e0ca8f311d42d4857aa8ef19fc17e93d309e211d425551758cfa10348ba4091856e033404854758bbe08fc6e84eeb86f23bac9c240fd81fa0c4a3b8c3790ee24e12a39c3eb11b93aee00e806f002601ac75d873a824f037c09352758db61b643368e5c92cf01244b38414a4b749d492d8ba0a8e30f141aa546f8316281aa36c49b019e131c27c546b857e0962a34c7f70fe1412e25a904b27d5519e0d890c69b5b1b946d647ad807a1eb2a32c6db0dba1eb2a31c64d18fd518611c89f8a8bf040c543545d820627f2a2dc6f5069151661418366a8af4d148eb842b0cd9515611a9280a6eb22dc9ba521386e640841d0827d24251eee3dd829ca7bb0b9c9ee54538dba40faa28c63b0a4a255c19986d6a89f08c4768495785be255aa26d353004d512e07d8fd6a8931604876857aa88f1b5c31d90a9288d234600b88d0a88f0b7c1998264a88b08d48da54438cfa18020ffc0d103fd510626f86b0a7830bc426f912c8eb34f04013470b870a1b94325870b0eb23852385c25306390eae38583aaa87f0bd455d543d8b760782a1dc6dd28731c4439253bd806e4ef2a1bc48f05322e0aa1ad38907aa027aa19c38506c150c63728f94a85f13648aa542d8b2e01eaa15c67b0c0d3b1e0c5817f1d8d4016802860f1fc950a610883391c65509e0d380c50ee5509616e8290a2db40841b9916ca843006402c4b339666508459b863f16792cce32d864d0c862ccaa11c235045e2d4aa10c6510c8e34f244ec89d017143be877816a866309ac13383312151507e0108116a83b1624513541b86d6066aa0cc2190c42099aa0bc0a7016a13e2a0ac4630af5504e0b9940f802a503aa08c1c302e5092e024802707f2092aa07c02308254d76012802326b9503609c8ea89abf03546af540b80760924121867d0bfd502654c897d03b62952a03c5db0cc21802a02c21905b2099285dd0bb007602a402a474981a61d22a01c039023550063ff841d001f002400788449e27399417a8f12a7ff4ffc62c89c703aa296a9ffd3ff153e074c4fa53ff83b6075c4c153fd87ba16042be860327f70f5496650a78096013419045e18bc24db4853424b8092092a2f0c5e1085a18da1eec6d10afa16041ee92cc904316840b590ef10414fe6346864311f94c9634391ab1da14a661c28c06a0b312dc0da93249b5f0e3c0bd4613869607bc0bd42f78d0e1b842ec8e150a0642c494c886110ce06d417582f7108220743aa8daf1142184c8e284bd009e0f443b9816520b215bc244846c8f7b031c25b87bca7bb175440c881f27ba17ba9fbd13d06c546be8d78672a7eb01249c753f38c2218348074ecf8dd23b3c84753f1836e05ca9f7c3cd006a1d129f6c1b3218d46a606a81c923514fae25d83d108354fa60d9812aa7cf42dc6c6812289ef117406a85c109ed0dd61ba83a09157100433e88aaa7cb0dcc1b153e382c645929f0d09f252e1ada9efc37306394f76984822504fa0ac29edc23520f94f6633e90ab0c094afe32d92bea7af0b74920c221052107ae39981ea80ef00ac03b50c9827243226b9c08d1ae544e639a9138a46f48dc92051778cfe45da6e8c67b1ba101ee05f807a9b1702f46c553b38cfa4eca81dc04d2075437e02590dea0af012c82b53d580ca238a8c8d19106254f4e17f82fd01714f4683c935aa79f00e402b53cd820a0c4a9e5c047082136b66d686fca793040446951dfa3be4e129e3c2b9056e0bf41485189810246229e2c06b00e212b29e1c06d00e216029e0d36d26e14efe36386c901f14ef60648092a77717741fc85fea7474e8c616859318754ee630386010bba104286ed0dd013d4ede36986c5068518ae31586d6a76b0dac0fb819e98fb31f42c6859318e13bb637a86368a1b1424286875a9d133bb40888e88a767177c11f8600a76306dc3ad53af833e066c0748e36a75b05c4084819ca7570c343ad53a99d264e9e8358026983f307c63552ed8dee4bb214ec28305394e962d38db2a747161c2c48c2aa70708bc9c153a1852a0e829b2c3f90a16148a8cdc29506c10e5e379919a837706ec1cb82049feb1c740cf4fcf86f24ae2452cff5114a3f3a96cd36525b14e7e3ad819aa71f01c49c753978e224e5a9cec37906c54e6e5b0858d16c94e662c78c2a868f0d041a3835ca72f4db4444534b82e24d2a47ac2d10519222628788f48aff1c94444819a84e309c42bf539585060d82520c02f14814e4e0df80ef02694e460e0875a9b4700846d151538336067c036938b01d2454c023809f271f0f54013538d85b60a429c5c02500421c443ad8853016a4e268dd809e8ae31dfc42d857106c54e1e16f8266a6e74dcc5de4dd98dd2376260fc373183d4e161bc83a2a7074ae43f48310a0d7145c0b8906b27034b342c0506b8af615f423e817120d54dfe0b7857c9d9b1b847669096a6fb0a0c521537b8dea4db436b536986f24da29bcc38506f22b2a9bbd28f15c54dd61178276a5bf0de4622522fa5be48ba1cbc0a9014e0e5a9b9c2831a994dc637b919aa6db0c2c9b6484b8086212a9b7c3270dad4db6186802689ef132c27b536b85c2) (ReplayFast.packedGroup 6 0x3adc34d83190b3a3a7c1358eb91d363d440948ea701861fcc868d4bb1d553d461358eb9014e005c02c845d29c51d1e34d826b1d723a6c05380b31ea23abc868860904ce005c3a34f518166086c312826684d709ac05990f504ce09947a8862128433adc74d859d02523a7c753940d200a1e8a87ac0a7002e52d402a47a58252530234dc0b304ca029c00b87a484d7029c059826b1d361a6c13280171c4752c402a469b9c4609aea1080a70166099400b90f501660994012801704d6029c02c869b29ae18b42248eb729c63ae234dd1231d5e02cc1328017014e0164a028ea500ce087413581a11d72130c164869b0866167474f845f1d660314a475421a842182405394df0c42189475c8eaf21a2539609b8466a1a3130c0538d6b1d5a0c642ce8e9f01665394759845f00ba434475587f301863aa4753834b18d1539626183cb018a10d43f9841d1d561ff40e081c920da38c49f48eb4a9bf09840908eb702523a9c13a8ea1007609242ed940b215a1e8aa10c0a7016639a4133826b1d42005c02a805908c23adc13a8ea91d4e0d2c3a451fd860a3a9a7a8c0b304ce188405394b51d6e01544da803b258e524c4c948978a623aba3f9c1a1059e130c82b8e1d00ce1d360048ea50846182473a416986320992094ce9b0b3a3a7ca6f80d305a60c64133860902d2015402c81370866115c22e844d1d5a3acc75783cb096a10743fe906d025105a62ce8e9f29be034c1698eb7003200a401d803d29263aa480281691d5a3adc759843b0b3a3a7c069805d089a3abc25a83cb112e1fe43fe874d0fe60fb42428f51259a120475a856323f938b61088e2c90ab134c03882e30172070474e8855224e3a92868c2df01aa167474f81a5215a016475680170796099c30490d10251411622494212089538e3518eb2a9831a94753441f8f4e200420f47a38d523aca2cec59d1d6e05746af94c11d65002e0d8804b0636001c88290bf228a002c12e4007800a001c3d1474f8c1210cc2158eaf009e1d3aa70c2bb05a60b547518eab041e0c6c12e87511091537e0d281a71d360ce475554dd8c42536e75b94bf8156029c05480a501aa534ca5f8eb2a9b30b7c6a88d4f004203d4a6c86d726e21bcc13654d980420b7c31394bb04d911162228eb2a9af113c3128e21086153560098071014a04747588eb700b2117c759844f09663abaa69c0d3017153460be8172a99f069c1608804a99b019c16391049c571e6c7154e239d520cbc74d4897883a388c304860f1d723a8c44b936a913b1aa475b44b3a992031402784b300d2532c7539419113a44140d381a903463aac75a8e9d00da1a9c75c8d6f0e7d532e230894192823aa2a0cc2bb057a0afc1618ea51d46506475c54c9886a3ab401e8433298f52d402d504d8d4e3a9a10cc21904220abc7598eb7209a531c1b4819f29920e9c75454c984323a940108eab02e60d7c74e54c7843208443a482ae8437353c6a8821d043614ba8d4c4c123523ad2a62c6a71d65530e00a8e28a9834134a5fc6a91d4d413675494bf05ae034482654bf8d463ae2a5ec32f1d513a1674280589ba7374c02c47ab829e1eaaa5dc3291d510f361e883cd1d5e3ab422190b2a0e3019c83854b98ede1a9475b54b784e609bc75b8ea10d4e1dbc75954b582c23aa28d4c4bb096a3ac475980712351413e0d081a503463a6c74e80ef209d52ce02e94b1829a3aa2a57c6110796130c21154ad9b9e0d8a30bc61d0c2d1106220896c81030db4040819ea9570de458e54a986f2317a297c52f0a4e1b5aa53d18706e6271a8c3d187136d307e9b48c1e9c03409c6094dfb870a2f1a6acce011bf612546ac54a5a346279aa51d36d1bb93d46a518f51091e3acaa51c495090e3ac2a50c3cb1c45527e3b09101219123a636d88e8a93b0064218549b81be437aa4cc98d020a25baa4bc235165d525636c83551cb9523e45c9057240f003420d497d92fa040c541518786f226ba81fcb510472301a0eac1d5207d45b62c68591142107568b681db03aa282a8b6cae703a6285281fc9911312075c4b7500582c2357a793c0f502e53a5606a93ce9cf72fe41b98c4693bf48f4574434f8de20d3a3e1c7610ec644043cb91870f852506069892782c20172490c0d32165246e2ca85971965232e2839206918b0bcc8b646358cf618d245fd027210e408231ac40727890476462811d0c9a196c32c88cd117e19ec31a48c59d260474462865b1195231608e85890cb6231246cc8d9124e161449048d98b12163c4a0411d823a2362138c711016202b4038806d04e1047608e801f0036004c00e891b0a92277a48dc54d12352546035806f0e361c7415b491b8026246c0528056923710ac08e48e18cfe40fa46cc8e1023a10ac48d865d11b1244e36d89058cfa23ca44ed0fd27d5047608e895111c11cee33d8e950c6b0ff49e2411d823a3c9c31e948f2225047631e8635023a39ec39d80af015a0e6a39dcf2712a21cec44e89128e7701ac037873b0cfa0da415a489d920a0dcc1ce80ad01620294057889d0c7a18d44b08355200918d605280ad016202bc44e869f0c6944be364912ea9273a842f58eac9e4f3c9c4a8c0a5002601642af8054928725442c28942a923148420a4f279e4e2572a47c0b1015e1a7a6e2c67b1b894afe34392bea91b0094011830ea91719ec2ff50ab880e)))) (q (q (ReplayFast.packedGroup 6 0xf44a64841a82cb03cc34d81651d46013474d88350c2e3abc00d8005073503ce02f8eb905c60b741af8eaa80bf0594751804d1d3606ac03286171d5e130c02f80f31d4d017e02f86171d5e05947518611009a3a6c16894e11d49017e30b8eaf02ca3a8c308804d1d3600141e6805f0d360cf4753831b1d560a1e1c88ea880bf185c75784c302ca3a8c308804d1d3606ac032804b059a167c3b9828710021fcc75394b700bd1fce0268e9b02ca3a8c3f98ea906363aac1e6800507211fce30b883b1d5d0f3630b8eaf098605947518611009a3a6c0d58065059a037418c90bf067b185c757804d1d36037400d80050176028405c8eb30996131c75a88331d61059601083cd02ca1a6c8728ea682cb058c1e6816500420cf440541658c2e3abc026802109863ae4170816504d90f3601083cd05be52ec132470d873a21721e6c7f31d560f3475b86210e1a185c7578eb91077130c405c04d1d3601940d5874381ba0b3485f470d863250141af43cd82c6185c757804d0036001431e870d05c20f341cdc4b1096a0e6a1e6c04d0c2e058c31e870d05c2157474d81ab00ca012c1668c1520da0f34424470da77e4c6431886d101f10e461d383908c2f185c2158015298d18ae0268e9b0036001454780db1d5646dc18d8ea28c2f008c3a1804d1d360b3406e8015015612c426a84cf09923ad47588eb3036601a405088b9026e346a2c1c75112790f36010816887630b3406e8021217e0cf618c826882cb0c348c9404d809a02a400a8e2281e71a6c308895f1d421a9ca5c8eb280bf3b5470b404d912e03cc75c805f0036001402680b901760cf475180ef1d3a019416686110986167474f81a30ffe3b8a079c04d0d3d017e3158eab067a3a8c02f83b11d71017e07880f3009a006c6a88d4f067a3a8c3868eb70c2e1a72026c62b1d560cf4751804d01de3a7403282cd003602ac25887f300be059475783b11d721dac26c84d310aa3aca1d8d4b70b05059619e8ea30fe60ec475284b1015601340778e9d00ca0b3426a84cf09ae3ad47588eb9035e15cc3b98165079a20ea2c1cea916aa3a9a02fc3b11d4a03bc74e80f300be3abc26a84cf09ae3ad42c18eb121ee3ae202fc80b1d660cf475187f307623a94258804d01de3a7403282cd00be3ae426c84d310ab3ad475881af2992438202fc20f096203bc74e82cd002a385c30887a720e220040d7805f1d6a0f442688eb090171fcc1d88ea5096202ac3158eab067a3a8c0778e9d059a006c264876b09963abc75c8eb50c2206bc83847f381421e963a38eb280bf12c4055841d0866017a386c00504e6534c753435f86be3a92315c0ef1d3a00841af845287370e6c05c455d8036001405d80a101721334759445385223a9219ed4bd06790f1e314862f0dad0e6e06a8eb2867b008413242cd878e0aec0108265078e0b3475c82cf21a10b361e382bb01ba008422984cd09ae13642698eb31d5e3ad4758839b04da0c64a6482cd1d364fa483793ea859b00841e382bb073609b46a88d4f01e60cf419c8eab27ae0b321cdc4530c12134c75884d91d6a135c75783c705760374010800505223a941638eab0736259418c88331d35114e1e382bb0036008400280b929ba099a210c6270c550f1e75182c51d4a0aec1d8c02105210b96185926324e10b361638ea4857f1a8c2308eb684bb135c00282d729a6004c08e91511d6d096e304860f1d6e1184386414385c6050a12bc2d722b5095682b841a84a30a1c49e4005a96a0014757844d0159086e40584e681430314135400581423a6c002814f015907ae21a8ac2800b001475984b501423a6c0df8e9d00ca068410d8ea3009a06e474f80c5038a3aac165910521fa071e219846108ae3adc4378eac815b029c02e40a1800a3acc2ce8e9f018a12d410d8ea3009a068405380a11d56070474e8065015a07ac9ea910521fa108421981c683d7086c75180b5059a0b1475c918d1d4902b60508eab03823a7403280051d66167474f84b5018a086c75180a70c12183c3088eb71d7212cc2308eb1038e238c12a825110a902860028eb30b3a3a7c25a80c504363a8c05382cb0016183c75b8461124e3aa2002c0051d4e11744a04005800a3adc2ce8e9f04363a8c0d08273057e030c05684330892114c7578ead0c1e0f2ca0088b5014102b610d8ea3000a3adc13980a700b2006400a8353000a3adc856949300ba02d405684fd282e371457c855d220d00162ce8e9f04363a8c6a88d4f03d63a9c15f80c3000907ae22f80b5014e02cc1828c6909fa0f1ca0b400588be029c00281c7826e0172002c45f04363a8c0e38eb504ae1fcc03280051d3a06fc0e08e9b1d561e9418d81ea838f096c0e38e9a84b7070c74e81c91d56086c751831b05ca07ae3a881ea84af130412d8eae83d73aac10d8ea30ede3a84105845f014e02cc12b825d04de1824754805d1d4e0ec463481eb0cd51fce22f821b1d4601340d08c1520da3d443f98e9a9ea3029ca594e31829a01723f9c59d1d3e086c75187a51c62070481d8eaa8f4b06848a14747a00a3aa212dc4c5097a3ae475883db12d90286050821b1d46183c260825b1d6a071c0e48e9b06363aaa34dc0c304d7167474f421b843652f434d421b814e086ca72874684371a6c75b821b1d5e3d44a1087f284373adc34d826b1d72086c3d247f38e8e) (ReplayFast.packedGroup 6 0x1b7439242198cfe4d820f0c4b7036a20120e3c49f250d05968c38385294d05461b583c4828700e468d412b82563fe414c8fd882570a6c14b8fd281bb031462740a1a1f6326204bc0a904c9017e3428b42800f42a4133400581421824095800500be3a9a002c12b0142182406e8eaf012e3ae40038eb7023a00140a18eb3099a42b405c8ead05c20b7421b83cb1d463a9413988b520c9050e003889c8143001c75b94bf01ba3abc0038eb702863a8c30780971d720474002805f1d4e1aa41398eb3099a42b405c8ead05ba10dc752841f20c9017e06e8eaf012e3ae40038eb7023a167474f800500160b5c02f83071d6602e4758839d014212d421c84d907a23ad420e81a90b761ff487e87971026078c27381371c7e053601e80548287025c75c80071d6e047400282e126d604ac05c84cd1d66086435491fc8257001ca6d40dd800e3adc04b8eb904ba3a9c06e80d50f45037604b8eb904ba3a9c26b80071d6e04742ce8e9f000a02e415d82e105ba0b8c7518ea51d5609cc10780dd0c1209648a287c105f63a84354844506a5037604b8eb904ba3a9c0038eb701ba1e8a094c0591c42527206ec0d52089025e3d28097000f04a475c80071d5e113c4b68019298d001e0948eb929963a9ca0c87471d6602842ce8e9f000e3a6c0d2804b096a11840958137281a1a5c83a8ead1d4210d40a1910521fa0374079825b1d45050e03388bd1d4a09bc75186211ce904ae2ce8e9f000e3a6c3a38eb30142532c753941908c212d40d281430256523a0a1d4cb1d4e50640038e9b0e8e3acc25a859d1d3e0694050846100120954095c4351d5a52d434b4129a9963a9c3a394c4800f001c759845f01aa52ca003c59d1d3e001c0d48eb50a6e3abc259904f1d61001e003859d1d3e3ac42598896800f001c753859d1d3e5354002805f1d72001c75380d3057e053c02e405f89a60b5ca694007800e00146a88d4f00be3abc754844f029a38c409a805b015614d419380190c45017e02f8ead007a1164754814d00b5017e25a94190b3a3a7c0508435079614b475a85bb1d52013c2ce8e9f000e00140a691191d56106c1cf87fd21fa1e5c88281e100ca017a079c4b5086a21b206ec4b500ba26d402d80a91d5a005c21a83cb04ce182420e40978d463ada02fd4d11d39013630f869c8037054409a85290a664dba007c3d30881002e06d8256800f008c30b8eaf00be3a7400384b1098212ec75a8eb10aee120a003c26b0016050c0038eb5001e006c75186171d5e013474d804b059a037400a81a502c9002e00d8ea30c2e3abc0268e9b059a03cc04b81291d7218440058eab05aa0b6c7538ea5296e1a9c8328eb30f4e200473394af1d6211ec7564097816e006c75180071d6a185c757804d1d36037404b80a10d363acc753862b05ae0b440958eb91d4a1e0430882508253006c751804d1d360b3406e82e305ba3aac75281b1063647da079c01b1d46001c75a805f1d3a013474d82cd01ba15dc758806901e604a475c82e31d5606c48d2412981e6017c74e80071d6a15dc758856300363a8c30b8eaf009a3a6c1668611001611cc755867105b63a92079c0b7000e3ad40268e9b01ba025c050869b1d663a9c31582d705a204ac75c8ea50ef6472c094401b803603cc16c8ea500ce0b341698ea70d36013474d82df1d5606c406e8015117204dc3a7805a8253017c74e86171d5e158c2bb88391d6103ce00d82d31d4e1a6c0268e9b05be3aac0d882d91d4a019c1d8401b800e3ad402f8e9d01ee03d40268e9b059a03740108d511a9e003c00d8eb90842050c1368319217e06c4a6c8eaa803703cc02f8e9d01ee01340118015003600846a88d4f04ca099c9bd861b025241320b4c5b509cd03ce0038eb50036001475984cb01aa02e2007c01b000a02ec05080b909963aca003c021000e3a8c00782df02d2001c751800f05be013474d81b3059a037407990bf00ce0e0c75240f38042071a007c0071d46008400780f30d363a9c16981c7867a182413340f39d5603cc30b8eaf01ba013474d800f27d21e0c4009101000e3a8c0d9805f1d3a03d402582cd004242fca6680091d4a108c16c86091bba09b2079c6171d5e03740268e9b001e4fa43c188012202001c75181b300960b3407990bf299a1d32079c05f1d3a03dc6a88d4f0d363a9c16983310c120cf2007c0071d460c6402686170b36017c74e80f7004242141344007809a3a6c003831b050e3aaa003c00f1d4e185c75780f31d7218440e3804d1d3606cc16680dd067a001c85f4287801e3a9c30b8eaf01e63ae430881c7000a0c6414341c7809a3a6c06e82d105aa3a94755831b0b064fa2079c00f1d4e013474d81b3059a037400282d70aba050c85f80f306320c6c74f8e4f1d55050e010806708a503ce0078ea705ae15740268e9b03660b3406e88b9217e503418d81431d55003e0268e9b0366185c757804b059a037400a869b001e3ae4079816591721dcc09b8801038e016a079c02101e5003e34d804d1d3606cc30b8eaf059a1844a5b800e81e7019ca128ea4801f1ffc007842280bf059475580f30c2e3abc8d481651d5603cc00291a100ca013474d81ab00be3a9c34d874282cb017c0b28ea680bf017c75c801b000a0b5c2ae94d300be3ae40268e9b0356019430b8eaf00960b3425884d3099a1dcc7588eb31002)) (q (ReplayFast.packedGroup 6 0x150429e8523208614ac10093ff13ea325c1f08d2d0202240c329917d1e5611cc79645ab86da15242d586239562164469c45ab86da058c2a4836904ae1504930837906c61dc43ee90830626063492e8a9c860f2ac42ca8d0885bb143c1b68d750a721134426850f0af60db46ba853907b6133c0b1836927861c8438b88bb060e18f4311861905ba4db47e9870110c2427c18980fb0b563ac47678409241516ae07d836d0a1e4f0c92685ab08123a7ca40916d16613f4e2a4836d06d23ffc12b4f778b1e2cc2183c36d1aea22ec426850f0a7215241b483071d4e05841ae4eaf963a163459843078a1e0db46ba85390af6482c42687210e2e22ec68d83db27863c9c07a936d1d3602cc053808b060e143c29c857b099e13f2183c3690e460c1a753c7210e2e3aba183c4af060e4fd415742dd87b6133c6ba82dd0c463a9c19f4f759efa3d942f58f76980b16ec602484d86da0da40b185491eea21347e98c59181a4f9484390269fa73ac44398bc6909b143c62b8d39153a1dc442681d319ea3ec62a089f29eeb158c2c88f51148a2964558874f0e993d462c88f510dca1bfc430877f22ca4f9452d4f51948e3ac4519484d8a32165442682570b1a3ac454f4f1d86f20dcc523484d94b2213451945498a8a0db42a4853f242d3bde1bc8ece9d6b1b4c00345498a9a152475a4eef8b22296a771cee31512164467b4ee38b2a163454f4ed59632165450c4ecfa90a16542c68a509d73074c8ef4eb786f23c4a524ca6b149229a47568af89d6b1c8c759cd9d0d2e357c257469394b6295c3498a5491ab0f74302443f8a1e15ec1b68db31aea377c1ed93c30e2e1c8c21f8e7720aa09049b6443f8a1e15ec1b68db31aea377c26783db0dee0da4391843111aa10fc1ae93b69d6347c49ce4dcb952e165467748738dd20e1443986ff0b3621846d9877f27c5213637286ff11a6218442f884d0efe40a41c291651b96423a3a6c3730e9a4572757c3c706890b2e7a08fb102723dd2163c2cb058e3f82349c69321393ab64b98a4903b6298a113c225044d08f615e823c9d5705fc9c24ea986f221ca21fc539089610fc2ff4ea783823c9a752d41702e53a8e9d285a727e2173a750c52d1aea36ca74fccfd0b2a2a926e5c1631b953a7636486c10d9e1b54920475186c60d84159875120c93a6e36986c90d9e1b541108383284a18ca0bcc0f502f13a561c2908e9d174c1c5924e6d8216044c0134e6783b62be2465c6dd1195396e23b94869cb31954a2a45c5837a171272ac1af2185371e0108dc69c9f0dac8c44e3f8976402271ec0db10d907ae25a81ea9ba7034c6e9414382ae050a718c06b2379108622e84209c4706fc86744d78d861b2c34c863709ae1c448399155013d2eae5d580e90e2e453c03680232712396c0cf82d5238d111e223866c9c4310d48714e1786d24f1a6e3c01520d5354638b915291131c444444d4f8bba4a6a68dc30b24e1301660290c69a27133c6fe8527078e188c9a24ca5808a425264ccd9d0a8237da627c2d31cb1305602183d5093e104a21bc43729412d561fe84a695f34e142329096951f482c6db4a2185ce136c35849e3a6da4c9a4f0c213284925f623482a292db2004079453386d614ca4b2c52b12bf176c75e91b10c6107460e8814092830984111493d9c7a1bf2493c0fb2619238e2ed8dd0917b4ebc15c48b58cc222ba320c90307c2190443093e110bd2276343868d1a8d225e6a586851a9921be33d847707ee12b2436c4cd09f905de3cf875f285a05da42ac15b00b92136623810514b521262d8937e9077178c14848398d0e46ac46e4835909a1aaa2cfc5210b3d20ce02394909017035c10246eb8c8e1baa3ffc0470a4241e408d47f38b222882003c343068a0b7c00347c18b3643c23d3c59114491e962c78b788f4716d492247738472222a2dcc379212e21cc43585b90ee51e061bc874f10e51dce3f693848e9b3b3c43b887d213e1dfc3f6874d06251d3e2cd85b91b66058c3b8474da70a1e2c9ce47479dbe425a3a1c69326551a6e0b194588c573cd47d18ee11ece3f747ef848b27cd167621d859c8c2f193c3268caa8c2304040818a4c8b571b6c8bb93968abb05cc0bc81c30af50f962ae83e51611167e02391e508290a5e03982971149167624a85eb18e5160e01080252462371420a43e59cda15741f28af88abb440c736453792fa041408089e08a670d2c745452986e60e1461444b3833600fc0cc44b1808a01040ce445985064ac2229c6751e3a0d82222c0e902e9028665280a0888316ac9bf4423804a0a3a210c1571d29107e01d805a883b36e430144098812148a1e6c5db0cc64b6a1d8c1d3020246421cdc36d03310cf6370833c872344a4188435f846a2c9a19ec33d1a250c96192826113c650d49b88e2a867b1b84593865b0e02218484f928f173e14ec676831301f6040c08289ef152a07c4706923486634bd435643278a7a48da18dc593197d0bee0118019022d0b86081810114f90b7622586251bf90b6603884d11ca904ae0958ef71dc20a5477742cd8e361c8c1e042bf89da12ba0ffc1b703fd0a1e0e1875a84e71cd41b58dc6813750bc04d426b8a121b8429183e11c85065633e860482d750cc8b28289032a05aa134c3e108c635ca12ec2832865096e1bf92b884b304247064257a90616542c88cf484a3) (q (ReplayFast.packedGroup 6 0x3a4638886d70a2b145c28a4dcd83e20e6a28ac515004d189e22b82110c4300ec12485db281504fe7bf8f851d823d7478b8f89027e3e0a227c03b00aa02a473484570422113c31086272815113e22781291b99113e85d803b00aa02a47348211089e09226e6c03b00aa02a47348457042218a4a054d338cfe0afa67bc2112226092267acac705e62bb262bc2932255314e63480b712ed026e04d809e95f31bf44308841127a0a5433a4a9f8082092254ec58f24a10a2610782c50511113e33191128253113ca6b8625004a04a4054826694ff029c05a84fc94c3121c3394a51a04e40ac8ed4a4fa0263c0c7fe900d1fb64484a1b4a4b835206cc7b04a49896e131480e4a33a68a1bcc8544097812e01624fac0392899279e55f858d1575248e491876893bb165c2c98a5e937f40649f98ff0930748542ca859314f125e655f858f157125de06d84fc912f227444b49759c7e47349f548b7916e09ea481c08d0cfe47ea439c2250621209611a865120cd1526269847c8597058c43140ad86da02b416583270a9249aa0a4c37302924f92385c6e520c10c9e19383130f9e21ac94f80ad06da209438585910a7a1614530484d89c21ac2412c2cb015a0db491b853d14c6162c64347af81a20d4a0bcc179072a07046e64327859602b41b4836d064e4992352d48115c50c9e16580ad06da0c9c35247818cc641523b8c37907451d362ed81948e1702b4165870a8d4b0b2c3528541015a1c2e1b692368d4b02b41b686a50e161d34733858515291d3e2c78a748e9b0db438586a5015a16144bb470b8b221a9616580ad06da1a944f4858b12f11a96165836d22e203ec056810114fe2a2c28385230d4a2a5c20386df8b1229c2352c36d059604045318653236a08d450a446585ea221a1d1c3a308ca3852349ca1b0b2a2c6a324d1a3294a0404544462393ca16544c046118b0e2a4a2dfc5bf0b2a161c54a45bf99da162c544443f8c9a442a1d8d3b325c50e4e52785951875060e0c185950b1630ea165c54705950c1e78e8a5b070a28ca165c0ad06da151429d82cb060e0e4c21f83b112ee161c4ba443f9526161c54343b18dc21bfc430909f06263ac4754856705c10e4e18382cb0a8a14ec056836d109a0e4c16e81051d62059c4ee43938b2a4a844f243078a7602b418385950b1633b2183c54506da14ec0568a890b6a161c5498977067a1dda165c53b0a8a02b41b683690596060c29d830686af0dc4a5642cb86d20db41ab8183949e161c52640ad86da0da42a481830a7602b4165839314b629644b8861125410e4e29d830706af16544de8c4502024a82183c595188d0b2e2a38182815b060c2a3853b274a058c1b680ad05960c1c0808eb129490c1e18381031d622a22165c36d03064e940b18547015a152429d85430596169c9508a8914d6234c18986e50f961f143e78a47103244f44358aaf06c61c0490e83710c7a10fc55243079d62260a165c53b274a058c16585951d62279a165c1d30a76165457c8d6908c6234c1d883130d661f2c3e78d07103e21ac33986a50e0102b61b68549030614ec2a38543274a35d42d383690a1e0c1c16586f71bbe22ec1ae80ac85bb0b74080945e815b35d475380ad1e4d0b2e08c839306ae4da47a082cb05bb27940828980859735d416594c327e1060e1b4836d0a920b7437b85bf0c4619240c185b9030619241b4836d0a920b7437b85bf0c4621cc2c88a32830719241b4836d0a920b7437b85bf0c461bcc0c18c5327f22f1a0c1c69306f21b7c18991df0f8a060c9fb46df831a061c3b8464986d20db42a482dd0dee16fc31186f30dbe1c2c54f8c591a6630341b9853d192e1924830818d1b591c2e1b4836d1dde0da41b685630a920b7436f86f70b7e188c38585911e391c2e7778591148e234c7a891790f163a62311c6230e162a7462b8c0b24223ec2385d25f0ac616443a7874c8b7f15241b4836d0b7e3b8c2c882570b1a1e0452645bf85ba1bdc2a4836d0de63b8c2df8595153a1a4e54c8a3d0e1628522dfc2dd0dee15241b686f31dc633d46788bf10e162c4a239c58d188d0b761b684731dc611cc28782dd0afa166c748854906d20db431185410a7a16fc9ff859113ea040418987cd0eae04f22dfd3ff08c6143c54f8a5b14d6163c53d8aaf0b7e03ec291904307c22a9432990488b7f0c4c8c888d30f961f34359881f104a19cc35385be88e70b742a4836906da11cc34992608e9b1d3452246938d261c5c390836d0a92143c2be859b1d224f0c2b18ea10a82495c72d87af153a27cc426c1011d711ebe1bc84630b222604556874d25fa426452280fb1552102468d914b26da03e2349c54906da095a239c36906da11cc76787af08e6143c16e8e9106d20db495080fb0a463a841ea859124a61024287857d0b364f0c390887314664db49cb869301f243aa3d7c4730dc20da41b68a51279226fc2d5c5411d9d11ce28782dd0afa166c75442dd86da058c16e859b21da16ac23986e10a920da41b6884d0b2216543d78c3d0a824f244df484d909a29443d7d0330f5e4e72426c6e10a1e163c3c08a4b1d9e150429e8523208629241f08a530ca6390c52b44738b561c8438b850f06da0b742d88f270dae17442bb90ed06d249342398a9f0b1a2a2429e8523208629ac1f08aa50ca6411a239d24d0a1e158c2c8859519ee) (ReplayFast.packedGroup 6 0x18a63aa93dd0d5918861798ab68c374ec40cf40d781ae45aa2cec2612669135607d9060899f193499b44c38e6a0dac88e44a98cf62d52221c5d527b5105e34292dc87cb12d420d434f85da09563218254864b19f4a2942df8b4e22ea13ac489082d098e1b993a1204109563718685127908461b6808d0cfe0ae20e5c6850d5506c60f9934c834319ec20390b482f303dc06541738d121374355413f94c21aaa094c5df04221802002c005030a06047974005800a05fc76b40f3a50a47d46a0409782c204dc31680f304aa04a4963902f012e098c13a80d30e920c1402c839d115e0a4c1b48013002a00e421f814f02ba05e405a84c9099e13540cf81730f2604fa0bcc15d029e0da41498319026e4f4c2a3852b03420e3c3c681cb0c360c941e1844314923fd40bc856303620b7c6b38ed9180a3b0216fc7610eba440410381270b4216ec7b0427582ba055c13a42af887e397213ac097055e40bc0b08255025203cc13a80d50992433213ac3390c5a000c19983190c5209d416f90031e063d1c7be8fb50536365a16fce071a2618aa13ac3390c5a000c19983190c524b1c21f86d9069e1564689871b0e3a3fd425482b90f720b7c13a8fd51e663e847b282971b2d09d650384c307ca167413a900089873ecc0c58f4285bf3c043518f04855f0574079812904aa18b4317862902c2025c1308319205e04dc963842f025e15346ee87af0d820b7c2a3852b0f1a3a6c21f82af0256186c26184af2416293a261c7230d02067c24284c3140e149e781818b1f690b7e01c89f5014a016204bc0970c5e05846e986210c5a1ebc0ae852702f6255c38c87210791025e6e9902f025203cca028255258e05842a6843f025604dc474809704ca00a401c82df20063c0c7a39007029e05742958f7d1f6a405c0d9839f21a523a609480f304aa4b1c0b086210a9a10fca4a862d1ba61ebc8179405055e18bc00b90a900b2143c06a90730952293a3d7c0032711188605b80ab1d09186e0028063064a3d247ab8f171e62131416780bd1c39130e7d18f351ece4f9c770443f887e441c885865115fd110e7838fbf1b2e3dfa192cf891f923c446cb8f5484db000c04f4255807a110c12a816100b509562988443007a0f4c09480f304aa130c1928431016202dc13685410b050a5614a8edc864b130c221803d025203cc1e985410649130e2218696864b1054208867b20a9095601e844300b20f4c22186f7007a519405280ab26da10c41a182610c523bba079c03b042223a42278059012e107c05280a9015639a437a80f3025218a431083d326da009c09683250c4e42e4a5142478b2631da079c03b089e016407980ab235906c67868f851b2e3f12079c44f083e055c079844f205e107c0d881611df906c612380f31d52095401d844f00b202a4734841f014a084404b8cf70c3604dc18c80bb0f5e23a403184c31e563f0c6f180df0972437c0d88eb11f71130e12380f31d52012c01d844f205e084404b841f00b202a47348cf71c5a095409b8319017606942618f4f1e9612e424a802f18ae0502261c1a500c6037c9f390df09723a82123c0f31d5200ec2278059083e084404b831901aa1ebc8178f091f82055c7a68c571b2d03ce227841f02c200ec2278059015239a420f8211012e33dc81787af01aa09547168ea901e6055c78082471bce00ec2278059015239a420f80a50422025c67b88e90f5e02ec06a83190c3609547168ea901e6055c09b8063048e3cbc7e380df0986437c7588ea6848f018c227841f0f5e04dc108803b012e0c6402c80d5017640bc12384c318ae3ae2123c1a521be037c7a240f39d52095401d844f00b202a4734841f0422025c30480bb0efa1ebc817896d048e378407987fd20da055c18c800502461a9c76d4de1848e113c817841f02c23bea123c211089e00ec04b841f0f5e016405d80a91cd2182412a8ea9096a33dc30d86f5026e0c644748063048e055c0b08ebf1bc23ca406f90df036206cc7db94511f793afe25a81a521be037c7a1424781e63be43fc85e70ebe091c1498d6692db00ec0ab8137063209242f38ebf000a3b4c77a896d02453afe25a80631df23eb479e81a529353aa601d844f00b202a4734841f0422025c67b860901aa1df43d7902f1dd23aa47618f5f1d7e3dc40ab82491e2a17ec0c58f6f1482366c0794ec38076113c02c80a91cd2084404b8cf71dd23aa430480d5205e09242f385fb1de23e1c7618f811df312540178435079603cca3483ec9de300ec2278059083e058475480d50d4e3dea777d0b90c4d3ba6227841f1d5205847bc425584aa44aa4b6c96d0f053ae67e38f0f02ae365c7a9425587060952758c3330c4d0956149803b089e107c108809706321df43d7902f1d62053c12a4eb19d620b241618fa71dd2365c0ab8f389d633ac415e8ef11f52055c6cb8f3a9d633be47d781571b2e3cfa12ac44f0efa09547b682bd1ee53aa601d844f0422025c097841e84ab113c3be82cf05920b0c7b594291fed0026a47800904a93a9e0d281b11f753a8680d84951e151e4e7cf900d1f6a3c0c0d5802f03021e4a74ccb0d0ca2334a3acd0250a45189e9768758889f115c108844f1d32189c3108211007644c4133812d049202bc6dc940a8c4f3a642278627226208449c3845702c24edca0546278c4e3a6622780531ac9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10bc5d59155000618ca0ecc6f90ac205840978129177e18f42ed9443048219f42ff84cd0dea1be408e85e104961b3436787111bba25946f2907303b2000c155842d095613ea125c63d177e176c0949443023a090433e85ff27661b6c9b1802707ee3a12094cbbf0bb61bd436d811d0c7a21b46d190af09ae141c65285fd0092092c9bd81291a35329636d811d0c7a17fc38a8ca489af135c774c6f90ac121b65df85db023a18f430092c70e2a3ba41fc88cb061621b2774cbbf0bb618f4774860089af150426b8bbf1dd319ec742c65918f921b62ed840d1d09135e5df863d20aa176c2ff84d7215e13ee02490d889af2efc31e90551b4604745df86db0c7a176c2ff905500920fdc9b686f5004e04a42ce8ebd09ae14ba266cbbf0bb618f4266867d215a17fa266c63d177e133443690a109f635bc2159112899b1324266911290db18f427a867b20aa176ca458049048616746b7886c9dc304342914edd82620d223a7c74f1532165c664474f8b221d3a76dd36d11f50d0e36983429db3107c34b860686871b141a28ed90685144e9b680270c4e144c8a780f89db304a49c34ed7a12e21ac3f688610efe0de43a3919b110d29d62c98a74996716342c78cb29da7165c6584ecd8a0e14e2761d0f109a23a9a760c59319dd3afe0f3836b02de12cc049941a9093143c4244eb983ce0f0a3ebc7d704cd3ac66f9941321e13aa68f281191b8e05bc97b4ea78a125122750c58d0b262c1a74dc6dd0e22142436b4e858dba40949bd4e698daa0cdc29c4e1d815a0ada709c65f0ca62ce26f1c5970b1229f26dbc593161d329665285229b5b06341894d6788c636da5dfc64d177d346e26b859c977f1be421f8543177d31c62ca858715191fa618887e9110d11e62d4857b28f244e423c920c977f31c45df4d138dba1c442848d1b0a46100c1fd83f1274d32268f9810d004d321e2c68557162931c632d86f9087e163429e8b1498db163c2c68cb088531bd43198eed08521a7a5eac38f01712efe32d8b2894bf196c58a483f97ae16345e947c18a224c9a3d7c7af13ba31b2351c2e70d451d4634392ae8d470dc40a845558b2a2f4a1d1c36d1ab50b16534816b8b220b12079c0f302d632745ee8cab0746323410787c5190d083e1c29029227a423c2cd820f06c50e8e2c282c58a763252107c16321e105ae21f820f01e60b141d18555070a2f54430877f06c6427c0b58187062515563728a6b20c216440808c970aa627521d1cbdf146a474c62b81010aa626c2162cc9f17b20e1441f906302c61f04689420f887e03cc0be82c507461554351816b870a1b945ea88fd20c6218442f86910efe40a43e8943322ca0c7c18e81af01ca083c0b546a3a9022c022aac55517bd19565e885298b1e2f5a1d1c36b193e2f641c2883f23a6418c0b180fb0b36066487881f71912161464842c582fa14a43518bd510c2217c3bf90290fa20e8c372836306c20c7c18e8163058a06ac072820f0caa05ae83183630dca380c2b3928902d519563728c2920c24cdc6d680fb16ee07341cd43a397aa21843bf8bdf07464a248e98363039a2d2407d81630735054639a81f702a1185e1128c7081e703cc5ee8cab070a1ba46418617191a38743f08e128c2f161c64140f381e6185c6428bd314be518c1c2883f0c5f061c8e9461781e6359c3178de70c2e190c32a462d820a418230bc0f31bc507e639a81f881e705f40798c8518fe2f4ca3183851c2a20fc8da928923a623f48318861035e159c11680e10d221a1c3bf816a81e703cc3168bbf0c9a185a32ac655070a1b8437f88d31d9a218442f81030efe1f443a892bc8c2f185c1c286e11c2a418c430885f0b361dfc3e891652866058c2be850110b6174c2ea8e59244238b641692bc977f03cc3268bbe8c5b03cc30b85559cb22b32079c61717b20e142aa902d0d0e03ca2aacbd9070a474c41f86a301f6040c0b1836b0aaa273230bcc9f17be185c3729061266e03ec081858d0b262ddc4ea8c970c5a31e270ec87d1c06329a709d16502c616349d28c949bc7378c3708e1510be40a47098bd3070a380c6404e139bce0e1470a885f20521b84701859514cd379e2ca8a349bc732146b3c59514d5322e343862898f721dc7014bbf977e31ec1c28d67190931ee37286fb10c21dfc1b18c8b190a31ec6f0c5671c25322e37286fb10be40a46b385871c06322a6b3c587191d344e9008c888c2f185c64f4bd58dfa38543728bde977f2f4c2c38bd487472f7c5ee83a3177d14a66898529177d344e1b9837917bd2a7e15a9069153d209e110828e8be317543ee87df104e11a440f85f1228e123c33c4cf78dba40f2643cffb15fd19062e986e30c8120be4178817261131c61f08e4498af28d42c88bd694c728d42c58bd494bb29742cb859118e12976531858f14b93016602848b090e3bea602d00b092a3bfa30dc61b03392d563ad941a9443288481c4a6186220c4c1128a4f81f623a2524c3e113eb4a5c6e0496d84722ada4abcc710b12321a474ce0d243e0842315c36d0c551a8e64e8c230d462f622bac575056107060e092ac8f93074c1d247af8b2a164c52e479383a604043e4478d844a3b423a4c3a104fa0b9c33446a386e61b94830883f0ea636b407d816305e607341cd8b708d0319fc8f7462f8b2a2992316c1f11c1918ae33f808d056d) (ReplayFast.packedGroup 6 0x162451d48939fa2224c785822501f642ac4dd49f59d9a29ba2f4cfd107c217a44fa497b92f6480c8b48c508b071b2473441b186d206c200ec01d0b05178e0628f088a3f142c6e240ed8a3e03b22cec5e30b39171606c85c49097008c6e3450b8bba212a1fac50b07e9208638b87150f0f0ae43c382b68f8706b43e141af835e2082785c6e527910a5e17382968b07005c2c140c38186533a06ec1a901b93c260d4943c8c9701a49f742f78c960bda2ebc62b267e35ca1f1c3e30bae17b2783cd9d033d25ee529897b03b62a5a524c70110c2427c41885d514922372782c0f91fad26ce4d98101147d3c06806900f086a405277fc0190116011c8fd4ec3a4ee499a753cea708fa02d408f8ec29d6302d47584efd8dae1e6c28f93ca8a371754721851b0d6d2cae3888e93165534de69b858d1a0d2fbe67e858d1a5928e651c85950b0e28ea51ccbef0b1628e277dcbf30b1a301a77cd09117413bd61bc9180990f1e8c64382832471321e1418c869dc34b0c9234cc1a60a33ba643d28d19e52efe5a68595143d29de5df8a910b1229da5dfc58b0b2e330256bc1f7276a03a4a0d41798e2a1b5c9a981788c8704441cd41c1a6aa380a09dcbf528b22d3207cc6430cb607040018ad70006070409d80f90cb62efc2a790a115a2164c567413b8c86196c0e0800315ae000c0e0813b177e03e48508a9c838303e429e81c094bf27dc4e092e113f507060e0865b0c9a03e47708c8714bd3bc62c68afb13e13b8607c855b14bf070432d864d14be2bec4c94c87990e2ca275fc58d16513a861c28e0294a31a1c5284481814e3afa0e0c0f909020702227cea11626163c58141c18c7a03e422781c108023b82777cd07188e41dc5ca444f81f2113c240c63d1fa2089422b92c6889f196c07c844f0a7a1202227cafb0ab6113a38ec71b0e3a0ac2770c8931fa203ec11285230da2180a769c1c91c15368e074811a997b368c2cb8cbc9b972aec8608ae2827714f407c4121824204ea678c0fb1be52a662c58cac95072a0c2c6859515312a0e6788591150529d653a8dcb141d3b362c28a709b9716245094a758b2e162c582491b9b96246c53a4a859d9a2a142c98a769d9b16542cb8cb49d83285c2cb8b089a7f33e42ca8aa091bf1a1c69f442b88564ecc2ed92cb11bd3af61fd84ae996348ec658858919c92a06628858d187d26564ca8a809d0b1b447708db898db31b47608cc695033b4c5404dcb92362a0a686cb870b1e2ea263acbed0b262fe2637ce7b0b262fb41b98c3897e333545f0c59319f92a7654e8be50b262fc258bcc090b1a2fd254ec58f0b1a2f82239c47318b129ee54e8a890b2629ea54ec5950b2e32e2539cb1717e2164451c4a33953a2c1c2c88a0e932b16542c98a7292cb25945f08597147125962ca8593146d237e37988de92af51fc6e548cb9616165c50c430f98de45b458940f9861e03e232ac5890b1e3432187c30f0cb2000c37c863d01e6176c63a46278df203ca187c30f0a762652187c6590df2000c4ab863d132a03cc6ee86270a121c4437c80f31bba19542ed86dd0de6232ca468dc7061e41a482a872312c9255e4ca853b1d09189e313895692cb1be407985410a0e1bcc3728ddd0bb61b744698fd101f60894291905525ce259438a939311963b3407a830f241628cc6bc91231c5d359e8208dc90b36359a742c6590c7a265400186f901e6377452e4de594d6165c63c4ddf8cfe094234dc8d30dfe03ec43081990efe1a6a6eec5db0bf92f8e2cb858b17c516c6283857b0b023a6c2d88f269b472a342c48a72997b162c65e4c7598ea510a4cac9950cb2196c5794da182c601cca0d4d1b80864ed2659c4a51aa213ea4cac9950cb231d611280031fa24bc24cac9950c7a415433d86590006164c63a8c7917a232963438385205931be2ca858d14292cae2879326962f165491248bf850622fa57dc6e50eed265637c843e925f164c2c48b8890db0db476447a38f464c5a425c3f72915092e73a824a8f5f4f4c0fd8369078919de0208045033d189e2c785850cb231ba20ec10d022a10722fec4072915178636d88890bbe4ea2289c28328b224bc33b44fb8e6a40f226bc5150af509866598cc90b2633c2001c0030a760982266c59b2829098632d82608903190c58b426184c203e42a1800284c3000c2a1826085c71c44764426185c6107c13042e38a8e000a130cbbf023a18f482a92c70e2a0b8c1e683f326da09821d8d2c708a2135a130c5db0dea1b6c08e863d0856189c1308ebc81db03b49ad42e389021be4171835d177e18f482a867b258e1bd400193d1099a176ca2192c7276a07dc42584d685c72efc31e92c720aa1c542ed86db023a0ec41e683f326da0b8c31344d7a0aa1c6c4b285ce87630ec45df44cd8cb21eba240c54b090110a62148b030b2e2842214c5950b26283a171c6f504c2167421482e3068112065df863d20aa0ec633d865915e6164c57841d98cfa0ec2001c00301f214f40ec444f8c862652193c0a91b41092e13382d30561076600181c18cb6190c094cb2b0b1a2c5a07cc65915f5000e5df80030bb61bd408e863d08563af413080f90766257c8cb40f9889e180a001c129177e0c9c0ec86db0c7a176ca218241023a19f49dd850726f64e5c2ff84070902027c9d9802702624db437a852112ca144c07c8ddf0382)) (q (ReplayFast.packedGroup 6 0x4f6430909f251d038e07c80e303aa00d438088690eae074c09e82f51086291a0e9c70110c2427c1bd413d83a6040409e437b9e4628220eac1d501c600d407c837b0e0221ac3f6836d06fa110c046850525e63e5c26d81cd22e638346d1819a8a0b3c445684443959e110c5f6437d890a164c63a844315a10dee0ea80f901c61c04433875510c2427c01a837d06f60bd4979884309b614145f6444385ea210a1bec1d501f2038c01a837d05ea4bcc12a884309be30644558bde86fb2b749bc918086f72b3c203887314410d6e569858d15a1075607c80e3006a07541ad853b08863c445f9435b8e0221ac3f68443180e08060ed8f9683ab1c04433875510c220c456a85d520fa237411283e114422b3c1f3858f0b262b34569854f15a1038e01a80f901c62f243808861213e07545e786e106260c443bb80fb044a2b845e141d5806a03e40718bc90e0221845e381d50b1a2f0a0eacbc7213e163c2c28bc1178a101c0c6d09b1be5038e2218aca806b07540718035040203e437286fb10d61fb442f87d110ce1d54430909f06b616441bd818d1e650dee4c8818d862606347cb435b910225bc43f8f97039e0bd497985bd018a0df41bd85e90d590c8611280fb215508064b88597112616544de41d581c600d407c86e50df6218484f8f1d14a20754100832101f21b9437d88bf10c1080637c835b060614ec100442ba51e28c2100c6e50df621ac3f68861213e080421582f50f923eac0ed928f145110ae37286fb10c2211479741d59e3a038c07c81d514a21b9437d886b0fda218484f88bf05ea1f248ee8a8883ab03e401a80e31e3a14ec37c835b03aa1b9437d8867103a218437c88bf0dd62a0c2158560917f427c79841d58dca1bec43587ed10ce2074430909f117e075417a92f30f923e5c0ed8ead06220c4c26f822501f642ac53841d583aa47b245fc8ab108a0bd437587c928123e5a422c20103aa11847da4165a2ea016a071c03501f21b9437d8861213e038c0b28a51108a22fc94789ac908b294437286fb10d61fb4433881d10c2427c42286eb25e627fc46389d509be29844ed48c7915631ba422ca511335059607180f9138e05948c0481b8bf640e20e7c6e506221d4c13792bc81c703e437286fb10c2427c0718f1d14a23c9419081ce8437247464294270b26086a190d1dd251e2e520e7cf251e3a038c07c86e50df621ac3f6885f0fa2219c3aa8861213e0c448ee907f118e372c55d81cf10364b74115841706421a2c34488449e4b3c7452880e301f21b9437d8861213e3c94637c2f50dca1bec43587ed10c2427c5308c6f0ea53c968ee8b1c9e3b038c07c86e50df6218484f91dd188e4d648c04ae795ce16345714f179c1a035e10880d70c5510ae331842a81c714ec0714dc186220c4c11280fb1e2d038e37280f90df600d40718a5110c21dfc84f83110626089407d90ab1b823c5e9ec8f1588021a5a071c53b01c52b862a7869727b1297e26f843c8a0b101c81c40e3806a03e437286fb10c2427c189831101f608948559269136a37ca01ac0350a0a038c07c86e50df6218484f897b92320c4a282c0e301f200d437286fb10c2427c4188f1d1da100d607c86e50df6217c814803514be038c01a850501f21b9437d8861213e25ec17a850501f21b9437d886b0fda0dcc1d0497ba3ba2c522f4c689114d038e29d80e2806b141407c80348a0b038c2f4853b0a0917a607c80e30dca1bec430883111ba0f8476882250baa210484f8f150bae08d437286fb10c220c4570854f1e2d038e37c80f906b6038c2f482011e5a0464a40897b12323c92796c6f901f20d6c07182011e7225ec7964f398df20d6ca4085e89e5b3ed4677c53d0cd917a610081d51f6a11ae230866c81c71be423585e919de158479a80e29de301746ce88ed25fd17a607c86e50df621ac3f685e9290227c497985bd1f2d17a637286fb10c2427c418899311ba15ac2f4898c99df11ac796853d01f21b9437d886b0fda0bd41d281db29023bc46774f2d88d603e437286fb10c21dfc84f853d089e3cb437286fb10d61fb4430909f14c111ae07c86e50df6218484f88311e2a11ac79ac05d11da0344040446b8a7a03e437286fb10c220c484f8f15108211ac282c505187d11ae537846a9e67427c29d8f3112de4f344c64f319e4647745084f2f8df2158484f83110626089407d90ab1e5e3c8c2cb898a9e5f28542c78a0e9e5b22fc8ee907715753cae08a810d1b7122fe45f89849e5340e49c782189e3b08d42b5898d1e46284201ac6e50df621844188ed111ba210442f87d10efe427c2b5803488d717543728f1d0a7a11ac570cae30b262b8278ec5d508d63c5e57083e715bd3c5678a8ae9251e2d9a78ad23d1da1288651082109e23040c7eb4f0f8b1a40fa786d0590d553c265578f2314053c1e65a858f19e53b3629e8f07039a47b2734c4e316f9371e83b8ba89b8341dc6864a4996c2116462041cb89c6072a3a2c58d185d15ae813885f0dca146a282c0f90dca1bec430909f23ba27021e7cc3f24362d82071c0f90dca1bec43587ed10c21dfc071853b079e41dc4d243cf917e0dcc8468ba081c703e45244035806a36ac2ea86e5062608b46e090a7079e038c3a285050ad64f926e2ccb50b1233a25f1cbf3266e2d32537d0370baa390c51bc22507c2175a4ddcbe3146e) (q (ReplayFast.packedGroup 6 0x8c20a49c38c4e2bfa270cc7709c232524dec9c909c2272a4dbc4e309be275a307c4e117ad183632789f88c17182c306860f2021182e7f4860b1fe526be80a900d092a3c0a4d6c4af08fd25c606d8d60906b1a1c41a491d8cf60942485c4df09c62f920fec67f03f918462ca861092131a148874901816e44da47fd42f288d23e61e483c31c160b546ae48f785ea0bcc55c48c79b723b6a41fc40d022a37ca3f1c635080e3a123acc7e30df9010602090aa8cab195465f85851991033e2c785890b2e2a2a020c635080e19ec9b291fb00821d64a3a808f0156033c241907a903b378c54c8a6c8ea71d4c2cb941c8ea7288c2c58b7a8dcf284c2c38a108dbf20c442088dd25d64cf21bdc50906f60f542c046918b161b7a316ce5b26d917a671389e289bb084431582d12481133690c84cd0dcd0dde0b88026840330bc1f58c3c839f4e7475583128147073c0518200806b073c051803509ba4a0c60e85b502fa23fc4808bcb026e03e470a886710d61d543f685e916ae4b74179902321821a4434783768bd300d426e85e903e2383407d8f048bd3137405181cf006a2fa42c9855317e913760e780a3006a150458b44d58ba246fa1d2cbf90b2a291a1bbc0c50c5a1d4a051c0350a8e028a11bcb4d0b1a2d4209dca3d0b162fea051c0f90e02218484f8311039e13541bb85e914e603e401a83a51dc2158c0be870110c21dfc84f8137014616345a8822f15a5028e5a68bc3027608dc189828306c2038405143a59dc229cc09b836d011a1cec43783a5048208fc9d68026874b29cc0be870110d61fb443387550422288417383fd225a1ab441f84dd09ca1a2c2718bc711f223dc1d283a10c5b069c45345e981f2073c3808861213e00d420385e9021608943168a3d233a162c07d8df317f518b62c885851476044e678919c821718d48558dd10216044c6dc45e9822221cc85543778bd2073c01a80f90a823bec5f185d51e1e41f2051c10706ee028a2f4c4d5039e00d407c85410e022184420883114e63bec2ea907d146e237226ac1cf006a150454e4307a5524a52131d33b1b89073e18381cf0dca03e437e8861213e21ac3f6885f0fa21dfc1318b69251e2baa190cf070b2617a211ec3851cc90756037806b1d95073e149830701f207542f383210dca1bf443587ed10be1f44430877f213e46d4830803106e640841d081cf04790c86183881d09aa075419086e501f218b452b43218dca03e483083211fa1075618384d50dca00d407c86fd20c2218484f8541118e04140ea48c795421b9407c86fd1157218484f8ffb143118b63168c42903b135418380350a822a1226ac6e501f2135437e886110d6427c3f68a61006a151c183881d006a15042f48cb4903b00d42a083070b1e164c67945e98b1a332a26ac6e5006a03e42f481f109aa0c1c01a85411886164c61a45e9860e00d42a085ab9886163462a44d589aa38321e7d0ab080e51d41208758860f0c1c2a38034860f00d42a083cf060e1b9407c86fd10be40a4430877f0b564b842c68dc68b571b9407c86fd10be40a4430877f25c23bba1e7c8c70cfe02b4372830701f21bf443587ed10c21dfc45591b4871301bc03582b686fb08948da4307806a151c01a8541060e03e437286fd10c2427c1be858d079e2d921bec6e50dfa218484f83cf16c10c1e46380f9006a0df42a085ab1d9e16d437286fd10c2219c42f909f103a40a42f483890b2a296c1838e0287131b9437e885f2052219c3aa8a4d121624246238c210d0e4b547018173127a1aac1c583890b16031c3b445e9a14217a22d5c8c701f21b9437e8861213e418418880fb044a3c5a1bec03506fa151c2d5437d806a151c1be48d987c234ca1bec0350a82231c37280f90dfa2184420837d14de23621becc3f06fa30f2472c5d51c8628dc76848d98b1a3142463c0350a8e00d42a088c714a24b62463c0350a8222fe45f858d0b2630ba45fd399187922ae11292129127330498288e491030dcc845487f9eb22362434cb95251e2c72422c6f90cd51f268178d6d057117a62f493cd18821bac57147758d0e228a2f4ca0b0dd62952282c67b20a250aa221c38523010f3e9478ae68147028c3ba437d8dca1bec4308841213e29bc2c683ce86f714249c090f081c752045684035806a038c100cbcb01f22b64380886b0fda119460e40e3806a038c4e1899701f21b9437d885f0fa2218484f837a81c7080401a80e301f21b9437d885f0fa2218484f8f231432073c1bf8f088403080407180f90dca1bec43587ed10be1f44430877f213e00d4131c31101f2098c1bdc373039d098e1318ac48403038c07c86e50df621ac3f68861213e00d48ee820116320bd49998d06840303e437286fb10c2427c6e080e301f21b9437d8861213e00d48ee81d5062603ec1b68ecc83ab33e47fd8b1881c703e437286fb10c2427c01a8aeb01c64a3c5b440e3806a03e437286fb10ce200c430909f01c647741898311188603ec11293d921560f842008c3514be3092071caeb01f21b9437d8861213e3fec62e403581f200d407189af130e0bd442189b681c7038c01a80f903aa0dec1be82011e222d32100c0f906f61c0443587ed10c2427c29d820086fb1c0413dc8670f5209ea100d28f04022d421bdcab305e6210c56e427b85de08bc13d41d595962d1c07c81d38e02) (ReplayFast.packedGroup 6 0x4ac90b42df86861802095c0350256130c0a8832d06560b7c0a88371246a470c18d41f983ee2b5c5aa412b8df207e418383250c061b1436d87150cfa1b44413866b22ae03e40958752864b1be40fc86030d8a0f746ba82de860f07e4422860683f300d436d907912360dac26181f702a2032c97c8323065a4d6c4298d1b1aa9032e1a581f881234e947528ea2806b02441cd803501960c9440e830701f20c94048839b006a0dac065881d0cfa09c45bc840106f61c040b188610efe0d9c13e82b105ce44b4485860e903b19f47278ec50a9e42cc5bc40cb864a207418380f9064a02441cd881d107e00d41b5870110c2427c3bf831301f6032c0b189050b1e2fa4a2c8b4a920b3024a2c8b50903b14ec1cdc32507362a72379cb5722922d6a1cdc325012200d41b5873503ee03e463a914916210c96192839b15d62414048884b006a0db4171895107360ef40ca881d22ea0fe4013840128860c9428480f906da0b8c33e86f90cd60db4379858f1616110c587490587360c94575881d064a03e437286fd10c2427c0c686e50dfa21843bf837b02c645941b38b4305062b2240ec39b064a113a21ecb130b0e2c7a1cdc0910736241401a439b8a7603e437286fb012200d41b581f710c21dfc84f8325062603ec0cc816322ca36dc5eb432581220e6c01a8a25087a03e44b4867d1c9e207433e8035064a393c4a88b79080242ca5bcc1951e564f624b4c1d3100725a4948443d87363d64048883f109636e42848711144a00d41b586e501f21be437d886710be200c5bc867d064a0654a2183e108020fe433580270de6163c107843d18f11bce37286f31cd60ac41738b7b199e110c6654b7ba25a24f45f184df0d0e324a5bcc1d30dca1bec42f820f1a19289629d839a92d3163c2c28b7a8737024436d89690cfa0e6c01a8e4f103a13ec65743bd8cfa177c6dc80871c2d0e6e07c809112d20db41718a250cfa00d41de86e50dfa21843bf906101f60e6c0b1916525b10ef61b683bd03de201c15c4a2581221c4433e86db11e600d24b4c6e512d22de43d2c7a50b2628925bcc091006a2c160fb873506d61be447c854706b128962c68b7c94472e442c68ba492cb100452f49058cfa393c36d84fb103b1b2c0ca8d6b2885024604889650122028c07c86e50dfa218484f8b050e6a241451185970852207494787111f322de2511c091120a028c582873501f21b9437e8861213e1b6c5088a2506d219f4a1c881c920b2c1407c86e50dfa218484f809101464f3436d85930852445c9478711120a288a582d217012302442008b050cfa11843034bf58b2e282252fc663258d1a4606982b8812303e4380886710062c1433e86f923d60f8429d809114ba10f6271843c8123297c07c870110be40a44308841160a19f405183690df247ac206809104fa14ec66586911ace493252fc53b14ba1be4582867d23d603e4380886710060f8452f497d92fa1f2a582c0f90a762fb43808861213e4a3c5828a290b2e2df25f6c53b14650bee17d8ea68d231a4465d4be58b6e1aaa5f1cc9709be333a512d28f14492e0e5828b7c8aeb1aac96e8e6884bf39d412f857496bf0bd412a43279c2e0c9c1484a7f8e4a067c0f88736934f269c17b89a8882f105c5c344978e0221ac3f6849717063bd45af4497a57e3f3c61a429f8e0221ac3f688610f6a0a7c24b8b611dea2e4224bcfcf257e310a14fcd07188e2e5465c8283053e125c97944179872336c20b8cde94931c0442f902910ce1d54430884114fe2922274c4e91b712f5e5688b1d1576097458c46038cd6180a5e7c7352871246e48d8a7b08520bdc5424bcb98d215e410c4b47968e33d2274c0a500a9088e6dc82231d21099e27484ae843b08746dc80af04cd2f266dc8e90978f19444cc4bc397861b5a5e2c06f00d602940578f189787088c81247fb900e056415a42898ff6447c1444b4785ea2d1a417c82f1da12f061fb850487df0fbc82947a58f4a2e2a5c4c58f0b1a2de25b4c65116812d9658d865119f52bae5759312968f0bc45b54a79968e2a4c2c48a78968f165c2c58cc296232fd42c98be8808337b40204b058b22163c5114aeb8b0a163c58246e78dce162c2ca8b1095c32ab42c88d3489e313c42554add9a0a16545564ad9945e16445d34acb95461644695408f802e023a54ccaa90b2e336208fd44908fa4b3405a811f0af926f6528940f28211e6ea548d448bcb23443cd85e4936f26dc4de4a8fa22e207218dcce70b0e0c6a543c6f70b4e4e946ba8543117529265248c4294ff28c496e8b8f269e2e52538c6ab14df136c36f4a27944e16542c58b888e8b1d146154a27944a161c5134a3d947a0de46fd4a6d81ca06ba530c9810b2227ca52dc4410171295e50086871409295690284ac94a34a1c9fd8eb12299293630d8093014e1d6a288c51122dd278e518858d25ae278c69b4a3194621a1c67f4a3d98b20dcc6064a37803200940388e9108fd28c66818d0694431a1c684409181220ac2308c61119d6162c5434a139cf60de49ac44e1a03e1382306c6590c19282e2c58591197527fe26f8c3093c71a3469748df8d0a237a4edc3bd2835275e93c9257108649324d6c7110e2a027ca1a89ac939346cc4bb460f8c1e2f423e0c4a514fe4e7a30cc52b151d14be30c852e872f0e5c3e0802691ff1bcc47f8538938f)))) (q (q (ReplayFast.packedGroup 6 0x4a3c9798b8909be2df2095c547242d03be9c784d681db03bc00d80ed025a07ec1b6812b08023a245bc412b81de07ec1b6867d025a006c01a86db0df2088c0ca8bc503961b4c36285df0a960d74095834102624e346dc8087056d07ee096853d003603b40fd832104c2113c1788254844704b407680ef006a088c65741fb864209842278b5f273506360988006825b006c07680f9031a04b493483791989063607c80ef01da00d40fd884b10fe1c443808861213e02440c641fb8df203b400d80f901de1cdc0fd836d05c632ba0fdca490e02219c4f1859318fa1d542ba874481db14ec07641cb84be092a076c54301de006c07c86f901da19f48f5867d03960db483c854726b60c9430d41cb86da19f46b482e30a8e172c8f587ff1bee067a076ca4901da4e8c91a8ef5267503b62c9870110be40a4433875510c22104287841701da13349a78c3481df246c29e80ef003603e40fd86f90e02217c81488670eaa297492a9279249a275c172874f03960d3c7c7817305f20e042b28925124507ee07780f90e02219c3aa8a5d249a1dd493c4179941627d2095c35d025503b65c08ed71865024e09b8696803700d400d809306d607ec2ed8a5f0cc60f343c086f50802510c07687bf051e05e4036806b1d1a3e2a0bcc3f30db64db40bc83b2860f0dac1a581ef079103b638d871507e6100437a85db06d61b6c2998f8b26f64db4076817925ce2cac52641fb803614f40fd43058da23cac291422384e2088a0fdc01b0a8607ea111c40507e6088a0fdc32125b2113c17b8260832311645a1412b8da21b2c75a4093803614f4049921682231a3455740938a86006a048c40d07f2231a00dc0910df20c1c37c81110256024401a91b3003611fc0c880cd1cde024c08a90a28323462c8d986db032207ec711850d27562eac73b86f7000d07ee8c591b31d020dac36d89db283606740f983ad21ba0454086903d060a46dc6dc82d7067e0cb429891d70c0506461b583b72836067c086875a80373a0441f831b07f247ac1848e812366120418d850907f2212c41f8db90c320f7c30186f523d61c6c9b2871111ea0dac36d801b03f606442bb83c3067614e20fdd41b1b660eb462781fa863720fc111d36d0bc1006e425883f1b72142438886db076e0ee4a0d832d0c061bd4147937b00361864111857707bd04ae37c809102560c1e33e82ff216647aa095c09105ce03e41668091022225c48d9812b0bb644e429585a70b5a07e40668e31169e475a095c09105ce03e409582cd8642210c96c412b81221be4088866b12e20dac39a81f722720d0c2d385ad03f20c2400a875b0965044604882e701f21be44eb853b01220b9c07c8a85108629ea077c53b12350246048836b01de19f481782b881df024401a80ef060e0c9c1b585db0db61be4095811123d61c5438d82cd07920e341c781f310fe02e4283842f067623fa088c091060e1a5c1b5811103de4ef40cf412b812200d40778307064e1be436d834b10fe1a5c8f587150e3604ac18d81f300b90c6e1b586f50bb61b6c1e28323071e0ca418d43278dea176c261815106460e3c74d93bd03f10c6e5e18e770a1a12ca183c0ef01220dac01a86f9060e47ac38d831b064e0ccc1e4432781221be401a80ef060e47ac193831b8e2a0dac2ed86db098607dc0a880cb06460e3c73b903125f222243ad430781de024401a86f50bb61b6c37c830706360cac199c1ef0ac10cae1b586f51b5e05ec1e487130666067c19593d0866739bc0218d6f08220f5c1e99446865741e4918836b0dea067ca0d810f1dfa4f2c036875b271e145419983d30af650bc31d431b81221b6c01a80ef0dea0cac183d07906d6130c0fb815101964be4191935b10a6067c0218d548123024433e83691afe0ae2172d27923024932048c0f901221be452e870124f249344eb8a3310ce1a1c178875511462e0a16fc2fb1be5024629d809083f714b419f4091a42e00d416f873501221c8c06581fb07910b7e90b8035069603bc39a80910e2a1c8c34b92c705be0f14191838d065200d473b87350dea176c36d82e522c614bc31d42e58a4a173a16fc035069607ee0fd805c851f0c2c4a04223872e009c36a842d0a7104ae37a87bf0f720a3c3d08827043e0b9429a945a81231cd407785db0c0a41e40488a8e81df00d437c812b060e0dac077867d05620ae4043806f16f20fe49b683830cd6510c9d986c5077a4e3476e412da4fa33148ca865481df107418386f9006a04ac1b586db0cd60c6c38d871323d6180416f840d0da21b4c3628827025a13a408680ef25cd04b6206836b0db604443099089025a225419c82231c450c6e37c830702560dac335803506360d0c43f832d0735107618386f9006a04ac18d836b069619ac43f839b081a0cb41a18601077613a4425927d198a200c370869a865b1c541fc840d0bee3b6a18dc36b0e6a130c762815106460cb419487bf0cd60d0c18d839b8c061b4420e852286371c5436d840d0bee2f0a183c6f9060e19f41b4831b05610c1e183854102550c1e07c83070e02219c3aa8a5d24f228cc9268687257e1b844d393c923c228a21a1c6db0c021b2c39243078a7604ae37c8035060e0d0c095866b1dd20dac09781ef259e0b7a1a1c12b006a0cae37c832786961582192c66b23d6010c9dc431b8cd647ac9d98326860f) (ReplayFast.packedGroup 6 0x4a0c199819d02c601841da8211044a39121b7c3bd01c607cc38088611c1a0cce07d814485cb038c08d83bd03e640e46b984c70a7a25dc27e8669042202a46c242db894632ca133c3c300ad07ce08d81f30e020f84430883111ba17cc3b9836f046a0b945ab41f38236428c07d91d303e5098e08a931083e71c2c19941e781d24d6a08dc0e306d60ef408d81ef1f1607cc0f382630cfe023416d86f90ac21c04430839b05fa099c1ff8054873702342f38669042209f489a8e37033a058c3bf83668237038c1de8263011a19fc706941b01d20dac1cd811a878b448c005919904310e6e0ab8e0c82374ebc08d80170f0d0c9e22a845b2071098e13182db01c607bc1cd83272672110c11b439ba5064cdc4d487771721098e16d839b04c60dc48c08327864e16341e6426385b6038c1cd83bd06d617542f3870120fa0f14343823504c50f16430883111ba0f84433875510824cf435586ad08c6136c17384a70e360f121e6d33717290f0e06a808287370e6c1b7410f821e4c4216dc0e303ee0ef41e1808d28360f340e1893703ee0234a0d81c30cfe3b14a3b85770cd2054416d84f0879b07dc706842122710f0e07181f70e6a0dac3808861213e1dfc3b98311075a1bcc1c29226877b0df40e943b1804a463a1d6c313124e0d8a172ce1510be1f44430877f0dc20e1417286411c5a0d82191c50906450e6e99c8a22830f09140e940e3814619340c383ad01c61b941d840e381c60b941cd43b1981a164452343ad8a76038e1cd9307030e2c741cd83ad0ad6165407143ad8736061c9838a1c8737061c1cd8aaf25064f242a08a028737520476a4397a9021b9a1b7d33717750cce99b8b5a830f38540c3836f06d2219c199867f1915061e70a8861213e0e5c0c38ffb0b222cb20c3c39706de0da41998e1510c2427c39a859529020c4c0c380611bbe2c621cbc8ab1c290dbe1b78e1510be40a443086e10b2a162c99c83970baa390c1f08ea127c22efa1cbcb9b16ae083c5c843818dc21a1c57c436f9c2a218441885e7140e3b4499b8a2c827704ec2c8858514750d3e372929304d50d0e26d9324867f196c590433b90c221ac84f877f0fda073a135c333003609ac9274339815a0dba172c6fd1c8617541724333a9022fb4214432d8fae4d7a194c9f11e462a5a193d33717510c2636c851085f702943d7429f847217c2147cf591a2507e60fc82ad09f509ae135853b085109aea40801b0a7626520e9c0f90036074c14f924b051e09aa14fc53b053d0b96430885f07c24f8214fc1d30612520429d81d300362fc2147d4811eed09aea408b0e83a7074c149839d00360a7c147832704d6163c194426b9c2a218484f82e505f639641898589165a03ec1358b1e864f385442f902910ce1d54193858f19a20cae3438be520810c9e70a885f2052219c3aa8861213e1b844a78cc7165234a4701877505ee0c4c63685892532324469380fb1a26342a147c29f1c2a218484f828f0aa60c4c07d880727690a3e14f81f70e6a074c1b48293073a0a3c193859306510c9e72c914916310a3e14f81f70e6a074c1b4801b051e164c12f43239d8a11e452d42e590620b942c982fb9cb22c1a172ccf324662c4a14fc2e5053e006c92742e583a60a4c1ce801b06460b9417d8cbd064e0ca672c832885f714242a782fb137a0b7a194ce1510be40a443387550dc22c2c46188c11c06210c8c186871e190c9e70a88670eaa218442086e12902232c09fc5d5027e390a191c01b0aa60b964ca948108510b8e3aa813f8d0e04fa147d14919a1097e8a48cf883a7074c12f828f00064cdca408ac8851f097c0e98003051e4ce41718e5915710b8e29d800326720b8c2c78abe85c7000c70a8861106208d431c85f301f649fa14fd48114650a3e0e9800304be4ce4a4082e484bf006c12f924b0036074c12f8cd516722f842a78cd51762000c9e08c9e84bf074c001801b1c2a218484f828f053e4a3c12f429f803614ec0018e1510c2427c94782e2851f0a7c5c68b7f0a760c8a0e9c0f903a507ee326865b1671074e0fd801b03a60c9c1478262864f006c0fd948103a7097c0e98e1510c2427c193928f16fd0c9e70a8861213e163c192d25b06210c8e2c78ba0861336dc58e42cd898a29b20fdc2cd003614ec1848b1d15922ce458783eb03f60c6e7ad8f9c86130b8c99c82e59572164c55d42e39612164c58a42cd8a760b320e9c1d317610b36166801b05c608d499b8b5b170e2e5437283eb1c890b8e6098fcb17610b3629d801b059a04f470a42cda9022e3414fc59316fd0a3e99c897884c72b2499b8b3884bf2ca42c78b088447136c89c41fb9592486c59c41cba90231b2096c235167504ae1b59438803703b400d85db032a19f43c09443015a1f2201ac36d05c5006e076801b12ca00d4283869711da148a01ac541003703b400d845714bd006e00d80ed01f204ac2ed80350db6072c11192c703f622246b485a7241604b48eb8d6f00b9088e07c801b01da00d436d85db0396097c4448d690b4e088c9058583225d097e0958ee8844735a42d3920b07aa11f409684d323ad04b63128582825703b40968035003604ac37a80f90446113c14f92d90b26125a111c66303e20ec20fdc44f059a0bd445f41cba46a4e8c131884305e624bc47b412d803603e42a3870110c2427c63e844f117e)) (q (ReplayFast.packedGroup 6 0xdb433e86db03de0ed436686c30d961b3c410938b10aa00849ad819c84b30294046867d2766096470b40a580e202940588ec505950966285836d0a72096470680e91ab5096612c8e4a859708646b983fd09f909660f78258824304846a541d7844a1fb4527417982f203ec18987c5213e44f43f3874906c105e6046836d1c1a06740e682ca824304846328379082a0b9c1fd8311148644fc84f827d02c61f9c1968d3102f233640eb866907fd0fee20a812118ca075c1fd83ff85e62ed21fdc12118ca0de41ff83610efe1f9c1968d31082a0894173821107f6336220ac12118ca0de41d087e90fce1dfc1b083ff84fa08940eb83ff0c562ed41418d4687ff33641ff83fb8b262302196c12118ca0de484689fd0a821d5a0bcc58902f1075e0908c6506f22aa43c989fd07f60c4c8ef87c503ae44f41968d3087f71504240422786f2023411387e7213e1dfc18991d906c5089e9c28887039a0b9c6ad821102c6089a196c36302c6059c0bcd3a51a39048619684150cfa1b6c1b4812111462aa2090cd4b02f234040908c17070a0cb420a867d0db6258444e86991ce213ec1ff8d310cc60fea0bcc32d082a19f436d83690b0e34745e78178882b34f46a385d50242305c6a588970dd20e1439588770efe210442d933d0a02118c2b48d1d0b02058c1b143c985e24a3c117897c865b2ed40908c171a8e352c44b86e90f7104861e487351a6222ac09081ef167a0cb43098371075e2ed420a8163227e089410883fe882b190c3ab43af845e4a3c1788414865b2cf4173832d05fa2ed42c18d46865b0f241d7812106960cb21e4c12111560d2c0f7836b0792144c698870f0aae1d5e2c68d008e1f2cf46988ca30cd6138c32e8e5f1cba40544e488e109e9144e2a381218a26340409081798b1a34c2090c17906261f343ab870f1a3a05e44fe86f70b4e150c09088ba8e1f21fc289c1790a76230c5da8d3106261f1489e90290f96207c6a585851a3a351c44b82830a26166c38748c38a7634c40bc88ab06261f2c40c89610b0a0ffc68e86631a7a351c8d38b3c82f3230c698817907f7161468e417991860ffc07d945d1a0237cc1f088c31a62101c1fd8d3d0142328c6a381791a95230ea2e88c18a763402455ca991a8e22ac5da87d7167922f63888dbe91572aa444b8d4706d219fc45586991cc2228a455c34b167a27f408083130f9620648d38d3d0db6228e2c8858b1a622f3c68e48959666406243fc5871a01215636d86050e2a1b5a20ec41d11ce1e02429c0d110a91fbe3f7807890a3005ca0f41af8ae606ba26cc00b09b2173a425c245108a381a06dcd7d01b612aa422d26f166e08bc5d7483fa05e016405580d5217a26b241dc6f91782006a41cc2250a0920d611281d2904f191c178825326ea4a3a177c2ef0b05207611a87449007194497747ff80064ce23ebc2f10b05122635784890ce51ee612e838522c10c7617a923e83831ba40e0831c8b4b03e44214583845e0a742d2928e84df160c57482f116cd073e3f687cf0fc2073a105c241047e009a0bbc20b02ee09bca35419b833e066c07494028f5f48f44ef822f16cd1e9e33094428f3f48a45c647858092010c3c34781846a25b23a9c06b00e212aa3a7cbf70b1a302a3a2c2f50fd11c6e428944e8de71974a204663811a21bc28483cf28ea322232ac7351b7d18e62768ebc8c4b0a0c4d5461b84fe1fdc26092072189186617882f51339183e05b919e8c0f00544e3460392de16544c641aba6a246e2072c79f0356039487740ed81da17de203942a8beb42ac07645f3a8c226aa2f8ce790c7517867f484c11fdd16b600185028a6f192434685368b3f370c4bf82b48b070bd41798ac08aff31a43344575930a0bcc4c4456b86da22f212cc50b04b214e2002c0051f2600147418f208acb19f43c343158f0a0c5229cd3b3004e090428f418d8dee4db40c680268a6719f4120840d23d514be33e85df047e1812292c7110d01091e1238c828a23101c5bc450da38a16dc7c741a18342177c2fe41a18a1639b40d044f18216006a277ce1510c221043bf92ab0d0e166c28944e98bea0c1226bc67b0afd12ce2598aa48323064456444cd87ee102c9b644c58d1a350a259c10519f9129e9c784aa892f0c0c21f866d1fb112066808105155111fe5978591143511f6682858d1a69116e597858d163510f621e858526450d0e657922f251619fc0468235068651f2134c83904d246ba1f9c3f317161654514441d846a107222ac239046a279a225ca5509e9107611c8ac4882f08e411a8984882b1f2c3e28469227a0a8c6d08362880b34e42c68d08871f0dac1c78eb887ff34c42c78cd882f3138c41c410f86d607bc08740cf819e05e21fcc9a10b1a268a1f9c58d0f4d0fae5d4858d17290b9695b82e4853f0a0c14f945887af20ec1c18eec879b40bc02c803d095d072e0e5844e86834e341c18340803f1a1c53840138026007c20a93c48787427c3bf83ac873702248bf41e7811a0db470681e703350dbe03080a28667167c0cf42e5a3c630ea0c8c191167d020e277808284c718ec225863280c3193403041f38d0e380c41a8a6f10ed046e8fc875a80c3038c1b583bd02361b740f9947b011a19fc03081f711e6098c2a78d5104cd0186380886106de0b941f0883111ba038c1de811b0dba07cc33f808d06d6) (q (ReplayFast.packedGroup 6 0xc6404a8271032a28f4011836d076244d40dd8027096219dc0b181cd06c61f74841814915023fec57341bb812a0c640ca8225147a19fc01182130cd20b9c48a8a8115ce11cc62a86510dd207ca0cac58d06320254509819502f211ca0cac6e90b1a065418c8a130cfe06ec573865103e6310a0ddc58d0632284c0bc8094832b0254011836d1502089c5f740ef97f216346064087889e4b640ca8c6d0cfa03bc54e808721020984129838521cd021e0778a9d032a31b40fa8711012a4b64138844f03ca06ec1d9808707b20c220ddc1bb0129079696c80ef153a113c04a81e503774d2c2cd81ba83cb03bc0ca8c6d03ea025413883b303ca021e043841083cb1b2438886d926b903be0ca8c6d03ea025413886f103ca1b4c186808701de1c4404a886d0cfa1c1c2ff40ef84e207d40138711012a21b496c80ef07a6166c0f482250bf60c443e290291f1e257c13041e98cfa1c1c300408786da021c120856483cb1b6437881f506da07a40b881ed03ca2f220fac52f2766199491841ed847e09045e441e98de20db436c81e9047e12c41ee8e9083d31b64378867d0e2207a446a8d550cca4ecc28a93fc83d30db400b81e5810e15920cad2d9089e079440e82350ca20c4441287cb04021d540ca41e5a5b208d40f28e1b0641079611a86b3072106ee78f88be832b16342c785b71b7a30aa092c8490129046e17287a3012a32bc91783790046224c1b6808d0cfe4a2c343811b04fa0adc11293150879046e2ea8452821302d416b83c4816b08444f0866881672e8c2c68b8e8113022420584ac812b025408d8ee2812b0254059895701c6095c91b8711242e2a6c05a8ecf0d020fcc18788030ca21c6a05acee3012a29cc8ed80b507e602b490b8ee3012a29cc8ed80b507e619fc0598957153621ec3148651061d02d643e87ed1dc60254539825b061d02ce05992170212095c91b87110d0202d208dc68715350426771809514e60e1404a8a731dc61ba40848e031535042604a8a7310f21f1ca18830e816702540598ecf02120c3a087c2f3247d042604a8a731dc60dfc90b867b063a3c4c1129407150502ce0518256812b025412b80b302120c3a059c09504ae0c3c059948112ad02ce187809504ae000c90b92370db61cec2ed8ee301660bc41f991770c5a2222084cee315060bdc54d40e988164e5a059c8431535025604a88af01d23b8c1878ecf0212255a04ac0e912ae0c3c36c8095246e1c4490b80b30e120d343928ecf0cfe2a6c1f9932f0d0e3b8a059c10f01d2255c77180b3061e0fcc17880e912ae08c418182451fa9043e0748957061e48dc38892170d023b3c7718109953603de34380eb846a4c52074c30f246e1c4404a92170cf63b8c7028ecf0e7603a45418ef71e2503a633d86f10db21c4484085db099a4b4204ac0951d9e0da405ac3f315361f5c18740b387e61ffc12b88af0c7a4c0c54d4095812a02b41f940958526416a042ca1102022632012c6cb22ee19f401285ff07fa40bc38b8059124202a43a582b4804b19f404280950bf60aa401240958e2e1b3c36586c30d9a19f442a83fd0f91021636591770e2e008c33e8085056e02546b68424810b19f42fd8025010a3592052c1e110c900963b784ae80471b6c1b6808d0042008c7068d5b01d20094470803509ae4e449c580b3016a26b4148857e804b008c706836d1ab603a40368021011a00940528713004638341b68d5b01d201b404686db01d6082c1fb886f1ae625248e78e2e81d7008c706836d1ab603a4010821101d60844168836d0046356c052871300421b6c5e59240814b1c4c0118e0d06da356c074806d0db61b1c36486c522ee029428f81950e060ff4993866a81eb0864092857a81d736443ad40a5814a008c706836d1ab603a4036808d04160fdc4378d73239e1d6a052c0231c1a0db46ad80e900da008404680258c5619a41058d9110de1d6a011c021011a0db433e802303ca00948b9903909561d4c1fb80eb033a035c11f820b02e202948f480b70eca19a2075c0230cfa009481c83f70ea604240874025804607c439d8021004a03ac012802303e21cec9d985390046009408d81e5004202341b6867d0db604240ce80f702e203d43c3859f120611ec04f85f90ece1c1436b411b804a046c01181f10e760084046836d0cfa1b6c29c8109033a05c448183fd2372314c05b86690e9629fa08dc021004607c439d802501d7035c046836d0bf6082c9d68902804b008c0f681f1011a19f428583f70235008e07581bb004a008c00c85c91e5106ee075808d06da19f436d81bb09d6173435a93888377023433e84ab01d61d4c0dd80b70db60db4010860f0cd21d2c2e58766837707d40f4836d0cfa1b6c6cf94390b8e4d2c105948882370c9c22540eb80424d4410f808d0db603ac39b88e1037646ec4d6850b064e06aa075c02126a2087c08d850b01d5087e10c80d9059503ae39d810f00424d4424191bb01d5046e01086652372206c06b410f8042082c06b40eb804202341b686db02e2145c9a5819d0b8a06f407586ef2072202c36b85f90421029608d886f06ed008601082590bf61dbc81c402184b2029436d808d06da19f431582110a2200847068d5b01d20cb40878db90c0a0ff41fb8d51004e13ec340821f0cd62cac3ad87c1239e12aa196c36d011a079c29785648043) (ReplayFast.packedGroup 6 0x84141808906f2049204ac0210fae021c2d54089810e008469b847305de3aba043c0870042113c059865b0df204f40f44087810e02cc077800300420a4c0448eaf266e4a0475f879e8113021c05980ef000605c470a8861213e05ba043c0ef01ae42842ed8095010e1b6c138836b00420a4c07490af011211d49cb9173237219da044c0210526025485785db0cf61b6c1388089272d03a604380d70bb6428433d86db01de09c40598605107603a2077c0b301f2021c0108191025213bc0774129804202cc37286fd10c21dfc12e81288323064405980f91a6e23f458b4191816603e40108191162e3f4411780f483231a1c0778129816602541b5802105261b9437d87d70d3621840f7909f13361ddc43440d781ae02cc0c8812927f23aba0c8c0d706b6035c059800300420a4c09486e30dfa2184433885f10821d54814819108b21434596417b850604920b8d48117dd05be947802081af278c05980210cb638e497740b38166035c23e80210166035c3eb845a81af025404387110db60dac01087330ece0c843eb844e816702cc06b41258d0e0d8422987e10d6607ca06bc0d700421f5c75f8b1481af4c3c69440b381ae04940108283010e08e405991850f96058c40f931d1b4d049632880f5965a163458c40d7804208e406b930108f9035e010823901ae4c04010823901ea163469786ed165a4a3c17887cb20ce20643d4875507d217bc13b92ef19261744127868304c503d601082391632036e94782f1116d035e01082391c1220dc3e780b3a4360082043c087016610f2043c087087902d60f78056810f0084117922f010e4ad4940865b2569021e0108293016a0914657809506d61ccc702808725761df420f8307107d02d6010822f012a0dac14980b5256a38146438df108461efc14680b7271102d6010822f01f24a0491740b3995e008433d928b11260bc411886510f75021e399866510b100860e580b5256a021c04a80d7016600840f68892816b02540bd808701ae02cc33f8021039609c406d86bf0e321ae435e8125069603d43348211016a0e0c1098249073605bc22389e316663a5a0b7c6bd28ad03d6046867f06d60bfc17e83b71ab64ebc0b780f508ea5222092c08d0cfe0dac1c781250b5e4f4a092d0e90781036e138809502f6021c38880d70166023433f802106d650e409280db0da21b4c36284dd20d20d0433482fd13b60ed407a81710cee17a490740db81ae16bc04a80870166035c33f808d02f61c441b59439024a09c408480210396036c23b850f0dee21249cb84dd27a60e6c334838328ae111c4f18894824b0d2c1dc83bb0ad5036e138817b0166035c043809501b61b1c36a85170362084409293d28363035c05980951ae61c440438e2b042604949e9866881b735cc10c82710e2215ec9ab93d30dee2224334821104423a7402480a907de036a0bdc17b010e025406b80b30042072c95a8061112505ee043809501ae02cc01081cb02f62fbc030840482f7072c043817b00c21d3c374847d070a06c40b191650fc207ce43e8e028363072c3a78271012a035c059808d010e0dac6ad81b1033a03ec6d981f305fa19a4108827d044a0c54a1941f385b2366410c417b810e025406b80b30042072c98d8efb01f21b8437d88610efe1c4433f836b070a418c2cd943322ca09f40b186691ab615f435f83b48167072c059817b046e0fac1c280f92302288a0bdc1cb0166021c001817b06960fe43808fd710ce217c081875520522e2c0f98b9482f7021c04a81cb07d602cc0018e1510c21dfc84f836b03ea07bc1d6837102f60b9c4218a2283eb072c1f580b30006385442f902910ce1d5437083f90eee2e2c0f9c32b1445072e0e580d7010e1ccc36c809506d61e8c38887671df2288c4f3865108aa4c020e5c09501ae021c2928021112610f4328834281af021c3d28caf0e2202541b580d70e663b246368321089e06ee328930681af333406b800303d2218484f8195906a0c4206bc061153a31b400d82251fa1021e04380d7032a06ec0f481cb10c107a63808ccc83af067413e91e68397427c6668311044a006c0e541bb810e07a40eb858d01ae06ec0ca845b046a4c0468241e983ae021c06b819506fa06540dd81e929022b9a0f4c09504220b9c0f441d7810e035c0dd819503ae34d4a4b930083af021c06b81d7187a06ec0ca8c55209214747eb41eda90210f20ebc08701ae02540ca87011fae46d40eb886a83770254011931b150206540dd870110d61fb4a2588e8837706540dd41e9a25a07962de87da8377089404a8023236a4c6a0cac09501f23334011931b01f2194422d414986261f1489e836d0c56084413e82e706ce46440b181cd1ab5046e1b9817881b714549b3802681af021c059939b07d60de406b82370b5a1a1c51140d78632028a059cb930b1a2e9a043c0872736279c3d280d7044a115477c867b280e02cc75b83ea81af1d141f54087812a046c0438271011a035c01191350762036c01380490cfe0db433b839b01b2112c258816f0abe081206dc095010e008c13880d7226a0ec411280db0db2005c1098217042a19a4173814913c64e5c77d835b162e194487c41498db22caa06bc7110db219fc1b680d681b7025404387110db219fc1b6814901af035c31582111ab6183c6c891c901b615e437784dc8293))))) (q (q (q (ReplayFast.packedGroup 6 0x204c0b481fe809b0004026410782ba357a064d0c50f062004561400d8192003477240f18a5601547f740ef81e23fb401f8f370eda26d47d2814f1ed203bc060802b020d03c67f68fe7024603c47f4412382522902083c48b2192363403c40f1818200fc79b802b001e113429585311fde3da402a80df0ef61d7c1268a4100f2041c7f384850a3200f447840ef801a3faa02ac03f1e6e003c29880548193127c02183d5001e386422b8df70a8251b4064400d88ae0f5401f8f37001e003429585311fde3da40d990c70ef61d7c01e876d136a3e942a090cb216d00360068fed0932024a006c00d0a8226d2006cdf71dca03bc1ea8fe9096a000401e80570822121401f8f37001e1db40a78fa51ed242dc0d2800d0eb903be1ea803f1e6e10cc01e8c990eda26d42a084111dca3e940a78485216e527c7b440dd9ed202ce01f8f3721921dec3af8491216d01ee01f8f37093601ec77287610ebe018c05e910101de3e6c059853101b903be00782b31ed2053c6af40b3807e3cdc059852d01bb43247b440b39fd2013c01f8f37001e00047f785e10352300486382bb1ed206fc2384093898e000422e84f880f700fc79b8485093642dc7724055a7da3da2026c44d02ba017201fc0b3007e151c02a403f80f63b9401f8157009901ee03d80931fcd01ee06e80bd00f503760be80b30b6a0004210814301ba3fb47f48433096a04d2006c7f704fe106c006914281bb055c9e740b38166008206bc485121d03264db8fec816714f42a08001279d003e0078fed026e357a03dc1531f49015629d8118805f35fc0fe9156801f0efc0008137001e05347f3400f826e0004007843300b9003e772805500763f3403d8ff10bd6003c017807d889a3fa2007c137001d00be24a802f07960fb409187f080f704dc000846680ab04dc026c00100a9012e00090db1fce14c4230907504663fa46ce8fcd1fc63b9414d8e20805b201c772400f80ba000600080c91dc900060258fef01a23e940d480d51fda16ec25b800f0176018c06b84e71022203c40a875f0f2e01342f181df00f204dc000802d01ba3f340ac8fe305d201f2026c0b31e6e03447d2804d014e05f40c0807a81af03547f6849501de3f9a059c0d51fda012c7f780d11f4a16ec25b800f017600ac0c581351fce03bc0b68078809b012c02686d50ac615f4059817d009a029c79340b381ae032477280d51fda012c7f784b7009a003c05d80a70b7606a40598fe501e23da409a8fe70b42208c88090c901263cda09ac49502da2902059c04b1fde03547f681350bc60e7c059413580963fbc0d480d51fda16ec25b8791040e168c3938d6f1fe503c607881a9066a04d42d08137101a1e640ef409388ae055c476404b8186024c7f380c900963b92049c0d51fda024c25a80c38a563fa2049c52b0a5a3da40498fe9001e02ec05580a901a603447f18fa5034a0024161869f1fe5024e09b89b480f711147cd404d809a01ec7f480c91dca024c7f3804b81aa3fb40698fe30096013c06a8fed096a12540618fe5001e02ec0a085b30b6a03a609e84e6818703447d280d31fc6018c06a8fed01861d7435480e91fe1050606a8fed092a12d4027800f0ac605047cd857712ea3faa0a0c02f01aa3fb424a80d11f4a034c7f1883d058250bc7f2409388ae034c7f180d51fda01ec7f486a71fe61aa40498ff0825304a43b0413d902604a687e81ea82471fdc0f5407b8a5601360268fef01aa3fb42dd80d6809b3fbc0268fe901923b9403d80d781a23e9203dc063009e03547f684b7001e02ec055807b01ba203c2738485091612540918fea80f7035c06a8fed096e003c0698fe3057a3f840948813102243f43af807b27d63faa03dc0d51fda04f403d89e11f9904f624284950a920f547f34129801e03547f680bb0156383c27386a9090a122c7f88feb12621524893861d146d048e9518fe6809b0134059c0d31fc5013606a8fed0d4e1aa47f9804d1fe1012e3538ff2801f03547f6800f1fe2034c3548fe2801f02cc21980d51fda02ac06b800f0c3e14c42958dfd1ed23fbc06980c901a23014773804b1fc63b947d280e90eba037415e84271fc1035e06b8ff281eb062c5f390c881af03547f680d30d4e3f8a059c43301aa3fb405d8fe901a60324068804f096a10d421c8fe31dca3e947f38ff100c602cc3ae875f01263fcc1618c0101ba035a049c0d31fc6013c06a8fed096a03447d280c91dca018c059875d01863f94049942f1fdd024e0688fa50352024a077c0d51fda02ac242848b25463faa059c03d01d212142458feb07aa02cc20885211e6d03a603d90b71f9a3cdc0ab9074812700f40648ee500c603447d280d31fc603547f684b5009e02ec0498feb07aa1a5c09b8157029e3cdc7b4818b01be02cc3b0875d0ec644040618797024643147f281dd06321c347f740b3816601dc2fd8fcc812703547f684b5009e024c0648ee501aa3fb4245806301a23e940698fe3017603a47e6802d00f60a6c3ae87630282030c3cb8fe5285e3fbc2dd82ed03c503a683a85fb0cda15644b3404d815602a402640d7834a3fbc2968f688167104c4198485216e3cda04acd951b261c92044c1f7011a19fc2ad863903ce34ca043c5d5011a51f426d82688043008404380891d5e2b9c1bc817b01e9022604a8089004234dc1bc93828113) (ReplayFast.packedGroup 6 0x2cc2a280f2805f326c09a8c9f0d0e00bc09ec545193904d66488c9f06f21644532858f18e605e45b8817b193504a61c2817a817f000c3804033847217541418311230a39043e587c5006611a440f913d228e0a7433a867906c202fc0c2848f059e12fc0d69114824f0bc41798aee824718642ba405f8c422b7a006c00d00bd041e178822f116e4a3a078c2f50de503be2ac802081d314242c0849d06f50306060813481bb08d44cc40c99ba2006a061c6e10df6217c81488670eaa0caa05ac53f001102ce29f8020813b02bc05886a081332ef41bc8b6a8127182c4df408f8db64822043d423156608e456a407fa44e2ce41178bb0807f105c01f407d908a3f6a03dc6870cfe021a036c5fd080e18d418240559b3a066a026c68719c5012e1b6808d03ae18aa01bc6e30eb21852017c3790b5900b6016802f236a00dc016802f0f5e012c179804d24b61c0443085430a7620c420e943e809b16d43d7804b05e600dc017802b0cda1e04271858d287e15041ae8417202a076c0d58fb4809700b4017912d0f5e0c0c02581e524b5012e2a185470cda0d74801403f934a08bc4c9403784de00bc181803706ba11ac801403784de00bc1818161200600c62a5866c805f03e4016cb47048a211418184971faa0d742ad8303048a2d1c4228fd506ba125c2ab8020805714f4010400f8a860082006c68d0d0e2cea004c54500410006000800d009a3e92000c00d1f4a003c00081471abd0006000800d1f4a05f40778ee50d76003a000c00f001a3e9482f802b1fda00347d2800f03723fa40048feb0002383c70885b5028e00bc77280c10916412c21c804b1fe100ae0068fa50b9200347d2800f0372000482e400f805a00fc79b8f6901be00247f58fe907a212ec027800d1f4a01a402a93eb001e1dec8e5875f1c7e11bc2b180311fde15cc7cd803702fa064c772802b00f202fc03f873d1fc60a4c1048281254a3f8201bc00d1f4a06dc21994c302e900c67f480091fd63da40168055001e1dec8e58e3f27d610cc00083531f9a00c42b68f9a8063013c0048feb00d200fc79b80df07a200c439e800d1f4a06f48e58e3f0ac610cc000803700da170c101406d807e3cdc018875f001a3e940be81931dca08ac03f4037a7620e5400a80b4801f00247f58fe91ed200b402a93eb08660f4425d803f1e6e037c0278069001e000409390c50566519c18c8fef1f363f941a98fcd006200dc23788090e8208346d28fe0806f0004036873f001200da02ac03f1e6e037c0048feb07a212ec00780010ff21ff48e5906d08de049c86282b328ce0c647f78f9b1fca01b439f80379b4a233a016c0091fd600b47f680371fce123c772800d1cfe3e9201bc02d1fda12140068fa508a2355a016c0091fd600347d284870eda3f9a006c00d006e00b2006c07d0866003422b8fe6801b00247f583d1001a00dc7f685bb018a12f424384e7102643f41f2403788ba01ec7f3800d00123fac01f8f37205e3b9424790b70ec21d7c880803700aa3fa201bc08f00123fac00684bd035201a402780371801023e22e808f1ed200342cd8009007e3cdc04980e11f3635e47114093811e3da40498fe30efa3f3404e809900f63f9c00681a900123fac01f8f37001e00040598fe1058e0b241068fe51fe6192c3b58e3d0f2e01b403585b51d8e077a059c08f1ed2024c7f182bb00f63f9c0048feb007e3cdc03780b31fe60b3c7f281c51cf23fa4879814f1dca08cc2478ff1216e366c21b40b380123fac00684bd007e3cdc0058e3d037e16d47cd817f035d024e00082c1057a0b0c7f28fe11fe601bc3b5408f80123fac03d8fe7001a02cc772902f007e3cdc06f80091fd612f40078433089203247f4407b8f5611440048feb000200f406e8ee5094a2aac27a400d9fde0034047802d80f600b2047cfef001a0004265887480f700fc79b818b01dd00de05e802da05e3b92006c52b1fd200247f5803f1e6e10cc29693eb02523da2004c0091dca00b47d2803f1e6e062c077807b012500260168fa500123fbc0d4812309363fb40168fa500123fbc2dd84b7020e03142508485001e00047078e11001a05f40f1839d01e2203c2738433006e455c6ce8aab015a153434a40098012030a006c02d1f4a03140078fef020e16ec0ef4009805a3e94091849b1fda00fc79b800f00123e6c03281a302fe050400680e9027a01c400082bb017207247f282c705823f8c153808f0515003601f8f37005a3e940048f9b02fe068c03280e9027a048c24d8fed001a01c400780012072050415d80b903923f9416782c70f423fca0a0c4b5009e03142de88a6801303a409e812309363fb40068fe7086a12d40168fa5018a01c40078001038602e415d852d1ed2069400440e98246126c7f6800d1fce10d425a802d1f4a03142428fef0b7603a209ec12309363fb40068fe7086a12d40168fa5018a121401f8f37001e134423a8fef020e06a42dd81df09ce05f40bf880f1f36186c8e08f688247024c7f6802d1f4a00347f3803f1e6e048c295852d1fd23da425a8435158604a683790c8824700b47d280931fda03140078fef035216ec08381df02fa35fa083c0f10f2100b60ae802c81e300347f387f704fe07ac0788fe8805b00b40068fe7007e3cdc0ae804d1fd2041c7f680ef018212540f584b5086a05f40c290fd1f36)) (q (ReplayFast.packedGroup 6 0x14f40218007000a23b428386dd004e1c5433f8e270a4600f420940278a7e23b429d90a5015a009c6ce82b8804f36742838027008614ec00386f70dba387416892411c3a0b44365871110420e0c1eb934511a241cc71e84aa808723b40568507008619fc2048056808723b400380050dee141c36e8043015a141c38a8523007a015a021c8fb0bca148a013c0070a7e19b2003c0270a7a1504021867d015a0e24003813101220112003c0ad0cfa001401388fb0a82010c00385df0a0e023c37b8ec904960eac1a440458a7e47aa021c53d083d001e29e8027015a1b740028507011e23ec2ef85dd0cfa14fc2998007031a244c0ea40078dba1bdc0028507004e023c003813111f6177c2ee853f0cd614cc0c6816d1a9e3d644a1809d0125009e2a0853d0d960592002c53d000a02b402285411de10016002830d0616009c02140458a82001429d82df019d009e33f93c5008a15048518027022e0f6c6b940438a820014045830d06161b4c283867f278a01148518027022e0f7c1d1847702650016186830b00860014035802707e215046ce40058a760c2c1868043271e022c05685070a7a14fc290819f0aba0014023904307ea252c9b6404786160c34021938f0da61bdc04580ad0a42067c2d880ce800b1e1c33f81a104d60012021c08b061a0c2c36980ad0a0e45d429d8045008e012420180430f0a14fc0d0819f14a209ac2ae800589c2001492c408b837200f418581b9022a011605685070cfe022c20480450f0d04560dc853b0032141c2918115023e033a0dcc53d1c5104ce186828702661d6a02bcd9d0d22015a0dbc60d01d506c62c88a16835f361c6c4872482a704644038153033506b618d921a8357162c4f541a3900e21c415c41a1894613d20c9c5091be630542c041918c9a04820b4c14305e22d7207bc2f5109903ae4e8803f01d61f5c4cf40eb832203ac399836901ee064c0b4834d116a1a647318ec882d305a40c9c68713a905a60b4819313a905a64d880f7007e064443b8879213e20a437589cf10e605a20c9c17f136103de01f81bb005d03ae01f89b901d600bc07b89d481d703ac31e803f13720bd40c88661139e1a14356884f10ae427c3f68f9703260db46d68972832703ac0c88661139e26e431e803f05ea1a14356884f10822284231833106e2027c3838ec881d700fc4dc82f501d6273c32386850d5a213c41891a7005e19f476c40eb9372064401f82f513aa03ac0178169044a1fa2075c68701d600fa0c8c19102fa274c07c88851106275470a86870b4a219c42f886b0a0642c417382c10eaa40a43f68371036a0cac35589cb018e12dc0a888a713723e5c0a1419193a62214441897313aa029607c8e150d0e169443385910a0642c416085970eaa0294355418185ea16920bfc3852581048e2da8020810b040c042403f933600fc29f8170807f265c4c685931316048c4c9860302e21b6401087310b0e263c38888e1007e0c443e2913d0f9620644c28ed126fa097431e8989115e261a0b8c123132626644cd86e1212e2184418884102e2263430185931316265c07c91b511ca00fa0b8c9991336425c433875510c220c409189930a7a050c32991b5007e265c1f3898b0cfe007a091c1710a76263409185931315048e4cb817f133205c44cd90ff0b4a40b430182e706e2008c0a8812282ff15140b8c0210a7e2664010899102fe08940b8858f131505c64cc80210302218484f81708317089407d90ab0035060637f87010dca000c4c3417f803617dc471853d0cd505c68a084070a7a42920b7c64d0d5505b62ed821c814f1cd405341698bb61e9a0acc635079d04d648f8134814f029c17d4143828602cc02f41438a8a017e02f822515fe03ce07c91b480bf017c5788afd15fe03e40a180a3003600bc58085d50dc203cc721886110ce2104171414395fe017c0e9822501f24a04580405f8286017c0ac83690046009450686550b222bda0accaff156e03e457f9337005e056457b80210b0a101c57a81138a0a0894089415980be2bfc99b802f16021b6c33d873523a64a0407d822521562bcc2ca8587141a04ac57a405f95fe03e457f8b011c2a2b7c02f833b1419017e580805f0046050a02fcaff00be03e44218afc8287050c01740c381f2030a0a1c5e716022bfc21f89c31c2a218443387550ffe2adc33f801f15f9050661382f316e904d6062821a820b0c4435b82250ba20322052c0c7096e0292076cbdf005e03b431e810517a204d45ee813d80363854430909f10e50416017813d028204f451a863d17ba19ac70a85db10c2427c082822501921552082ca35062e04145e984070226298a09ec143159903b656688ef01da04f40d08bd30286379a09ecbd10b2615045e940ed97be2b3409e8bdd06b21b8432d8f9510c2427c076814790e6006a076c9b101da008c0368b4917a608bc8ff40ed936228d40808f47062e04641128ddd01d904f6566813d0282050e0118b490fae2f6a0a0ca3518ae16542a88bd2827b2f4409ac5450a5103ce0018e14805f04d40178009193900be64f86e101e62f64001813518fe00bc61191d30eee03ec88689cd06d607bc817819e826b14ec6488c9f01e62f6429f8c9d0dc2000c37e885f2052219c3aa832b193503ce0798c910632189c09e40f38b6a008418c86270a7e3272017c02f01e6) (q (ReplayFast.packedGroup 6 0x647ed8f47086201dc304876102ee440400090c904ca3df419b8535078d00a600a80d11f6a034c80180d5202a02ec8178f03201e013c25a807900b6107c476869700523f6c7a3900d135e3c0414d852701d6050c06082eb03a101e6031801500a204dc06a9015096a013c0688fb501a6400c05d902f1e06053c0ab8f7d1e8e069403c9017017a02246cb8d8b073a0e7c18c875d200e201442e82c3203102f68018f0305260a6c4488c1b1fb501e60d285bb01e90056031902f1e06017402c8353026e00e47ed8f47002a405c03c900f098203743b08795029e05747be8a4b1f6a149c06f80bd00ee362c0ee88b920060a4c1ce82bb060101e600a901700b200e47a3805d205e3c0c0a7815d1efa292c7da80bd026e151c86480f50ef616ec3af901501ae42da00ac11500ba40bc8598059002a00e408b8079019e40540ae84f7032e4c440e187230eb615dc25641179e8e0574293407980f20456295900e80f30164859900d0052005402e902f1e060f2c0ae8fb5017a01e47cf81c302ea435c2b190130976123c3f7846c80f3018c8178f0300ba016400b90b3201a00e47a380cf202a05747da80bd07960d4c7ed8029026e03840a784f71efa12149f3807906321d743e18739200e38cc00040dd826e44040a793ed1ef9033e03190b3201a0f2c027805900723d1c1a98fdb005201748178f03092a290421a876102861fd41f6814f1eea08a406f8740811304dc81781571e06391c8698f4680d7300c59288271739019e374916680af2ab43438ab0809300cc4f9806b0066012402b8a60809301245e389f880af01244fc8a57140a280403d85f30c4a20ba024ca010262008c0b689aa806700cc4ec8115140200cc4ec8117019e271439a805701ba00d450280670a1202242c0857d27fa153c231859b0c7a03ac26f8048811326ac50081630c4a51643ef84692486266202bc08900ae03ec4fc80cf138a00cc4ec8a01111e03742848479088205940b1829f13564f4c1ab815082cb4e9406ec0332681022601989e50b26276202bc03313b2015c022806680af033c4e2836b03ee06640b18a0113f200cc4ec829f135500ce0318117019e2714500888d00ae02244d5816513f200cc06e4165819e271408b805706d61cd436d8dbf0cf650e436589ed1ba2059206ec0cf138a045c02b8089135628042f983170c4a1f2c3e28469227a0a74351836081130844044872c80af260408b8a0100ae26ac3128623140a03743e587c508d2207c89e874328b204840c488e3228e27e206ec1a10625015e0d08117019e27141b4867f00ae04640b38711179e244c06e4167819e27144c0811713da059c0c2891311e603764fc80dd1af506168a78d7680af19fc06789c506d206844c081170e6a153c6ef943b229e27b40b38d771dfe015a08bc0cf138a06340db80fb022e06140dcc08d2769061606789c50e6a06341b48117206a06dc07d8a01030a27e411282dd2642148a08bc2251f22045a0dbc225140206144fc85d51ec6150c0db4117830a27e4500822513b2446c08b418d848a061611281b910e61f2c3e28469227a1b6c06789c50e6a06141b4818d0cfa06ea0c2ca01019e27144d58625053a51649ca82a105ce0dc40c28151130106e61128351019e27140dc83690cfa06f40128654837b1b6c06789c50e6a06eea1c9340837326ac3db8a01044a0a741788998834314ec16e418d804603ec0ac82dc82db1f5c4cc41658b0e2792067c0cf140904ce07d804a826326045308595022f14ec4f241158b2e2602067c99906f24e0c4d580cf13b205e44c087451e26422c40e822502421f9c4fc909f11c64f344f240cf86f24e0c4d587451e260bd4845881d044a04843f589f90b261d343aa89e508021bcc07540678b262792032c0050041018e031806700ca1b94370890680cb018c03286fe80d30894278406780c602fc032c8610efe36d2031c0cf00c622c403181650b2201942a8895880cb018c2ca893a80c7033c034806700ca1644454813100c5019608b811480c7033c031806500ce0d9444c411780d2019c099411582ca15144a940cf819e1ecc40b80b500d2019c0d0896a819f02d406788eb00c637bc48840cf816a36d43ef881f019e24ac0118114819f02d4067853b0b2624d2067c063016a244408b88eb12aa01940338db5031a46143bf80fb044a1f9c47480ce822f02d40dd406382da15140de88ad00c6165449a4063837a22b40e288eb12c606fc4ad81b900ca01a4031806728b21f7c234881f022e0a8426a8678838b06fc4ad86db037206f4456816d06d22f3c2c58946837f06fc4b141b992c606f4456816d0e6a1c5439185950b2e24d44958ddf123a23ac0dc895a837b258c0de895b037f36ac42387e11b6906f60de816d0e6a00d401189470b1224aa0dec8eb0377258c46b806300ce08bc0dd87b3054106ee032913d28b106e603180671b5637548a341a19b92258a0c6cdcf1b6905b6059816580d2019c4b58963026736d4098cdff0fbd047e0228020822f018c033914712b6165c203892a822b256c6d58962819f163c495409da0424f7c440882c81271be40164091871a2f52047cc770b123232045c53d0a7613d2035c58f13b1012627f86870d6646ba023c5410a7a23b2022c53d0a823cd2021ca9f0561001629e8005004f150420f40058a82) (ReplayFast.packedGroup 6 0x8943ce928100631b6c35e86d90c7a232421f400b8db602bc0fd837d010e3aec018800d05fa02bc03086db18262ce4a188861213e02e49e986dd19fa4f3455286bd0db2074c315940528ae002c269821881731b6c36e8cfd279a2a9442480dc815f1b6c39087190db21b7438f8d09168a35143288235015e39746fa866d226a152c0248e37020606ba057c6d90db635145a282350ca21b74684835920ce0fa42a5802e80631b6c36c8245015e21146fa835901722d14328803100dd02e636d86d91a8902be36d81fb00ff01fc8da4087817202bc043860f0e3e1c840ea8d9105aa534a05cc0af0db20d5472680b18146307a043cd910db20d5436d82451bea1ebc043839900fe0dfc72640af8d721b0436c911105aa0b4c1a3400b8d7a1ae400585f0801b1b6c36c8667001901c636d87210e321b7438f8919023206ba037c6db0db2212a006c6d90db62ccc00686d90d32225c74b40658dba0082006c6db01f21a6474b8065054a381c0378071046a0032038c685098901be07c86991d2e1b6c03788df1a7501be07c82a51c0e09f436e86991d2e28c4173871f06de02fc4308831108204b446e94731b4e0f8405784631afa12b2032c6dd01f21a6474b8a3100ca0b9c36d8e3500de01c469d8d4925121b846fc8bb309b6164c2ca8cd7154e18ac30b903880e31b6c46f86dd146203e41b780bf10c220c4a3980af00e203e4337836f017e218441885ef044a23741f088410bae133c88440af8b4a336a038c595121101be34280f91c6a1b6c262836f0ba602fc43088310b26165405780b100e202e42d7806e81731a3466f40b186de02fc430883101f24cdc18c8e3505a6387c7c6828880e302e403880cd1ae102be2ca8111109201ba038c2c9017202ec0af915e80df161c3468d2280cb1b740378071015e02c408e8e931c6a3a1c34e8e970ce224cc2c3894480bf21146bd405181f6014201ad2e126aa3762017c02f01661514017c03500be019401a802f0b6a03e40638ca9019e028c61480bf10c2219c4358143213e1d543f682f51f2e422c35686b106221a2c6508689044a176c0648134819f1cd41b580cf01ae46d464282250b0e006c45e8018819f179c07680bf0286218484f8311044a08bc00d802316ed031e01a80f9027a019401a802f0db619ec01180c7019e03e439a836b03ee04ac8a49330819f050c07c8e1502d216945b9827b1849031e29d802e80cb00d40178065018e299c2ca853b1901031e07c8e1510ce1d542da88430d0e40b485882c1258a12dc06381131136033c40784e70a762772089c0630b2a14ec48b4065806a03e46f28a6b0b2a162c6428019080e044a017c1410042011401a80f900ca00bc01080d70282001462b414180ca00bc0108035028a02fc430909f028e29740a0804101f6059418b41478042051c31a8407060a21cc6e8414580ca00bc010803501f203b406bd1b503161c2a032c03500ca0dbc05f885f2052219c3aa85e7099e03e45b980d706562dba032c06506dd017e02f802e811f1dc40e6808e80bf520402f41418fe62dba047c379075900d60a28035011e29a40228246806b00d40a08b7502ca00d461387e919550596117805e828b32ac0478a69006a309c1bc8179028a2dd2047c59502d6320a01ac03514d2023c01a82c4811f16546414035806a32540a1808f194e059c011858f18ed023e5ba87d7194d00d639a8ca702ca2dd40b3803501d6023a0b3c143005e10fc98341658fae017a0abc6e9070a0f0c63d4145a706017a000c1610001004e00984ed0ea500564528015052a3bca03ec24500f9041e0838860826f0aac0e94131a26a074a029c05306b1042e08081aa815706cc05540098216002462280bf10c2427c01b8147022f045c61f4037822a045c61f802302161b6c01b8c410bb600949b19177121a060c093c62d1655045e00486a5188904560048c4516c2042c05f8861213e4dda01bc115001231143718009188a00dc2ec8c42806f042c0018037127a042c05f8861213e45ec57141158d0a310a085c00901463112083d09f144e4a3c37340f5945a16545c840f38d0e33a2069c10301a503ae012891281bf09048bb801a81bb161c00c40d7805e133c5bb40a58fae286a031c0630149034e03188a6819f018c0f040c180c61da205ec0630f7902ae03188b88023018c00840a98d52395a03cc12716da0bd4564407799ca165454640518096424c474404f95ca4ba45b14019809e0064692404f81e6013c9728b9e809f013c32d8b26809f01dc68c804f19da014491a804f809e14f4647407786be46d2027cb27016a349432f804f288a3462027c0b51a4a10cc03b804f003601e454a859519da02262fa810b11d901e605a8d25009e006c03b8d1f164e197c38088670eaa008c5cf912525dd01de03b8b2713de02d4692865f0e02218484f88730bb62c9c05a8d250cbe1c0443080c919da040c0a24077964e02d4692865f0e02218484f804f003613c46768595152a008c9478b9e80a3008c2ca8a94809f089459380b51a4a197c8da40298cba041a00cc53f0a8a48b4676401780364aec3f180c8802b229414b82991fa900060008157002a000402880d11f6a034c8178f031e8e02f46c587612202053c8648f7c800300a400a80d11f6a034c80180ab015240bc7818e5f1cba016c20f88ed002e)))) (q (q (ReplayFast.packedGroup 6 0x144007836b002e1cd40fb914916464a3c5cd4017803a006407c800f2502089400b802080a3007400c800f0046013600d82250e8d00ee00e8019001e0dac01d873503ee03e48a48d1480772c8400e801900762e64117865b250100ee590801d0032196c00e800f1c2a474c940886101f608943bf804b1d8500e670a88610efe474c49394588067153c017402b8dd20e1474a91650e560b3418f401d803a4cb4939401d801e007468b8023173a00e4690401da63e0064007802b003a2e72015c07b1a4100a60288148803b4c0c690400f801e151c00e400f8052003c00e80b50065003e007802b0032013401d8a90809b00ac00780190b2a33a401dc1810dcd003e015800f072500c62f38092805300ac0148611006200742da833d279100c6014801d0b6a2a4c19e802b05c2234a015c53b003900a62a2801c803f03e4a2590aa803b003c932801f0b22007400f85b90031007e0078c491516006400f8bfb06f20cec3c980bf13d203bc688401f8032073c43e92e11a1d00760598a92801f00a405a8031017e0064430885f0dc2427c015800f003a2a2c5cb87ff0b2e342c65d8021080e4a5c082401d8a76003c05a80310052041c05f400f801e02d4018801d01d609ac11280190dc200a40019132801f003c00e8029016a00c400c8003151a01dc8e985530215003e005801d005202d401880bf10ce1d5443088310032000c007867f003e23cc548914f0c5e039a00ec01d052600ac01480b5006202fc433875510c2427c00c839d151624fc2cb8cbb009a06d43938313070e03ec01081591a1600ec0b780bd2275013605f885f205200643708e031a1d007601480b50062006405f885f20524104014800519d202d4018801d072e31c201dc235111500ae01480b50062000c00c85b5005600bc271804d24f500e63eb8b248063184429d926a805300a4017853d007100a601880b50052345c3278e8b1a4100e601880b50c2100a605a8031152600e45ce8b2500d60f24090807519864284014802e807302d40188a79016a00c4075926a806300e4018801d007626ec029c0f901ad00ee0ac80eb01f603e4385813a803b0084075801c807300643708039007628e46d48879025205fc0798595152100ee5138039806214ec07c80d7147616445fd403181c62ff419f8a8d00ee1c2c080854113d5007688b8cad0b2e29f2007c26b0f1a29da006c6450cb20482005c6db0db2002c007866c8017007422e800d0016003422680c6803b00c400686db0e421c6436c86dd0e3e053c6ce85312456028474b8e7d083e007421080bb012a067c29b40318062003436d86d9007201c4915803b16660034005c00b00a500ee06a85c11aa500e629580318062357c0b0803108ba033c01880d508be1dbc02e902f00b200e40b0871f00161c8415c86db0e3237d40d78d6302ba376c0cf946e80631b6c36c803108d6003435e86b90e321b6436e803b21aa01542168633012e158497d85ce80ab003400586db0db20284029ce971c921a9c747403b801a1b6c36c844d1cfa48ac599403188324352006c71f0e42003436d82450076360410980b90ff5003602980310152002c36d87210db21c7c0b0845d08ae118440382b9095e01bc4228d590019014e054816100a600c4054800b0db61c8436c86dd0e3e107c6ce805505720b7406c805e80a7214c0544031815200c40ad80d100161b6c39086d90e3e014c0d18807029a0d740c3845d095d014e054885300631b7434180650b36037402990b1017200c4324405381da0194054800b0e421c6436c811d0006014c39f947081db01942cd86830db600bc076909d1c2503b606e80650b3602a434190b102c21c8436e80550c91037605486db0e421c6436c871f01ba00bc07681550cb219b404a40ed8e421b7438f841f00aa3acc13540dd81521b7422e816108c20374018811881bb002c38c871f0e420372018c7210dba00c206ecd831b1e1aa404a40d98dba055408c406580ca02a438c90050b9d02a636d86dd01b2395c054802f01ba10ec21c8e510f5a394a06ed275015302a42308e5c8153002c71d80a901b3117436d86d90cda033e36c86db055d033631f8190818f1b6c35e86b90db218c459940bb8db21b742e480bb0296158205dc0d90f12172427e84c921a9021e5108d04807b156c010401d805e1b6c36e871f1d1e10d4739840f0c0e007401e84a68063201c0cd400d8db61b6474c400b8016021c0978031001a1af435c8531046618da043c0310016021c00686b90d820d141d3945a806300c4038c6db0db211aa018c00b049e021c17386d900620edc1a5832f00e237ac6d880bb009200fc05f88670f5209e205dc7210e321c7c09c8bff012901c636c86db001e10fa018c00b0db61c8438c86d90dba1c7c72e8003087e2d942a580490206054c0d7400b810e003436d86bd0db23aec005918b23661de4a6982d728ad002e005800f8dba003a005c00b010e0bfc36d86d90cda10fc72e83590062151c27e8e8f09c21c7c1e64031801a1af435c80ba8017021c00686db0db2018400581d3006201c43368e5d01720d6205dc42f1ba618da05cc6dd015f151c0104071815e021c00581d300c21b642a58359064e01c2057c00d010e018400581d300621b649248e5c80631b6c36c843f006250142a5862b06b201c2005c00b001a) (q (ReplayFast.packedGroup 6 0x28c37c8031016602ec00b80b900a2156c29e811906b201bc6c440bb86d219f4075805914e900c6051801100e200c205cc0111d810186030801680a702e45fa8053085102e65078acf00a6165458140b3802200c60188b2880c32b542a7855b162a2bec0b8403195a6014c010401180c20dbc0188011016602e42c980bb000602fc370851b10bd02ee05f886b0fda30d41bc908b161502e600880310172164c66f40b9800602fc43088310062427c46e851d062502ce00880bf10c2427c439826b00ef01c40104031800602fc430909f0efe01dc018802100e20024a40836d011e2c7203bc01104d600f6112804e802301dc1b780bf10c221042ea8031000646d4112883111ba0f842eb803d005e4874116823b07c6520405c87110ac61dfc84f886b090a0c4c07d8df30042014400480b300220c4c07e80e1273a2a22059c0b31271004601085b50022166419d8b1c80ef0dbc05f886129021dfc84f803100d63b541b780bf10c2427c18980fb0062000c418877f00d602e4388885f2052190403b86f5154e35242c880971a5e014463140b986de02fc430909f062208d43bf803100d6018437340b3839e227a030c031000a0dba01ec53d007a00c4030836f015f02fc43080a98efe427c035406180c20dbc050c3a9017d018629e948100dd00c60188061017e217c43088411062000c05085d51da2489c370868723064cf42cd84630d6e14042b780a681430284a408ac4814f15ec00740a18062018405f877310c1026e0729064812f4e7481981630b36159c878800e812b0bb41ba409382fa0de48e991d506c640cc44380e11caa1e3c3d88ef51c4901de2848f591be60fd420483e126da01dc2f64089801e1624658858729022c0a042c53d002d01d65d887d7167101c62a1854700bb0dac778401d803a2b2c29d801d00e22a8a00ec075003a317c6a2879b02f22ebc00e8c5f06f24e0c59b401d80ba047c00e8d4480bb2ebc6a087d7166d007600e8cd3010a35041b581f702ae30444ae85a706d60164343805d069607dc00e91390112024c0a880a705fa4f4c15683231d524ed2049c4db03ee0dac1b88091078613cc427910b25890226287847880bb1cd40fb836b098609cc1c782e727a60dc426c83c31ce2213c02e86af0b52088a03ad32900ea34aa042c589001d020634383a1253a1f9c3f586b310821d5424440778ba23a6a03accd30b2614ec67d40718b2a33ea028c67f00a101be042949880d70c4418982250265002e00581268087002c02140658016135a02fc00b05b5017600581f880b3002c5e7405580164d8a028c00b11e5012e00583b480770d6447c40398a8e107c00c4027804e0062015c00b1e36090c3358215264d006600b801b003200ac06485f70c6a13a2015c0170032008400580a306d6006c33d84fb03ee2f3c36686c30d961b3c00788551aa20b6c2c381c72272027c04d852b22b23b4c518826d0c75006600b801b0032238c0444019802e006c01580190072028c2ca8021074a282407592bf143d00e600b80190056008400d80f90e02218484f80a301d6165401c8443085500e62218a1c8033005c015801915a2329458e4019802e006c01580a300322fe495f802101d62d3200cc01701f2006c01586e50dfa218484f80a3194a0064434402b8146006c07c92830dfa218484f802b16324a3c00c8b90805703e494186fd10c2427c051801b0b2a286494780f5003303ac01040178146005c00c803b00c200ac60989fb15f633f2015c0610096218484f897b06d600ac4d2802103ee03e401c89f6805701840258861213e25ec015800f0b0e0084030836b0e6a07dc07c825e805701840258861213e25ec0be885f0fa240a43bf8563004216d4028802b17e501463708776807714ec030803b24da018401d800f009621842c2877f1a5a37848b2403b80c2012c430909f06260184025803b10c1012e84b8e008077005c03080fb00321dfc01d836b01f21c0442f804b1762350ca2c816303260672025c0f900c2083c5a984ef181d00ee028803b10be425a01dc9b3041e014200cc541015d005e00c8061002e00bc01d8051212e012c430909f065101466098aa51e1627ea025c061212e219c3aa85910cb2138c9628aa08033005c00c803b8a82005c01040198df201142b04017802e03e400c801d03ee1cd41b4803b01f6067c040813702a20dc448090630b3613e42e7403b81f2474c00c401d801607dc39a83690cfe06e4470808d07462f3c77f938b04921e1a00cc01701f201840178c130dca1bf4430909f0032335484d81b88033018460986e501f21bf443081f706d2137c6fc82e702a20dc41e1401780c203e400b8c13154a1b9483081010966154c4fd40178016005c1b480190cfe2f3c2c5800e803303e41be826a802f03e40308a3f15423854430885f20520d3c005877f0dc20da433f8bcf001e23f474a8385286619bc2b8400f816a00ec028801d00321b8400b800f00760db405180bf10ce1d5443088410efe427c07c83110626023c11280fb18963134025813f185900ee01d801d002e028c027cedf017d00ee00b804f003a00642d292c91735005e00e801700c2006401d80550ffe2af202ac01d002e00640078b2300c202fc430883100063b4403d88348077007400b8e590031005e01d801d003203e470a8861213e) (ReplayFast.packedGroup 6 0x164c04140038006021a00ec0030039029600180a480fb000c03e40c580061a4a02bc00300ad012600180488133000c04c40c3800611fa05fc00315b102f600186108177000c5a340b98006260a059c00305b902be0018896815b000c96f40a380064dca050c00324d5025e00192568127000c496409180063112047c003196d02260018bea810b000c5c240838006337203fc003186d01e6001892880eb000c517407380062ab2038c00318cd01be0018d0480db000c69a406b80062f32034c00317ed01960018b4480c7000c5c9406180062e9a02cc00316d501560018bb880a7000c5de404f8006302a026c00318d5010e0018ce08083000c69c403f8006342201ec00316b100ee0018a588073000c558403380062c32018c003158d00ae0018d4c804f000c576402580062b6a00fc003148900460018b1a8017000c00f800f0022000c00f800f00e2002a00fc003003e2b7403b801f803e01140018ae100062ab400f871100a2165c66e401f80062ee400f801d04722d045b480da803f000c012801f03ee2ee40138371075e2d02013c003004a007c0fb873506d62ee40a882e723162d04117928f0f9611a43aa82a300e6019466e85930de600cc6824025800634d400f80210b0a163c29e8507001e33748f98de90e2201b43f1810d0056374200fc00315ba007c001855315c1007e0018aad0036165c66e853d0082101c428882b0a09006e0018adc802f000c5a040118b162ab2005c5851a69001600193431771000e00580050062000a005c02700070084008800b0df2005c00180a30e6a0dac0fb855b0075000e002801b0cf6005c1fe82bf00e64f14008808309da12a4850800b003e000c05f88610f6a0094173807902a244e42688090804b00e411782a2802f005c00d40118a76007c005800301f2004443080bf0dfa1b941d240118f6a427c0088595172a0bc401b4011a13e10aa005c00b0036001407580a30022007c0118a870b7d002e00d800501d6028c0128011003e008c33d85db01be015419c81d5001616fa01ccbbb04aa2eda00dc005007200f400d40398a8600e201bc22f062e063c151401f800a007c02640278a7a009a00fc543002f151c002867b1d65004629e8007004d001600b801f002200145158003154a4afc5504017802e00442c8803f002e001400180110a7600da01fc53b1a5900de69492bf1741005e0018005002e000c00f800500223a7c2ca8aa1257e28aa00bc011171a33f495f8cf8800b005c00f800500223a7a00bc01f0022005c69f8005800a021200bc003003e00fc2a180ad002e03e400885a503020b9c01b8a530e6a452406592fa806f16941738011003e000c01f854301f200bc05680170b2a162c0078711006e1cd402c805102624524065899527e203a416f40378e221694173818101f238544338755258a217c8148861108200444ff8037250219fc6b38251044a09f438e403f818603e400f80110006253401f8a9706d2010c00b843300c5010e70a885f2052000c2d2801105ee349c173886110821bd42c58597001e331c01087110cfe359c284827d0085007e029801f009e03e470a88610efe427c940806b1069014e001801f009e01c407c8e1510be40a4433875510c2427c192832b00224a3c5d6404f803e00440388d2d0022350c2da804f017e218484f877f00ea01ac925404f802203e40018c1300fe50c4430909f0efe01ac00f80f90779007e37c802d003e02bc051401f814602fc4338755002203e4001801f19aa318407880f7005e34b42a78bf0803f000c00f80a3017e21ac3f68464803f1b8405180bf10ce1d54430909f002203e40018c5d18620bdc3a8877518b63144017855b13821ddc00f8313187e03ec147403f802234a40c08c50803f004400780bf10be40a4430877f0b120224618809719a90066002802c800700642da8021003e004459c803f0022007c46680190df2425c430909f06220c4c11280fb009e000c2a080050a0e1bdc0b88ac11cce2ba40e983f523e64db42c2800f1d362cd42e88380809f007c042403f8032007c00881b0803f00fc00f8027006302fc430909f06220894018403f8a7a007e0918019809e007c00c80bf10c2427c0298061142a0c4c080831100d200fa030c53b00a7014c050801880a7007c010854700dd013e00f801900222ca450b80bf10c2427c00893cd0a762c5200fc019017e21843bf909f0006004437c801f009e2ba4016836d011e2ce2027c011003e014c00c800306d61cd40fb8b3922922cd200fc053003202fc430909f003e0dac027800f0e2219540ca404f83ee1cd41b580030b0e013c8a4853b1639013e29d8b18803f007c011804e803f007c027c01b044a013c00c401f803202fc430909f10e6006405f809302fa21ac3f688670eaa218484f800300c22bbc46d902321824b749538313012a007c25c80c5034e034ca55406180a61b84030801f022a1ddc2a3898880c3006405f886b0fda217c81488610efe427c0018060812702fc43587ed10be40a4430877f213e000c55a8ac900c3024c188405380222ca400c80bf10c2427c1888225004200c600f801a8033028c0188019160a2afc5698b31070a4b4c3ee93951659006605980610032014c29e80b8803300bc00c865906f902e6850855b256603e4037906080c3004437c80608063))) (q (ReplayFast.packedGroup 5 0x11e374836d05260c4c8ef87c5213e073481487d1227a1f9c0ab934f01390116911800a80671ba43f29029005f380c00540118022164c019402d80fe1dfc3f38041110d00ae2ea802b0d5646bc427848d268d00ae2498274803719f4368802b03b2375a007c00f006d00662c9807e802b14fc023853d087e14fc00c8047048a14fc00a8019808a000200ac53f0a7a005400c8047009600bc00e8507005a0f8429180fb00364d22017c02f00c1012e2a9866d009d00b601780568037175400540158a7e000402d80550a7e011c29e80190a0e01142a0802d00ba014400d84a50932017c8dc8789016e2404053828d013e33dc02583bb0b0a0054030405f86d60cca028c05d0a82141c8f9805080bb128c21090a2805b14fc02380450059016e04580558a8214fc00c835900aa405202bc1ad00c1015629f8cef008f011c2a085071e2a148a028c53d04cd006629f85410a7a016c00c8507081a36ec00040198a7e0064000853d0a820172007d2cd001d013e1ac807c808301fc17a80328077018c1178010805f138c01740398cba00ba007c57d001d00de2c0800e8057145c007401b83ee017a006c59d0199001e1bc817a8003006c062800b000e00e400e80b900024284017865d001a02f4388802b006e0144020859500760bd41bc83308083024417a80ad066100de01c801d01720004850802f0cba0034020859500c60bc4977884f0f6a427c01b4041814a01d201cc00b007208c402080750b2a018a020c5e70172001c05e871100a2013c33f800b005619443438041261613b436f884e809f00ec2ca8116808300ac00586870ca202e400380bd0e2201442ea802f0082118c33988b310820fa4427930b012101060038d69017900e62f380bd0e2200ac05c80070ca21a1c76893151062213c97780390b2a00ec02880748073018c0288116805700fc2ca8038801b015c2ca800280030104015866b005e003400040418056156c003402b800e150c00d802f001a19ac0578699023202cc7ab401b8a76001e01080970a7a00bc02080070c7a377400640078082008404b853d014214246f480fb080e001c41c8316800f010405080970042002c01586870a7a14242b1802f1bd203ec027801b000e02fc3e5875525de030a027c6870dd20c4c3e587c50eaa40a43e88173258a1ab43958729214e138c27282c107160302020c01d0042030c29e802f0cae4c1c005402b8082164401c401b8036013a00fc64f005d006e2c8801e802f010c2c9803e8017005c0058045002e01cc2c8853b00d9005e00d806f00170154005807100560de400580712706005a037c06f0056002c038837902f2) (q (ReplayFast.packedGroup 4 0x1dc0008003002e002c003800500061a1c004801d0baa003400780850b0e0de41b68453050a00842c6801110c6477c0b180fb02063734024401186f201e42ea8687039a0f0c3f38877110e1cbc17c81a90182150c25b84bd003e46ba007c593001b002400e86870006023c010802b0a86007a004c0070006002404780ad01020bd400840098d0e001c00280030b26024c042802d0b0e4e741bc8163001218f40208330801319f400d800f23a200da002c005000f00240018018800b000c1bc93830021000e001800b000a0db433f8023011a007401080130212001c11280290f0e013403d863d0019001e9808e4111b2007a002c00b0176001c01280590132001419880210a8600e2012c7d70015001e0138065000e00c2001c025007e002403486e9005e0db4005800302ae0734775402f80c600ec0874025816200bc021817d006600f49c18024806702c4021803300a6028c46240338b0e011401982f305ea4e14023800b000a00d409281c10136019a023c587047a1a3443b887900ce427c3ea83130f163762021c04d00b205ec005402f8162010c035804d00321ba40548877005d010e05880430b2605e4044404386da046c01085930086011c07d810301fe01240f88dcd0786058c3e987e710ee1f640338dd9012a457417c868f0155) (ReplayFast.packedGroup 0 0x5a80150002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36004 : (runProg 6 (evenMask 217) (s36004,get4 s36004 0) p36004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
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
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h46 h56 h64 h68 h84 h90 h93 h107 h108 h117 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have good : Claims4 f s36004 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R Z7692 u28 28),(R u1 Z3 1)⟩,⟨Z807,(R Z4899 u117 117),Z807,Z807⟩,⟨Z1752,(R Z5484 u117 117),Z1752,Z1752⟩,⟨Z2608,Z6382,Z2608,Z2608⟩⟩,⟨⟨Z287,Z3975,Z287,Z287⟩,⟨Z1030,Z5015,Z1030,Z1030⟩,⟨(R Z1922 u117 117),(R Z5668 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6652,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4355 u117 117),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R Z1229 u84 84),(R (R Z5137 u84 84) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2083,Z5781,Z2083,Z2083⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6996 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z654,Z4749,Z654,Z654⟩,⟨Z1563,Z5263,Z1563,Z1563⟩,⟨(R Z2346 u110 110),Z6124,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3428,Z7271,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3752,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z4925,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u43 43),Z5588,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2646,Z6444,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z316 7),Z4084,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5043 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1960,(R Z5698 u117 117),Z1960,Z1960⟩,⟨(R (R Z2877 u117 117) u127 127),Z6887,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z493,Z4524,Z493,Z493⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5166 u84 84),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R u108 Z2177 108),(R Z5833 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3206 126),Z7063,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z705,Z4774,Z705,Z705⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5292,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),Z6188,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3501,(R Z7401 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3803,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,Z4961,Z909,Z909⟩,⟨Z1847,Z5612,Z1847,Z1847⟩,⟨Z2668,Z6508,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z338 7),(R Z4145 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),(R Z5067 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),(R Z5728 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),Z6915,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4624,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1389,(R (R Z5188 u84 84) u117 117),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5858 u117 117),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3321,(R Z7128 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z745 71),Z4832,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1654,Z5432,Z1654,Z1654⟩,⟨(R u108 Z2485 108),(R Z6256 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3547,Z7469,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z194,Z3859,Z194,Z194⟩,⟨Z958,Z4994,Z958,Z958⟩,⟨(R u108 (R u68 Z1864 68) 108),(R Z5642 u127 127),(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨Z2694,(R Z6566 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u1 Z392 1),Z4216,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R Z5116 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2044 56),(R Z5752 u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3019 57),Z6957,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u108 (R u68 Z592 68) 108),Z4704,(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5237,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u108 Z2294 108),Z6060,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3375,Z7200,Z3375,Z3375⟩⟩,⟨⟨Z782,Z4863,Z782,Z782⟩,⟨Z1712,Z5454,Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z6320,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,(R Z7568 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3665,(R Z7740 u28 28),(R u1 Z14 1)⟩,⟨Z811,(R Z4906 u84 84),Z811,Z811⟩,⟨Z1756,(R Z5490 u117 117),Z1756,Z1756⟩,⟨Z2613,Z6400,Z2613,Z2613⟩⟩,⟨⟨Z291,(R Z4035 u117 117),Z291,Z291⟩,⟨Z1046,(R Z5020 u127 127),Z1046,Z1046⟩,⟨(R u46 Z1926 46),Z5681,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u56 Z2828 56),Z6668,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z467,Z4429,Z467,Z467⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5142 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2115 121),(R Z5788 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3115,Z7017,Z3115,Z3115⟩⟩,⟨⟨(R u46 Z661 46),(R Z4755 u84 84),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1571,Z5269,Z1571,Z1571⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6132 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3443,Z7290,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z35,Z3757,Z35,Z35⟩,⟨Z868,Z4930,Z868,Z868⟩,⟨Z1797,(R Z5597 u127 127),Z1797,Z1797⟩,⟨Z2655,Z6460,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z321 71),(R Z4107 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,Z5049,Z1108,Z1108⟩,⟨(R Z1972 u110 110),(R (R Z5704 u117 117) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u56 Z2897 56),(R Z6891 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R Z518 u43 43),Z4545,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1372,(R Z5172 u84 84),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5839 u117 117),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7074,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4780 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1638,(R Z5297 u127 127),Z1638,Z1638⟩,⟨Z2429,Z6208,Z2429,Z2429⟩,⟨Z3512,Z7433,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4979,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u68 Z1851 68),Z5625,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2674,Z6526,Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4152 u84 84),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5072 u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),Z5733,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),Z6920,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z578,Z4644,Z578,Z578⟩,⟨Z1393,Z5210,Z1393,Z1393⟩,⟨(R u108 (R u107 Z2276 107) 108),(R (R Z5865 u117 117) u127 127),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3325,Z7143,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z751 71),Z4838,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1658,Z5437,Z1658,Z1658⟩,⟨(R u108 Z2498 108),Z6272,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3566,Z7486,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3863,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z967 u67 67) u84 84),Z5000,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1879,(R (R Z5649 u117 117) u127 127),Z1879,Z1879⟩,⟨(R (R Z2715 u84 84) u120 120),Z6580,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4240 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1184,(R Z5121 u84 84),Z1184,Z1184⟩,⟨Z2057,(R Z5764 u117 117),Z2057,Z2057⟩,⟨(R u57 Z3031 57),Z6971,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u29 Z615 29),(R (R Z4720 u117 117) u127 127),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u126 Z1541 126),(R Z5243 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2300 46),Z6076,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3382,(R Z7217 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z788,Z4876,Z788,Z788⟩,⟨Z1726,(R Z5460 u117 117),Z1726,Z1726⟩,⟨Z2570,Z6340,Z2570,Z2570⟩,⟨Z3616,(R Z7590 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R Z7753 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R Z4911 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,Z5497,Z1760,Z1760⟩,⟨Z2632,(R Z6412 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z295,(R Z4052 u84 84),Z295,Z295⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5032 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u46 Z1933 46),Z5687,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u56 Z2834 56),Z6684,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z479,Z4463,Z479,Z479⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5149 u84 84),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5821,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7034,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z679,(R Z4761 u84 84),Z679,Z679⟩,⟨(R Z1600 u93 93),(R Z5273 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6160,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3469,Z7298,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z877,(R Z4936 u127 127),Z877,Z877⟩,⟨(R Z1814 u67 67),Z5602,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2660,Z6476,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z326 71),(R Z4119 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1124,(R Z5056 u127 127),Z1124,Z1124⟩,⟨Z1977,Z5711,Z1977,Z1977⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z6895,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),Z4564,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1376,(R (R Z5177 u84 84) u127 127),Z1376,Z1376⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5845,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3302 126),Z7080,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4801,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1643,(R Z5302 u127 127),Z1643,Z1643⟩,⟨(R u107 Z2440 107),Z6226,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3524,(R Z7444 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3828,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z924,Z4984,Z924,Z924⟩,⟨(R u108 Z1855 108),Z5632,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u56 Z2679 56),(R Z6538 u28 28),(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4173 u84 84) u117 117),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u71 Z1158 71),(R Z5092 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),(R Z5739 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z6934,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u108 Z582 108),Z4656,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1439,Z5215,Z1439,Z1439⟩,⟨(R u108 Z2280 108),Z6032,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3331,Z7158,Z3331,Z3331⟩⟩,⟨⟨Z765,(R Z4845 u117 117),Z765,Z765⟩,⟨(R u1 Z1672 1),Z5443,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6292,Z2507,Z2507⟩,⟨Z3572,Z7503,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3875,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z974,Z5005,Z974,Z974⟩,⟨Z1895,Z5656,Z1895,Z1895⟩,⟨Z2735,Z6600,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z427 65),Z4328,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u56 Z1195 56),(R Z5127 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2071,Z5769,Z2071,Z2071⟩,⟨(R u121 Z3048 121),Z6981,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z632,Z4738,Z632,Z632⟩,⟨Z1553,Z5252,Z1553,Z1553⟩,⟨Z2308,Z6094,Z2308,Z2308⟩,⟨Z3388,Z7243,Z3388,Z3388⟩⟩,⟨⟨Z797,Z4883,Z797,Z797⟩,⟨Z1740,Z5466,Z1740,Z1740⟩,⟨(R (R Z2585 u54 54) u58 58),Z6356,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3632,(R Z7595 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R Z7768 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R (R Z4917 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z5502 u127 127),Z1765,Z1765⟩,⟨Z2642,Z6428,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z305 7),Z4071,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,Z5037,Z1082,Z1082⟩,⟨Z1951,Z5693,Z1951,Z1951⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6712,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z489 u90 90),Z4496,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1341,(R (R Z5153 u84 84) u117 117),Z1341,Z1341⟩,⟨Z2136,(R Z5827 u127 127),Z2136,Z2136⟩,⟨(R u126 Z3200 126),Z7055,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z701 u110 110),(R Z4766 u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1604 u127 127),Z5286,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u46 Z2370 46),Z6172,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3475,Z7309,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3784,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u26 Z882 26),Z4956,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1824,(R Z5607 u127 127),Z1824,Z1824⟩,⟨Z2664,Z6492,Z2664,Z2664⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4124 u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1128,(R Z5062 u84 84),Z1128,Z1128⟩,⟨(R u7 Z1987 7),(R Z5716 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2949 121),Z6900,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z547,(R Z4585 u127 127),Z547,Z547⟩,⟨Z1384,(R (R Z5182 u84 84) u127 127),Z1384,Z1384⟩,⟨(R u107 Z2241 107),(R Z5852 u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3317,Z7107,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z736 71),Z4826,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1650,(R Z5308 u117 117),Z1650,Z1650⟩,⟨(R u46 Z2458 46),Z6240,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3531,Z7454,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3833,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z940,Z4989,Z940,Z940⟩,⟨(R u68 Z1860 68),(R Z5637 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u56 Z2683 56),(R Z6552 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4184 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R (R Z5098 u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z5745,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6944,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4671 u127 127),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5220,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 Z2284 108),Z6046,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3339,Z7173,Z3339,Z3339⟩⟩,⟨⟨Z775,Z4857,Z775,Z775⟩,⟨(R u65 Z1695 65),Z5448,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z6308,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,Z7520,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z269,Z3883,Z269,Z269⟩,⟨(R (R Z995 u4 4) u28 28),Z5010,(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z1908,(R Z5662 u127 127),Z1908,Z1908⟩,⟨(R (R Z2744 u54 54) u61 61),Z6636,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z436,Z4343,Z436,Z436⟩,⟨(R u56 Z1202 56),(R Z5132 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2079 u120 120),(R Z5775 u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3071,Z6991,Z3071,Z3071⟩⟩,⟨⟨(R Z650 u93 93),Z4744,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u29 Z1557 29),Z5258,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2339,Z6112,Z2339,Z2339⟩,⟨Z3422,(R Z7250 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z803,Z4892,Z803,Z803⟩,⟨Z1746,(R Z5472 u127 127),Z1746,Z1746⟩,⟨Z2596,Z6368,Z2596,Z2596⟩,⟨Z3644,Z7641,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3656,(R Z7695 u28 28),(R u1 Z11 1)⟩,⟨Z808,(R (R Z4900 u117 117) u127 127),Z808,Z808⟩,⟨Z1753,Z5486,Z1753,Z1753⟩,⟨Z2610,Z6384,Z2610,Z2610⟩⟩,⟨⟨Z288,Z4001,Z288,Z288⟩,⟨(R u29 Z1032 29),Z5016,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R Z1923 u117 117),Z5670,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2825,Z6656,Z2825,Z2825⟩⟩,⟨⟨(R u26 Z456 26),(R Z4356 u117 117),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5138 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),(R Z5782 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3102,(R Z6999 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u46 Z656 46),(R Z4750 u127 127),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u29 Z1564 29),(R Z5264 u117 117),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2347,Z6126,Z2347,Z2347⟩,⟨Z3430,Z7281,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3753,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,Z4926,Z859,Z859⟩,⟨(R Z1791 u43 43),Z5592,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2647,Z6448,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z317 7),Z4092,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5045,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1962,Z5700,Z1962,Z1962⟩,⟨(R u56 Z2884 56),Z6888,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z514,Z4525,Z514,Z514⟩,⟨Z1368,(R (R Z5168 u84 84) u117 117),Z1368,Z1368⟩,⟨(R Z2187 u110 110),(R (R Z5834 u117 117) u127 127),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3208 126),Z7070,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4777,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5293,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2425,Z6192,Z2425,Z2425⟩,⟨Z3503,Z7409,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3805,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4962 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u68 Z1848 68),(R Z5613 u117 117),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 Z2671 56),Z6512,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4147 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R Z5068 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z5730,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2954 121),Z6916,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z575,Z4632,Z575,Z575⟩,⟨Z1390,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1390,Z1390⟩,⟨(R u108 (R u107 Z2273 107) 108),(R (R Z5859 u117 117) u127 127),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3322,(R Z7129 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z746 71),(R Z4834 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1655,Z5433,Z1655,Z1655⟩,⟨(R u108 Z2487 108),Z6260,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3548,Z7473,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3860,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z961,Z4995,Z961,Z961⟩,⟨Z1871,(R Z5643 u117 117),Z1871,Z1871⟩,⟨Z2695,(R Z6568 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z396 1),Z4221,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1175 71),(R Z5117 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2047 56),Z5761,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z3020 57),Z6959,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,(R Z4715 u117 117),Z599,Z599⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5239,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2295,(R Z6062 u28 28),Z2295,Z2295⟩,⟨Z3376,Z7203,Z3376,Z3376⟩⟩,⟨⟨Z783,(R Z4864 u117 117),Z783,Z783⟩,⟨Z1715,Z5456,Z1715,Z1715⟩,⟨(R u121 Z2548 121),Z6324,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,(R Z7578 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3666,(R Z7742 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z4908 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z5492,Z1757,Z1757⟩,⟨Z2619,Z6404,Z2619,Z2619⟩⟩,⟨⟨Z292,(R Z4036 u117 117),Z292,Z292⟩,⟨(R Z1072 u117 117),Z5029,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1928,(R Z5683 u117 117),Z1928,Z1928⟩,⟨(R u56 Z2829 56),Z6672,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z470,Z4431,Z470,Z470⟩,⟨(R u121 Z1276 121),(R (R Z5144 u84 84) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),Z5817,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u108 Z3116 108),Z7021,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z663,(R Z4757 u84 84),Z663,Z663⟩,⟨Z1572,Z5270,Z1572,Z1572⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6136,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3445,Z7294,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z869 26),Z4931,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u107 Z1799 107),Z5598,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2657,Z6464,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z322 71),(R Z4108 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1114,(R Z5050 u127 127),Z1114,Z1114⟩,⟨(R Z1974 u110 110),(R Z5707 u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6892,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4547,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1373,(R Z5173 u84 84),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5841,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7075,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4782,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1639,Z5298,Z1639,Z1639⟩,⟨Z2431,Z6212,Z2431,Z2431⟩,⟨Z3519,(R Z7434 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z915 u90 90),Z4980,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u108 Z1852 108),Z5626,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2675,Z6532,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z362 71),(R Z4160 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R Z5089 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),(R Z5734 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2958 121),(R Z6922 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4648 u127 127),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1426,Z5211,Z1426,Z1426⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z5868 u127 127),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3326,Z7145,Z3326,Z3326⟩⟩,⟨⟨Z754,Z4842,Z754,Z754⟩,⟨(R u1 Z1663 1),(R Z5439 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2499 108),Z6276,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3568,Z7489,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3864,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5001 u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1885,(R Z5652 u127 127),Z1885,Z1885⟩,⟨(R (R Z2717 u84 84) u120 120),Z6584,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4247,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u56 Z1189 56),(R (R Z5123 u84 84) u117 117),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2058,Z5766,Z2058,Z2058⟩,⟨(R u57 Z3033 57),(R Z6972 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z621,(R Z4731 u127 127),Z621,Z621⟩,⟨(R u126 Z1542 126),Z5245,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u46 Z2302 46),Z6080,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3384,Z7227,Z3384,Z3384⟩⟩,⟨⟨Z790,Z4877,Z790,Z790⟩,⟨Z1729,Z5462,Z1729,Z1729⟩,⟨Z2576,Z6342,Z2576,Z2576⟩,⟨Z3617,(R Z7591 u28 28),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R Z7757 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R Z4913 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,(R Z5498 u127 127),Z1761,Z1761⟩,⟨Z2634,Z6416,Z2634,Z2634⟩⟩,⟨⟨Z296,Z4056,Z296,Z296⟩,⟨Z1076,Z5034,Z1076,Z1076⟩,⟨(R u46 Z1935 46),(R Z5689 u117 117),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2836,Z6688,Z2836,Z2836⟩⟩,⟨⟨Z481,Z4464,Z481,Z481⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5150 u84 84),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5822 u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3195 126),Z7037,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z680,(R Z4762 u84 84),Z680,Z680⟩,⟨(R (R Z1601 u93 93) u127 127),Z5275,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6162,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3470,Z7302,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z878 26),Z4953,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1818,Z5603,Z1818,Z1818⟩,⟨Z2661,Z6484,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z330 71),(R Z4120 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1125,(R Z5058 u84 84),Z1125,Z1125⟩,⟨(R u7 Z1981 7),Z5712,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z6896,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4576 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1378,(R Z5178 u84 84),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5846 u127 127),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3303 126),(R Z7085 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4807,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1644,(R Z5303 u117 117),Z1644,Z1644⟩,⟨(R Z2451 u127 127),Z6228,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3527,(R Z7445 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3829,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z926,Z4985,Z926,Z926⟩,⟨(R u68 Z1857 68),Z5633,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2680,(R Z6542 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4175 u84 84) u117 117),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u71 Z1161 71),(R Z5095 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),Z5741,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z6935,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4659 u117 117),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5216,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u108 Z2281 108),Z6036,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3333,Z7166,Z3333,Z3333⟩⟩,⟨⟨Z770,Z4847,Z770,Z770⟩,⟨(R u65 Z1689 65),Z5444,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z6296,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,Z7510,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z247,Z3880,Z247,Z247⟩,⟨Z977,Z5006,Z977,Z977⟩,⟨Z1897,Z5657,Z1897,Z1897⟩,⟨(R (R Z2740 u54 54) u61 61),Z6622,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4332,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u56 Z1197 56),(R Z5128 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2074,(R Z5770 u117 117),Z2074,Z2074⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6982 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4739,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u29 Z1554 29),(R Z5254 u117 117),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2310,Z6100,Z2310,Z2310⟩,⟨Z3390,Z7247,Z3390,Z3390⟩⟩,⟨⟨Z798,Z4887,Z798,Z798⟩,⟨Z1741,Z5467,Z1741,Z1741⟩,⟨(R (R Z2586 u54 54) u58 58),Z6360,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3633,(R Z7596 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,Z7802,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z4919 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u43 43),(R Z5504 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2643,Z6432,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z308 7),Z4073,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1088,(R Z5038 u117 117),Z1088,Z1088⟩,⟨Z1954,(R Z5694 u117 117),Z1954,Z1954⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6884,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z490 u90 90),Z4508,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1358,(R Z5155 u84 84),Z1358,Z1358⟩,⟨(R u46 Z2141 46),(R Z5828 u117 117),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 Z3201 126),Z7056,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4767 u84 84) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5288 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2401,Z6176,Z2401,Z2401⟩,⟨Z3491,(R Z7322 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3787,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u26 Z884 26),Z4958,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1830,Z5609,Z1830,Z1830⟩,⟨Z2665,(R Z6494 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z334,(R Z4132 u84 84),Z334,Z334⟩,⟨Z1129,(R Z5063 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1990 7),Z5725,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2950 121),Z6901,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R Z4587 u127 127),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨Z1386,(R (R Z5183 u84 84) u117 117),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5853 u117 117),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3318,Z7117,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z739 71),Z4827,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1651,(R (R Z5309 u117 117) u127 127),Z1651,Z1651⟩,⟨Z2463,Z6244,Z2463,Z2463⟩,⟨Z3534,Z7456,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),Z3835,(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,⟨Z942,(R Z4990 u127 127),Z942,Z942⟩,⟨(R u108 Z1861 108),Z5638,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u56 Z2684 56),(R Z6560 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4185 u84 84) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R Z5100 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,(R Z5746 u127 127),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6945,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u68 Z589 68),Z4687,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1445 u84 84),(R Z5221 u127 127),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u108 Z2286 108),Z6048,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3341,Z7174,Z3341,Z3341⟩⟩,⟨⟨Z777,(R Z4858 u127 127),Z777,Z777⟩,⟨(R u65 Z1698 65),(R Z5450 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),(R Z6310 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,(R Z7529 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z270,Z3884,Z270,Z270⟩,⟨(R (R Z996 u4 4) u28 28),(R Z5011 u127 127),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1919,Z5664,Z1919,Z1919⟩,⟨(R u126 Z2815 126),Z6644,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z440,Z4344,Z440,Z440⟩,⟨Z1203,(R Z5133 u84 84),Z1203,Z1203⟩,⟨(R Z2080 u120 120),Z5777,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6993 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z651 u93 93),Z4745,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1558,Z5260,Z1558,Z1558⟩,⟨(R Z2342 u110 110),Z6114,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3424,(R Z7252 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z804,(R Z4893 u127 127),Z804,Z804⟩,⟨Z1749,Z5481,Z1749,Z1749⟩,⟨Z2602,Z6370,Z2602,Z2602⟩,⟨Z3645,(R Z7646 u28 28),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3661,(R Z7734 u28 28),(R u1 Z12 1)⟩,⟨Z809,(R Z4903 u127 127),Z809,Z809⟩,⟨Z1754,(R Z5487 u127 127),Z1754,Z1754⟩,⟨Z2611,Z6392,Z2611,Z2611⟩⟩,⟨⟨Z289,Z4003,Z289,Z289⟩,⟨(R u29 Z1038 29),(R Z5017 u117 117),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1924,(R Z5671 u127 127),Z1924,Z1924⟩,⟨(R u56 Z2826 56),Z6664,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u26 Z459 26),Z4364,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5140 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2105 u43 43),(R Z5784 u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u108 Z3103 108),(R Z7000 u28 28),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z657,(R Z4751 u84 84),Z657,Z657⟩,⟨(R u29 Z1566 29),Z5266,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6128,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3437,Z7285,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,Z4927,Z864,Z864⟩,⟨Z1794,(R Z5594 u117 117),Z1794,Z1794⟩,⟨Z2649,Z6452,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z318 71),Z4100,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,(R Z5046 u127 127),Z1103,Z1103⟩,⟨Z1963,(R Z5701 u127 127),Z1963,Z1963⟩,⟨(R u56 Z2885 56),Z6889,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R Z515 u43 43),Z4527,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1369,(R Z5170 u84 84),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5837 u127 127),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7072 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4778,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5294 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2427 u43 43),(R Z6196 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3505,(R Z7413 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3806,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4964,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u108 Z1849 108),Z5615,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u56 Z2672 56),Z6516,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4148 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),(R (R Z5069 u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R Z5731 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),Z6918,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4636 u117 117),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1391,(R (R Z5192 u84 84) u127 127),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5862 u127 127),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3323,(R Z7132 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z748 71),Z4836,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1656,Z5435,Z1656,Z1656⟩,⟨Z2489,Z6264,Z2489,Z2489⟩,⟨Z3563,Z7481,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3861,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z964 u67 67) u84 84),Z4996,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1873,Z5645,Z1873,Z1873⟩,⟨Z2706,Z6572,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z398 1),Z4224,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1177,(R Z5119 u84 84),Z1177,Z1177⟩,⟨(R u56 Z2049 56),Z5762,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u57 Z3022 57),(R Z6961 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u29 Z602 29),(R Z4716 u117 117),(R u29 Z602 29),(R u29 Z602 29)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5240,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u46 Z2297 46),(R Z6064 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3378,(R Z7205 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z785,Z4866,Z785,Z785⟩,⟨Z1723,Z5457,Z1723,Z1723⟩,⟨(R Z2556 u117 117),Z6328,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3614,(R Z7588 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R Z7746 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R Z4909 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R Z5493 u127 127),Z1758,Z1758⟩,⟨Z2620,Z6408,Z2620,Z2620⟩⟩,⟨⟨Z293,Z4041,Z293,Z293⟩,⟨(R (R Z1073 u93 93) u117 117),Z5030,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u46 Z1929 46),Z5685,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u56 Z2830 56),Z6680,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z473,Z4432,Z473,Z473⟩,⟨(R u121 Z1277 121),(R Z5146 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),Z5818,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u108 Z3117 108),Z7029,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4758 u84 84),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1584,Z5271,Z1584,Z1584⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6148,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3446,Z7295,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z873 26),(R Z4933 u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u107 Z1805 107),Z5600,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2658,Z6468,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z324 71),Z4115,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1118,(R Z5052 u117 117),Z1118,Z1118⟩,⟨(R Z1975 u110 110),Z5709,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6893,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨Z522,Z4548,Z522,Z522⟩,⟨Z1374,(R (R Z5174 u84 84) u117 117),Z1374,Z1374⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5842 u127 127),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7076,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4783 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1640,(R Z5299 u117 117),Z1640,Z1640⟩,⟨(R u107 Z2434 107),Z6216,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3521,Z7436,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3826,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),Z4981,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z5628 u117 117),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u56 Z2677 56),(R Z6534 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4168 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z5090 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),Z5736,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2959 121),Z6923,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4649,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1427,Z5212,Z1427,Z1427⟩,⟨(R u108 (R u107 Z2278 107) 108),(R (R Z5871 u117 117) u127 127),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3327,Z7153,Z3327,Z3327⟩⟩,⟨⟨Z758,Z4843,Z758,Z758⟩,⟨(R u1 Z1666 1),Z5441,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2500,Z6284,Z2500,Z2500⟩,⟨Z3569,(R Z7491 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3866,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z969 u67 67),Z5002,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1893,Z5653,Z1893,Z1893⟩,⟨(R (R Z2718 u84 84) u120 120),Z6592,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4248,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u56 Z1191 56),(R Z5125 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2067,(R Z5767 u127 127),Z2067,Z2067⟩,⟨(R u121 Z3046 121),Z6973,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z626,(R Z4732 u127 127),Z626,Z626⟩,⟨(R u126 Z1546 126),(R Z5246 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u46 Z2304 46),Z6084,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3385,Z7237,Z3385,Z3385⟩⟩,⟨⟨Z795,Z4881,Z795,Z795⟩,⟨Z1735,(R Z5463 u127 127),Z1735,Z1735⟩,⟨(R (R Z2581 u54 54) u58 58),Z6348,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3619,(R Z7592 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,(R Z7761 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R Z4914 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,(R Z5499 u117 117),Z1762,Z1762⟩,⟨Z2635,Z6420,Z2635,Z2635⟩⟩,⟨⟨Z298,Z4064,Z298,Z298⟩,⟨Z1077,(R Z5035 u127 127),Z1077,Z1077⟩,⟨Z1937,Z5691,Z1937,Z1937⟩,⟨Z2839,Z6708,Z2839,Z2839⟩⟩,⟨⟨Z484,(R Z4465 u127 127),Z484,Z484⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5151 u84 84),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u121 Z2126 121),(R Z5824 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3197 126),Z7042,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z683,(R Z4763 u84 84),Z683,Z683⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5276 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6164,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3471,Z7307,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z879 26),Z4954,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1819,(R Z5604 u117 117),Z1819,Z1819⟩,⟨Z2662,Z6486,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z331 71),(R Z4121 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1126,(R Z5060 u84 84),Z1126,Z1126⟩,⟨(R u7 Z1984 7),(R Z5713 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),Z6898,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z540 u67 67),Z4583,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1379,(R (R Z5179 u84 84) u117 117),Z1379,Z1379⟩,⟨(R u107 Z2230 107),(R Z5848 u117 117),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3306 126),Z7093,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4809 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1646,Z5305,Z1646,Z1646⟩,⟨Z2454,Z6232,Z2454,Z2454⟩,⟨Z3528,(R Z7451 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),Z3830,(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨Z935,Z4986,Z935,Z935⟩,⟨(R u108 Z1858 108),(R Z5634 u117 117),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2681,(R Z6548 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z4176 u84 84) u117 117),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u71 Z1163 71),(R Z5096 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),(R Z5742 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),Z6937,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4667,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5217,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 Z2282 108),Z6040,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3335,Z7170,Z3335,Z3335⟩⟩,⟨⟨Z771,(R Z4848 u127 127),Z771,Z771⟩,⟨(R u65 Z1692 65),Z5446,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6300,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,(R Z7512 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z267,Z3881,Z267,Z267⟩,⟨Z983,Z5007,Z983,Z983⟩,⟨Z1899,(R Z5659 u117 117),Z1899,Z1899⟩,⟨(R (R Z2741 u54 54) u61 61),Z6628,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4340,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u56 Z1200 56),(R Z5130 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2077 u120 120),Z5772,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3059 121),Z6984,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z647,Z4741,Z647,Z647⟩,⟨(R u29 Z1555 29),Z5256,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2321 u61 61),Z6104,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3412,(R Z7248 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z799,(R Z4888 u127 127),Z799,Z799⟩,⟨Z1743,(R Z5469 u117 117),Z1743,Z1743⟩,⟨Z2589,(R Z6362 u28 28),Z2589,Z2589⟩,⟨Z3635,(R Z7633 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3749,Z7848,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R (R Z4920 u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R (R Z5505 u117 117) u127 127),Z1788,Z1788⟩,⟨Z2644,Z6440,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z312 7),Z4080,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5040,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1956,Z5696,Z1956,Z1956⟩,⟨(R (R Z2874 u117 117) u120 120),Z6885,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4509 u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1363 u25 25) u28 28),(R (R Z5156 u84 84) u127 127),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u46 Z2154 46),Z5830,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3203 126),(R Z7058 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z703 u110 110),Z4771,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1606,Z5290,Z1606,Z1606⟩,⟨Z2404,Z6180,Z2404,Z2404⟩,⟨Z3498,(R Z7333 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3789,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z887,Z4959,Z887,Z887⟩,⟨(R (R Z1844 u4 4) u44 44),Z5610,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2666,(R Z6496 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z336 7),(R Z4143 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5065 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z5726,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),Z6905,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z4588 u127 127),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1387,(R Z5185 u84 84),Z1387,Z1387⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5855,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3319,Z7120,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z740 71),Z4828,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1652,(R Z5312 u127 127),Z1652,Z1652⟩,⟨(R u46 Z2469 46),Z6248,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3545,Z7465,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u84 84),Z3854,(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R u68 (R Z192 u67 67) 68) u84 84)⟩,⟨Z943,Z4991,Z943,Z943⟩,⟨(R u108 (R u68 Z1862 68) 108),(R Z5639 u117 117),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R u56 Z2685 56),(R Z6562 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨Z387,(R (R Z4188 u84 84) u127 127),Z387,Z387⟩,⟨(R u71 Z1171 71),(R (R Z5101 u84 84) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2036 56),(R Z5748 u117 117),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6949 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u108 (R u68 Z590 68) 108),Z4688,(R u108 (R u68 Z590 68) 108),(R u108 (R u68 Z590 68) 108)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5235,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u108 Z2287 108),Z6052,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3372,Z7186,Z3372,Z3372⟩⟩,⟨⟨Z779,Z4860,Z779,Z779⟩,⟨(R u65 Z1704 65),Z5452,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),(R Z6312 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,Z7555,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z271,Z3886,Z271,Z271⟩,⟨Z1023,Z5013,Z1023,Z1023⟩,⟨(R Z1920 u117 117),Z5665,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2816 126),Z6646,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u26 Z446 26),Z4352,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1210,(R (R Z5134 u84 84) u117 117),Z1210,Z1210⟩,⟨(R Z2081 u120 120),(R Z5778 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6994 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z652,Z4746,Z652,Z652⟩,⟨Z1559,Z5261,Z1559,Z1559⟩,⟨(R Z2344 u110 110),Z6116,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3425,(R Z7255 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z805,Z4896,Z805,Z805⟩,⟨Z1750,Z5482,Z1750,Z1750⟩,⟨Z2605,Z6372,Z2605,Z2605⟩,⟨Z3647,(R Z7650 u28 28),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3663,(R Z7739 u28 28),(R u1 Z13 1)⟩,⟨Z810,(R Z4904 u84 84),Z810,Z810⟩,⟨Z1755,Z5488,Z1755,Z1755⟩,⟨Z2612,Z6394,Z2612,Z2612⟩⟩,⟨⟨Z290,(R Z4033 u117 117),Z290,Z290⟩,⟨(R u29 Z1041 29),Z5019,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z1925,Z5680,Z1925,Z1925⟩,⟨(R u56 Z2827 56),Z6666,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨Z462,(R Z4367 u127 127),Z462,Z462⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5141 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5785 u117 117) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u108 Z3114 108),Z7014,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4753 u84 84),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u29 Z1568 29),(R Z5267 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6130 u28 28),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3441,Z7286,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3756,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u26 Z866 26),Z4929,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u107 Z1796 107),Z5596,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2652,(R Z6456 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z320 71),(R Z4105 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,(R Z5047 u117 117),Z1105,Z1105⟩,⟨(R Z1971 u110 110),(R Z5703 u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u56 Z2888 56),Z6890,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R Z517 u43 43),Z4528,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1370,(R (R Z5171 u84 84) u127 127),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5838,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3231,Z7073,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z713 7),Z4779,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1637,Z5296,Z1637,Z1637⟩,⟨(R u107 Z2428 107),Z6200,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3506,Z7423,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3809,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z913 u84 84),(R Z4965 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1850,(R Z5616 u127 127),Z1850,Z1850⟩,⟨(R u56 Z2673 56),Z6524,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4151 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R Z5071 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),Z5732,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),Z6919,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4643,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1392,Z5209,Z1392,Z1392⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z5864 u117 117),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3324,(R Z7135 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z749 71),(R Z4837 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1657,Z5436,Z1657,Z1657⟩,⟨Z2490,Z6268,Z2490,Z2490⟩,⟨Z3564,Z7482,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3862,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4998 u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1876,(R Z5648 u117 117),Z1876,Z1876⟩,⟨(R (R Z2714 u84 84) u120 120),Z6576,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4228,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,(R Z5120 u84 84),Z1182,Z1182⟩,⟨Z2052,Z5763,Z2052,Z2052⟩,⟨(R u57 Z3029 57),Z6965,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u29 Z609 29),(R (R Z4719 u117 117) u127 127),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5241,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u46 Z2299 46),Z6068,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3380,Z7213,Z3380,Z3380⟩⟩,⟨⟨Z787,(R Z4867 u127 127),Z787,Z787⟩,⟨Z1724,Z5459,Z1724,Z1724⟩,⟨Z2560,Z6332,Z2560,Z2560⟩,⟨Z3615,(R Z7589 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R Z7752 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z4910 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1759,(R Z5495 u117 117),Z1759,Z1759⟩,⟨Z2623,(R Z6410 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z294,Z4044,Z294,Z294⟩,⟨(R (R Z1074 u93 93) u117 117),Z5031,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1931,(R Z5686 u127 127),Z1931,Z1931⟩,⟨(R u56 Z2833 56),Z6682,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z477,Z4437,Z477,Z477⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5147 u84 84) u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5819 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3119,Z7030,Z3119,Z3119⟩⟩,⟨⟨(R u46 Z670 46),(R Z4760 u84 84),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1585,Z5272,Z1585,Z1585⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6150,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3447,(R Z7297 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z875 26),Z4935,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u107 Z1808 107),Z5601,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2659,Z6472,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z325 71),Z4116,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1123,(R (R Z5053 u117 117) u127 127),Z1123,Z1123⟩,⟨(R Z1976 u110 110),Z5710,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6894,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),Z4560,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1375,(R Z5176 u84 84),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5843 u117 117),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7077,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4800,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1641,Z5301,Z1641,Z1641⟩,⟨(R u107 Z2438 107),Z6224,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3522,Z7443,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3827,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,Z4983,Z917,Z917⟩,⟨(R u68 Z1854 68),(R Z5631 u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 Z2678 56),(R Z6536 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4172 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),(R Z5091 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R Z5737 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2960 121),Z6927,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u108 (R u68 Z581 68) 108),Z4652,(R u108 (R u68 Z581 68) 108),(R u108 (R u68 Z581 68) 108)⟩,⟨Z1430,Z5214,Z1430,Z1430⟩,⟨(R u108 Z2279 108),Z6030,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3328,Z7157,Z3328,Z3328⟩⟩,⟨⟨Z764,Z4844,Z764,Z764⟩,⟨(R u1 Z1668 1),(R Z5442 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2504 u110 110),Z6288,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3570,(R Z7502 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3868,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z971,Z5004,Z971,Z971⟩,⟨Z1894,Z5655,Z1894,Z1894⟩,⟨Z2732,Z6596,Z2732,Z2732⟩⟩,⟨⟨(R u65 Z424 65),Z4324,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1193,(R (R Z5126 u84 84) u127 127),Z1193,Z1193⟩,⟨Z2069,Z5768,Z2069,Z2069⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6980,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z629,(R Z4733 u84 84),Z629,Z629⟩,⟨(R (R Z1547 u90 90) u93 93),Z5251,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2306,Z6092,Z2306,Z2306⟩,⟨Z3386,Z7240,Z3386,Z3386⟩⟩,⟨⟨Z796,(R Z4882 u127 127),Z796,Z796⟩,⟨Z1739,Z5465,Z1739,Z1739⟩,⟨(R (R Z2582 u54 54) u58 58),Z6352,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3620,(R Z7594 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R Z7766 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R Z4915 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1764,Z5501,Z1764,Z1764⟩,⟨Z2640,Z6424,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z304 7),Z4069,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,Z5036,Z1079,Z1079⟩,⟨(R u46 Z1939 46),(R Z5692 u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2851,Z6710,Z2851,Z2851⟩⟩,⟨⟨(R Z487 u90 90),Z4473,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5152 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z5826,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3199 126),Z7051,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4764 u84 84) u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5285,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6168,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3472,Z7308,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3783,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u26 Z881 26),Z4955,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1821,Z5606,Z1821,Z1821⟩,⟨Z2663,Z6488,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z332 71),(R Z4123 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1127,(R Z5061 u84 84),Z1127,Z1127⟩,⟨(R u7 Z1986 7),Z5715,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6899,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨Z546,Z4584,Z546,Z546⟩,⟨Z1381,(R Z5181 u84 84),Z1381,Z1381⟩,⟨(R u107 Z2233 107),(R (R Z5849 u117 117) u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7097 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4812 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1649,(R Z5306 u127 127),Z1649,Z1649⟩,⟨(R u46 Z2456 46),Z6236,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3530,Z7453,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3832,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨Z938,(R Z4987 u117 117),Z938,Z938⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5636,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2682,(R Z6550 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u71 Z368 71),(R Z4183 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R Z5097 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),(R Z5743 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2964 121),Z6941,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u108 (R u68 Z587 68) 108),Z4668,(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨(R Z1443 u90 90),(R Z5218 u117 117),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u108 Z2283 108),Z6044,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3337,Z7172,Z3337,Z3337⟩⟩,⟨⟨Z774,Z4852,Z774,Z774⟩,⟨(R u65 Z1694 65),Z5447,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2515 57),Z6304,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3579,Z7513,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z268,Z3882,Z268,Z268⟩,⟨(R Z992 u28 28),(R Z5008 u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1902,Z5661,Z1902,Z1902⟩,⟨(R (R Z2743 u54 54) u61 61),Z6632,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4341,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u56 Z1201 56),(R Z5131 u84 84),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2078,(R Z5773 u127 127),Z2078,Z2078⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6990,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z649 u93 93),Z4743,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u29 Z1556 29),(R Z5257 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2336,Z6108,Z2336,Z2336⟩,⟨Z3413,(R Z7249 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z800,(R Z4890 u117 117),Z800,Z800⟩,⟨Z1744,Z5471,Z1744,Z1744⟩,⟨Z2592,(R Z6364 u28 28),Z2592,Z2592⟩,⟨Z3642,Z7634,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3750,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z4922,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1789 u43 43),(R Z5508 u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2645,Z6442,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z314 7),Z4081,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5041 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1957,(R Z5697 u127 127),Z1957,Z1957⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6886,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z492 u90 90),(R Z4511 u127 127),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5165 u84 84),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2171,(R Z5831 u127 127),Z2171,Z2171⟩,⟨(R u126 Z3204 126),Z7059,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z704 u110 110),Z4772,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1614,(R Z5291 u127 127),Z1614,Z1614⟩,⟨Z2415,Z6184,Z2415,Z2415⟩,⟨Z3500,(R Z7360 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3801,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z4960,Z897,Z897⟩,⟨(R u108 Z1846 108),Z5611,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2667 56),Z6500,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4144 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R Z5066 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z5727,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),Z6906,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z573,Z4621,Z573,Z573⟩,⟨Z1388,(R (R Z5186 u84 84) u127 127),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5856 u127 127),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3320,Z7127,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z742 71),Z4831,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1653,Z5431,Z1653,Z1653⟩,⟨(R (R Z2479 u44 44) u64 64),Z6252,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3546,Z7466,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u84 84),Z3858,(R (R u68 Z193 68) u84 84),(R (R u68 Z193 68) u84 84)⟩,⟨Z954,Z4992,Z954,Z954⟩,⟨(R u68 Z1863 68),Z5641,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2686,(R Z6564 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z389 1),Z4196,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R Z5115 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2042 56),(R (R Z5749 u117 117) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3018,Z6950,Z3018,Z3018⟩⟩,⟨⟨(R u108 Z591 108),(R Z4696 u117 117),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u29 Z1461 29),Z5236,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u108 Z2288 108),Z6056,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3373,Z7191,Z3373,Z3373⟩⟩,⟨⟨Z780,Z4862,Z780,Z780⟩,⟨Z1706,(R Z5453 u127 127),Z1706,Z1706⟩,⟨(R u121 Z2542 121),Z6316,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,Z7559,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z272,Z3973,Z272,Z272⟩,⟨(R u29 Z1025 29),Z5014,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R Z1921 u117 117),Z5666,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z2818 126),Z6648,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4353 u117 117),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1222,(R Z5136 u84 84),Z1222,Z1222⟩,⟨(R Z2082 u120 120),(R Z5779 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6995 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z653,(R Z4747 u117 117),Z653,Z653⟩,⟨Z1560,Z5262,Z1560,Z1560⟩,⟨(R Z2345 u110 110),Z6120,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3427,Z7270,Z3427,Z3427⟩⟩,⟨⟨Z806,(R Z4897 u127 127),Z806,Z806⟩,⟨Z1751,Z5483,Z1751,Z1751⟩,⟨Z2607,Z6380,Z2607,Z2607⟩,⟨Z3649,Z7659,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36004 ok36004)
