import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s40275 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522871) (lf 828750302432985110) (lf 90117)) (node (lf 14966841503) (lf 1035951068658057312) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 1116992771199516724) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1103463281961631756) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605869319544422404) (lf 3309935) (lf 792724800862027814) (lf 79791760605869319544422404)) (node (lf 30239724199971) (lf 1143997876691959832) (lf 30239724199971) (lf 30239724199971)) (node (lf 13490512009) (lf 954875283403014198) (lf 13490512009) (lf 13490512009)) (node (lf 69826438324303) (lf 134701180977188) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187981) (lf 125353654517800) (lf 7453376426261984362564) (lf 1187981)) (node (lf 11879702699) (lf 119852807651368) (lf 11879702699) (lf 11879702699)) (node (lf 1008919579920498832) (lf 8265060189303468556360) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2039929) (lf 6124985639985762959368) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233353) (lf 1144019867529101376) (lf 48930482233353) (lf 48930482233353)) (node (lf 136902151184567) (lf 94565113954348) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321741) (lf 1144037464882528352) (lf 6510321741) (lf 6510321741)) (node (lf 3178765) (lf 5534689831825006821388) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597573) (lf 3227975) (lf 8781559988681230073878) (lf 1597573)) (node (lf 10805780625) (lf 1144039658134208523) (lf 10805780625) (lf 10805780625)) (node (lf 117111478853827) (lf 109958276907060) (lf 117111478853827) (lf 117111478853827)) (node (lf 65428391780423) (lf 1103464382010146836) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1155211) (lf 3375485) (lf 8781559997477323096102) (lf 1155211)) (node (lf 57727649128487) (lf 8486403077401597247512) (lf 57727649128487) (lf 57727649128487)) (node (lf 42336231399437) (lf 9150566945342316298294) (lf 42336231399437) (lf 42336231399437)) (node (lf 17181819056) (lf 1071947979034574886) (lf 17181819056) (lf 17181819056))) (node (node (lf 12013707411) (lf 1008900883859898412) (lf 111057654448202) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 105560230330408) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098999269653364932) (lf 8486511190180933402696) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105589) (lf 720650713075810312) (lf 2105589) (lf 2105589))) (node (node (lf 828750302635278472) (lf 116561923891276) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11946770586) (lf 864785693569187884) (lf 11946770586) (lf 11946770586)) (node (lf 12913153249393756454942) (lf 8486529214475047567450) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211543) (lf 7305586270103599759372) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630585349) (lf 3277145) (lf 891800694129475616) (lf 4630585349)) (node (lf 11208532131) (lf 900803493189976088) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 139652204838964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108012517094375590) (lf 1103475377260806166) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 253969) (lf 774702708119928856) (lf 909828291610361904) (lf 253969)) (node (lf 11745468587) (lf 981868288764755992) (lf 11745468587) (lf 11745468587)) (node (lf 990904631520952460) (lf 954873085050814528) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007219) (lf 134703329247300) (lf 2007219) (lf 2007219))) (node (node (lf 10268876933) (lf 125353386082356) (lf 10268876933) (lf 10268876933)) (node (lf 1466531) (lf 119860995244072) (lf 1466531) (lf 1466531)) (node (lf 135254830006422) (lf 1117009269511618636) (lf 135254830006422) (lf 135254830006422)) (node (lf 1153061708849987774) (lf 747672311913824264) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 14832378011) (lf 123159530176523) (lf 14832378011) (lf 14832378011)) (node (lf 140200686117023) (lf 1008922876307046444) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114587295) (lf 9371981940512506298464) (lf 17114587295) (lf 17114587295)) (node (lf 3195173) (lf 101164465848332) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3391845) (lf 792723701350400036) (lf 13221798021)) (node (lf 55528894308389) (lf 8412490000317058220056) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503777987) (lf 1117019159478976564) (lf 15503777987) (lf 15503777987)) (node (lf 61030211084363) (lf 1103475377931894816) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1433735) (lf 1116976279800709144) (lf 107764488405060) (lf 1433735)) (node (lf 96768634470564) (lf 864785690750451752) (lf 96768634470564) (lf 96768634470564)) (node (lf 16040714439) (lf 8265123235300205346880) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 134703462809670) (lf 8523817079) (lf 8523817079))) (node (node (lf 12282175639) (lf 1035927979182309430) (lf 12282175639) (lf 12282175639)) (node (lf 135802505339063) (lf 1035953265466703912) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608357357961290) (lf 1035940071595622476) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227907) (lf 1071957875511640072) (lf 3227907) (lf 3227907))) (node (node (lf 6375612447) (lf 139652204838923) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389089) (lf 9371954890327439704108) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101304993) (lf 1103464381204840456) (lf 15101304993) (lf 15101304993)) (node (lf 3391789) (lf 7305658332095684329492) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 7305658333195195957270) (lf 155655)) (node (lf 35736342700049) (lf 123154631311456) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161600707) (lf 981890277923356724) (lf 14161600707) (lf 14161600707)) (node (lf 107598678058756990325784612) (lf 1103472078054785036) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 110511187370117) (lf 3391859) (lf 909828290939273254) (lf 110511187370117)) (node (lf 88859811120685952352403462) (lf 8043600154838469885976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 918834386655871030) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584176538449985582) (lf 1071946879522947108) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 11879587985) (lf 9329000488) (lf 999906875724726340) (lf 11879587985)) (node (lf 11745452199) (lf 7113965608) (lf 11745452199) (lf 11745452199)) (node (lf 1522266157645053970) (lf 1008922878186094664) (lf 1522266157645053970) (lf 1522266157645053970)) (node (lf 1693419988130267224) (lf 666607518621007880) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 101715094462613) (lf 1008916276754251848) (lf 101715094462613) (lf 101715094462613)) (node (lf 136352328261814) (lf 954863188103839788) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810651) (lf 1144039663905783908) (lf 1810651) (lf 1810651)) (node (lf 3162383) (lf 6124985642184786214924) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3162443) (lf 765696604954247194) (lf 1597575)) (node (lf 15100813457) (lf 1117019160485757030) (lf 15100813457) (lf 15100813457)) (node (lf 125908377182403) (lf 981896874993221684) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798886) (lf 1103473178103300116) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155085) (lf 3473789) (lf 792726999885283370) (lf 1155085)) (node (lf 57727112224777) (lf 8043699234030272217112) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124504285601153092) (lf 1008906379203444790) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 974947) (lf 93466743472170) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 94567328989228) (lf 130849266532440) (lf 14161240211)) (node (lf 12953460911) (lf 1008916274136809512) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269653250196) (lf 1026930673317609544) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2089087) (lf 828752500516749320) (lf 2089087) (lf 2089087))) (node (node (lf 10404368998033136959498) (lf 1008918476045942860) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956063) (lf 8265042159511796252716) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321435) (lf 1035947768177016922) (lf 15101321435) (lf 15101321435)) (node (lf 3326231) (lf 828753600296828940) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 6494001601647080685604) (lf 2483200005)) (node (lf 11476983971) (lf 1008889885857480728) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 119853881704500) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 1103489670912180246) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647199) (lf 864774700399067160) (lf 891809489148756016) (lf 647199)) (node (lf 1417261) (lf 1008889886529028120) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 8043699256020504772672) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 134705074077790) (lf 1859795) (lf 1859795))) (node (node (lf 954846693886673028) (lf 9060565044) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1387172460461703188) (lf 14227947560) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769369) (lf 8486484170782192386124) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105599) (lf 7305676339897124077576) (lf 2105599) (lf 2105599))) (node (node (lf 14832378005) (lf 125358553784420) (lf 14832378005) (lf 14832378005)) (node (lf 17114325167) (lf 1117009267364134956) (lf 17114325167) (lf 17114325167)) (node (lf 53332690051105) (lf 9150621013826612281444) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260711) (lf 891789697939456012) (lf 3260711) (lf 3260711)))) (node (node (node (lf 319495) (lf 3457383) (lf 855774095059959844) (lf 319495)) (node (lf 125905692565667) (lf 9371720692151699734552) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 1144050653250650164) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176133265261609034) (lf 1103489671583268896) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695919) (lf 100064886702120) (lf 1071965575314260038) (lf 1695919)) (node (lf 96768634421388) (lf 981879282806915112) (lf 96768634421388) (lf 96768634421388)) (node (lf 15101190345) (lf 8486511185782886891584) (lf 15101190345) (lf 15101190345)) (node (lf 8523800631) (lf 134705073340504) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282224791) (lf 918839886160166976) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841255) (lf 1117019159478976552) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610379350227) (lf 1144026463994724428) (lf 122610379350227) (lf 122610379350227)) (node (lf 3326211) (lf 882780299661443080) (lf 3326211) (lf 3326211))) (node (node (lf 4228112407) (lf 1026940570868416602) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 9371981911925203976236) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040483) (lf 1103473177297993736) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 101165002588180) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 101165136936982) (lf 286739)) (node (lf 10625756950164884619280) (lf 1144037459715145824) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8338874188302428700867) (lf 105560230330420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134155788370116) (lf 1103486371706159116) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 900799099506311300) (lf 3408249) (lf 1071957877524906022) (lf 900799099506311300)) (node (lf 1035923583015338118) (lf 7379562404179991855128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 1026937275487649846) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911023) (lf 134702523793446) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 139646432772107) (lf 909835983359918150) (lf 1543675923)) (node (lf 16040452263) (lf 116560446799912) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 1117009269243183176) (lf 14295916691) (lf 14295916691)) (node (lf 136905708437688) (lf 7305586267904576503816) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88520954912905) (lf 1035937874518523976) (lf 88520954912905) (lf 88520954912905)) (node (lf 136352328261784) (lf 819749697295401004) (lf 136352328261784) (lf 136352328261784)) (node (lf 14832804045) (lf 136353669906538) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 7010429357724455305228) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3342667) (lf 84669375381530) (lf 1335443)) (node (lf 1335331) (lf 136348502524010) (lf 1335331) (lf 1335331)) (node (lf 117111478853765) (lf 1117004865827602484) (lf 117111478853765) (lf 117111478853765)) (node (lf 127008828350631) (lf 1103486372243030036) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9887797121270128132100) (lf 3383707) (lf 101166479114282) (lf 9887797121270128132100)) (node (lf 10920940892388331929608) (lf 1008922874964869144) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12249124504285601103884) (lf 9150611981338590085174) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1007667) (lf 1103486374122078256) (lf 1007667) (lf 1007667))) (node (node (lf 29138736029701) (lf 105557411659787) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953460881) (lf 1117002666804314152) (lf 12953460881) (lf 12953460881)) (node (lf 16577716423) (lf 1117002666804592712) (lf 16577716423) (lf 16577716423)) (node (lf 14093884496544902398014) (lf 6272640657369000624136) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269907) (lf 112157300195339) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 8043699245025388494892) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 1144034160576118874) (lf 15101321375) (lf 15101321375)) (node (lf 3244315) (lf 765688909446594572) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3277151) (lf 8781397866791225835556) (lf 10000343173)) (node (lf 15235113123) (lf 1116976278524985368) (lf 15235113123) (lf 15235113123)) (node (lf 12027736542807803314182) (lf 1035951066443415604) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731273269289) (lf 1103469879971020826) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1187975) (lf 1008889888475185176) (lf 1071953475720118320) (lf 1187975)) (node (lf 26941055082509) (lf 1026904285038542872) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695947) (lf 9150503900445091135552) (lf 1695947) (lf 1695947)) (node (lf 2007157) (lf 1103503967247908926) (lf 2007157) (lf 2007157))) (node (node (lf 10256632912558071889926) (lf 139646432870411) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638307581975) (lf 1026940568519524392) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549304248486395928) (lf 8412724216084984234060) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 17249018081) (lf 792708308187611144) (lf 17249018081) (lf 17249018081))) (node (node (lf 120957017735316) (lf 14227947531) (lf 120957017735316) (lf 120957017735316)) (node (lf 9371810785588483047582) (lf 8486484153190006341676) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12986944728738600517664) (lf 9372063007504822370404) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457321) (lf 909804097522712588) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1368199) (lf 3359083) (lf 999889283538681892) (lf 1368199)) (node (lf 1026915284114751620) (lf 918817891967991832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 864791191127326774) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742821) (lf 1103473179177041956) (lf 7315742821) (lf 7315742821))) (node (node (lf 2214731789) (lf 109960223064104) (lf 122058139484248) (lf 2214731789)) (node (lf 4228259887) (lf 94565113888808) (lf 4228259887) (lf 4228259887)) (node (lf 1679561) (lf 1026926275271098432) (lf 1679561) (lf 1679561)) (node (lf 2040055) (lf 5460866824533992112136) (lf 2040055) (lf 2040055))) (node (node (lf 13745439023113) (lf 1008911878707740736) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322647) (lf 819749693805723692) (lf 135802505322647) (lf 135802505322647)) (node (lf 999920078253867210) (lf 1035947775290556506) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3547567) (lf 8191246156226359771144) (lf 3547567) (lf 3547567))) (node (node (lf 10805829783) (lf 119853881704459) (lf 10805829783) (lf 10805829783)) (node (lf 1153027620231053472) (lf 864791188308672564) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7181459523) (lf 1103486371437723656) (lf 7181459523) (lf 7181459523)) (node (lf 3391797) (lf 891794095985967124) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 8191246163922941165590) (lf 1106053)) (node (lf 15100813471) (lf 125351439925259) (lf 15100813471) (lf 15100813471)) (node (lf 42336097181701) (lf 981894675969933364) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892455) (lf 134699570364428) (lf 1892455) (lf 1892455))) (node (node (lf 106507) (lf 3506553) (lf 891803991590617126) (lf 106507)) (node (lf 26940786663461) (lf 7527172385566955733016) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982156300426) (lf 1144030865799495734) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2105583) (lf 1103490771497566246) (lf 2105583) (lf 2105583))) (node (node (lf 1812127763) (lf 981879285827190828) (lf 1071965570348023878) (lf 1812127763)) (node (lf 35737416605737) (lf 116561117970472) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569923) (lf 981894677043822664) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 6125012661583527231496) (lf 1007707) (lf 1007707))) (node (node (lf 6789122479188201341064) (lf 1117002668079775816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12013887643) (lf 954868685662060588) (lf 12013887643) (lf 12013887643)) (node (lf 69825498701915) (lf 8486511200076538052698) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 666609716570521612) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3490125) (lf 909828290536620064) (lf 1089541)) (node (lf 2886000675) (lf 1144050654123114616) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 125358553464884) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805189808295) (lf 134700107366420) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11610988677) (lf 3506559) (lf 909820589123387434) (lf 11610988677)) (node (lf 90068884478223274941366282) (lf 1117009266021957656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 9371981917422762115126) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 1103503966308384816) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1243022086067363844) (lf 119855827861556) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 3557187619) (lf 1008918473160097832) (lf 3557187619) (lf 3557187619)) (node (lf 135254830104774) (lf 1008922878454530124) (lf 135254830104774) (lf 135254830104774)) (node (lf 140204310257855) (lf 7305658325498614562824) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14698143899) (lf 119860995612762) (lf 14698143899) (lf 14698143899)) (node (lf 106115691372719) (lf 918828889097732140) (lf 106115691372719) (lf 106115691372719)) (node (lf 17114587355) (lf 9150612004428334268512) (lf 17114587355) (lf 17114587355)) (node (lf 3178785) (lf 855785093665898508) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 828759099465662500) (lf 11074117765)) (node (lf 29140078338083) (lf 7527046284777389129752) (lf 29140078338083) (lf 29140078338083)) (node (lf 127007083520195) (lf 125351439925300) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500509225) (lf 1103486372645683226) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302667) (lf 1035911484024225803) (lf 891820490707484740) (lf 1302667)) (node (lf 97318390292645) (lf 1143997876692402200) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1035944475413495872) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 134703328460868) (lf 2040053) (lf 2040053))) (node (node (lf 100615582834835) (lf 116560447463478) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957927) (lf 1026943867054456872) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 9371954907919625748556) (lf 51133398278219) (lf 51133398278219)) (node (lf 17248821441) (lf 909828288926007304) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302559) (lf 136353669906443) (lf 1302559) (lf 1302559)) (node (lf 175926223028256) (lf 8412724198492798189612) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321437) (lf 1144050653250650218) (lf 15101321437) (lf 15101321437)) (node (lf 3244331) (lf 675621314945531924) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40134926082057) (lf 3506539) (lf 1071946878650482724) (lf 40134926082057)) (node (lf 1368103) (lf 1026904284635496472) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 8265042165009354391606) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693613) (lf 101166076616740) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288604689) (lf 14228217896) (lf 130854232637544) (lf 3288604689)) (node (lf 7449468971) (lf 105557411659816) (lf 7449468971) (lf 7449468971)) (node (lf 1843401) (lf 9150620994035402981440) (lf 1843401) (lf 1843401)) (node (lf 17114783927) (lf 6493884492663606050824) (lf 17114783927) (lf 17114783927))) (node (node (lf 48929945346057) (lf 105560230330379) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076626847213796245654) (lf 116559775694892) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999919527894007962) (lf 1026943874570682464) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227913) (lf 999873890375893000) (lf 3227913) (lf 3227913))) (node (node (lf 12819095707) (lf 1144034161448697946) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 1008906378532012084) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 134699301928968) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 909808495569223700) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155653) (lf 3162431) (lf 7453205264187376533526) (lf 155653)) (node (lf 8191210140627843104918) (lf 1035951066443415563) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161584323) (lf 1144014369366392884) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 1103464381473275916) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 79791760605869320014209030) (lf 3342703) (lf 855785095410728998) (lf 79791760605869320014209030)) (node (lf 88858040197222780681601030) (lf 7379517368183718068248) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490495625) (lf 8043699250522946633782) (lf 13490495625) (lf 13490495625)) (node (lf 69826438291535) (lf 90168208588836) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715081) (lf 126452897726504) (lf 891820484265033796) (lf 10805715081)) (node (lf 11879702695) (lf 123151745187880) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 8412634141893413404744) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164312) (lf 828743704423596040) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10330573015638421438472) (lf 918844284475113544) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 136901614297241) (lf 1116987273641361452) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305051) (lf 1035953272848695396) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 5682263784414951669772) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1138823) (lf 3260743) (lf 82470352125974) (lf 1138823)) (node (lf 12953329817) (lf 126452897759334) (lf 12953329817) (lf 12953329817)) (node (lf 125907571876035) (lf 1117002666804314164) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 1103466581033435156) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269899) (lf 3391869) (lf 91266445148198) (lf 1269899)) (node (lf 57727112241161) (lf 900803495471939608) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458688525) (lf 9371927874227233570870) (lf 51132458688525) (lf 51132458688525)) (node (lf 958563) (lf 1103478677137915946) (lf 958563) (lf 958563))) (node (node (lf 10403111059) (lf 1026915282369413164) (lf 1071967769371279434) (lf 10403111059)) (node (lf 11215908654132681310224) (lf 1116998268757737512) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1098999269653364884) (lf 1008916274808094792) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105565) (lf 6125057697579801018376) (lf 2105565) (lf 2105565))) (node (node (lf 828750302635262088) (lf 981896878281670732) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 104465551409306) (lf 9150449846254446313516) (lf 104465551409306) (lf 104465551409306)) (node (lf 12913288357932669026334) (lf 1026940568922259546) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3227927) (lf 7453223273088327909388) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409392645) (lf 3342681) (lf 909815091565248544) (lf 1409392645)) (node (lf 11476967587) (lf 918817891967893528) (lf 11476967587) (lf 11476967587)) (node (lf 8412670170696942895236) (lf 1008926169741606964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720617126) (lf 1103478675795738646) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 385041) (lf 83566373568519) (lf 101166881636400) (lf 385041)) (node (lf 11611234467) (lf 9150566928849641881624) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 8265042170506912530496) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 134703463465030) (lf 2023651) (lf 2023651))) (node (node (lf 14295441557) (lf 125353654517812) (lf 14295441557) (lf 14295441557)) (node (lf 1466515) (lf 123159530176552) (lf 1466515) (lf 1466515)) (node (lf 1108007568218308758) (lf 1144030867275890764) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1153061708313116862) (lf 8781397851398063046664) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10403094669) (lf 123159530528864) (lf 10403094669) (lf 10403094669)) (node (lf 12819292335) (lf 1026937274816561196) (lf 12819292335) (lf 12819292335)) (node (lf 9371954918371161129118) (lf 1117015860944126048) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162407) (lf 7305793435686459179020) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3424613) (lf 855785095276511268) (lf 1105927)) (node (lf 29140078338053) (lf 8486276976612030644248) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503843527) (lf 1144040757645852724) (lf 15503843527) (lf 15503843527)) (node (lf 61030076801099) (lf 1103478676466827296) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695879) (lf 94560953106443) (lf 1071964475802632260) (lf 1695879)) (node (lf 792728653582860428) (lf 900814488306286632) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 8412697187890150195264) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 1103512763877933126) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615985488019) (lf 1116992772206690358) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 125351439925288) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 9150621000632472748108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3252619) (lf 7305766411889671651336) (lf 3252619) (lf 3252619))) (node (node (lf 2080595991) (lf 1008926172358901850) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744825) (lf 1026915280154820652) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821409) (lf 1103466580228128776) (lf 17248821409) (lf 17248821409)) (node (lf 3457325) (lf 747678908983590932) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 7305676347593705472022) (lf 155659)) (node (lf 53330676293657) (lf 1117015861950873696) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235342531) (lf 1008911876090232884) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076771388835266596) (lf 1103475376589717516) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 110511187435657) (lf 3424627) (lf 101166210547750) (lf 110511187435657)) (node (lf 127005875298467) (lf 8264961083723387158552) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 9150503894947532996662) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584176538181550126) (lf 1103478676869480486) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1319057) (lf 136348502523944) (lf 107759119564868) (lf 1319057)) (node (lf 12819226795) (lf 136347495333928) (lf 12819226795) (lf 12819226795)) (node (lf 1745107) (lf 1026937276695609416) (lf 1745107) (lf 1745107)) (node (lf 140754200477940) (lf 6124994647185017716744) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 88520954929289) (lf 1008916277022687304) (lf 88520954929289) (lf 88520954929289)) (node (lf 1116998273120780440) (lf 8043600165833586163756) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101305045) (lf 126458065141862) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 6272559594774731063308) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3195211) (lf 882806692369694746) (lf 1204363)) (node (lf 15101075617) (lf 1117019159478976523) (lf 15101075617) (lf 15101075617)) (node (lf 117111747322053) (lf 1008918473160097844) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214755541699262988326) (lf 1103475377126588436) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 9887652990688889487364) (lf 3506557) (lf 882806693443436586) (lf 9887652990688889487364)) (node (lf 57727649128457) (lf 8412634115505134338072) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249052438445024641036) (lf 9150593966940080570422) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 974931) (lf 134701583761450) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 1116987273641295883) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 1026930672914726952) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967005383) (lf 9150611991234194735176) (lf 14967005383) (lf 14967005383)) (node (lf 69826438225983) (lf 7305649318299359805448) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671579283) (lf 1026932871938015243) (lf 10671579283) (lf 10671579283)) (node (lf 11732417495893667069982) (lf 900814490588217388) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025195727) (lf 9150621008329054142554) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490073) (lf 7305658327697637818380) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 828753601907441700) (lf 4630683653)) (node (lf 12013854883) (lf 1026904284635398168) (lf 12013854883) (lf 12013854883)) (node (lf 56630151028807) (lf 1117012562409111604) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498665) (lf 1103490770423824406) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647215) (lf 900803497418096664) (lf 891809490222497840) (lf 647215)) (node (lf 26941055131685) (lf 9150593950447406153752) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 8265060184905422045248) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 16443179112) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 9329000500) (lf 1237015) (lf 1237015)) (node (lf 11363716796102272647188) (lf 136353669906472) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426767385) (lf 981896876067078220) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249067233) (lf 828759097586614280) (lf 17249067233) (lf 17249067233))) (node (node (lf 14832377997) (lf 126458065379430) (lf 14832377997) (lf 14832377997)) (node (lf 17114325151) (lf 1144030865128407084) (lf 17114325151) (lf 17114325151)) (node (lf 53332690018337) (lf 9371981942711529554020) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 891789699013197836) (lf 3309863) (lf 3309863)))) (node (node (node (lf 581639) (lf 3539303) (lf 891802892078989348) (lf 581639)) (node (lf 125905692565637) (lf 819738698689445912) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 954868686333149238) (lf 57729259987013) (lf 57729259987013)) (node (lf 109412288176133265261609002) (lf 134700912541728) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7600842271574581133446) (lf 105562176487464) (lf 111063023157322) (lf 7600842271574581133446)) (node (lf 1433647) (lf 1008900880973791272) (lf 1433647) (lf 1433647)) (node (lf 1695945) (lf 1008911876761583680) (lf 1695945) (lf 1695945)) (node (lf 7986798647) (lf 16442523736) (lf 7986798647) (lf 7986798647))) (node (node (lf 6715326495144419672198) (lf 116561118552128) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841239) (lf 1144040757645852712) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350171) (lf 9372062994310682837068) (lf 122610379350171) (lf 122610379350171)) (node (lf 3350935) (lf 882780300735184904) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 1026940568519524363) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695649) (lf 1116987273641803820) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181475939) (lf 1103475376321282056) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 855765300040679444) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 7305793441184017317910) (lf 548883)) (node (lf 87046201075363972919787536) (lf 1144037459110920203) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 1116998268757737524) (lf 1613893) (lf 1613893)) (node (lf 134155788370084) (lf 1103489670241091596) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 900803497552822404) (lf 3424633) (lf 855775194571587622) (lf 900803497552822404)) (node (lf 1035927981061849222) (lf 954868684319883288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221763) (lf 1035944474742407222) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114718415) (lf 101166210834470) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812111379) (lf 139647305891880) (lf 8781560015069509140550) (lf 1812111379)) (node (lf 16040583343) (lf 1026920777309929512) (lf 16040583343) (lf 16040583343)) (node (lf 1794259) (lf 1144030867007455304) (lf 1794259) (lf 1794259)) (node (lf 140754200461496) (lf 7453160220494521352200) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 101715631349909) (lf 1035937872303685643) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819259563) (lf 9150404810258172526636) (lf 12819259563) (lf 12819259563)) (node (lf 1810645) (lf 139652204839018) (lf 1810645) (lf 1810645)) (node (lf 3326223) (lf 7231790286609372577804) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3375437) (lf 828752502127362080) (lf 1597587)) (node (lf 2617548835) (lf 136347495776267) (lf 2617548835) (lf 2617548835)) (node (lf 125907571875973) (lf 1144026463994478644) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941383) (lf 1103489670777962516) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11611021453) (lf 3408255) (lf 855777393594843178) (lf 11611021453)) (node (lf 1400875) (lf 1026937273474383896) (lf 1400875) (lf 1400875)) (node (lf 13758980293) (lf 9371972910223507357750) (lf 13758980293) (lf 13758980293)) (node (lf 811091) (lf 1103489672657010736) (lf 811091) (lf 811091))) (node (node (lf 10182836929063844724740) (lf 109960223064116) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 864788446912544912) (lf 1144024264971190312) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966907031) (lf 1144024264971468872) (lf 14966907031) (lf 14966907031)) (node (lf 14093884496544365527102) (lf 6494001586253917896712) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14698111123) (lf 1117004865827602443) (lf 14698111123) (lf 14698111123)) (node (lf 12953575599) (lf 8265060173910305767468) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862863) (lf 9372063002007264231514) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277083) (lf 7305703363693911605260) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 7453250307880231714852) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 1143997876691861528) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106405347334) (lf 123152416636980) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500738633) (lf 1103473178505953306) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302673) (lf 1026904286984699928) (lf 909831590682116158) (lf 1302673)) (node (lf 11068532859376786292772) (lf 9150611964845915668504) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695943) (lf 981901279884951616) (lf 1695943) (lf 1695943)) (node (lf 991349) (lf 134702925938750) (lf 991349) (lf 991349))) (node (node (lf 10256632915856673923078) (lf 864791193073483830) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11437512784544503578662) (lf 1035947767908483112) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 8486511192379956658252) (lf 1794139) (lf 1794139)) (node (lf 17249018049) (lf 855785093397463048) (lf 17249018049) (lf 17249018049))) (node (node (lf 120957017735308) (lf 14228217962) (lf 120957017735308) (lf 120957017735308)) (node (lf 1581121) (lf 981879283881033772) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348640) (lf 1117019159479009382) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522857) (lf 76972793987084) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1630343) (lf 3391851) (lf 90166933520420) (lf 1630343)) (node (lf 125355399856260) (lf 116558433517592) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259986953) (lf 7527172402059630149686) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742797) (lf 1103475378200330276) (lf 7315742797) (lf 7315742797))) (node (node (lf 3288473613) (lf 109960491499560) (lf 12348883032) (lf 3288473613)) (node (lf 7449485359) (lf 1116987273641295912) (lf 7449485359) (lf 7449485359)) (node (lf 1843405) (lf 9150611986836148224064) (lf 1843405) (lf 1843405)) (node (lf 16712130743) (lf 5534653800828964536328) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945346069) (lf 1026926274868150283) (lf 48929945346069) (lf 48929945346069)) (node (lf 7010591510958326464662) (lf 864785690750517292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999920078253867162) (lf 119860995375194) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3383707) (lf 891787499989942280) (lf 3383707) (lf 3383707))) (node (node (lf 12819112095) (lf 1117012563415990362) (lf 12819112095) (lf 12819112095)) (node (lf 1153027619828400288) (lf 918834384642424884) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7181459491) (lf 1103489669972656136) (lf 7181459491) (lf 7181459491)) (node (lf 3424565) (lf 891794097059708948) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 891795196571336726) (lf 1138821)) (node (lf 106113677910169) (lf 1117018060974129252) (lf 106113677910169) (lf 106113677910169)) (node (lf 11953832472922519257092) (lf 1008916274136809524) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61029942616135) (lf 1103503963892465676) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 221195) (lf 3539321) (lf 891803992664358950) (lf 221195)) (node (lf 22542605918217) (lf 954873082366459928) (lf 22542605918217) (lf 22542605918217)) (node (lf 981896882577490058) (lf 8265123229802647207990) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17248936113) (lf 134701315194918) (lf 17248936113) (lf 17248936113))) (node (node (lf 3422773267) (lf 981879286095626284) (lf 999907975907491910) (lf 3422773267)) (node (lf 35737416605713) (lf 1008911876090232872) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569875) (lf 9150566955237920948296) (lf 14698569875) (lf 14698569875)) (node (lf 1007725) (lf 7305604282303086018568) (lf 1007725) (lf 1007725))) (node (node (lf 720660063086346376) (lf 1144024265575612488) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12752142506) (lf 8043645201829859950636) (lf 12752142506) (lf 12752142506)) (node (lf 69825498701903) (lf 1008926170412744794) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277077) (lf 8191020978444014092300) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3342675) (lf 101165807894560) (lf 872488965)) (node (lf 3422871587) (lf 774702701744554008) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182341) (lf 126458065109044) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846534) (lf 1103469879702585366) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 13758472325) (lf 3539327) (lf 909820590197129258) (lf 13758472325)) (node (lf 10994736874783114616842) (lf 1144030863786229784) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14832738501) (lf 1116992771199942710) (lf 14832738501) (lf 14832738501)) (node (lf 2023669) (lf 134701986414640) (lf 2023669) (lf 2023669))) (node (node (lf 10268876947) (lf 119856096297012) (lf 10268876947) (lf 10268876947)) (node (lf 1499315) (lf 1026932871938015272) (lf 1499315) (lf 1499315)) (node (lf 122059885166742) (lf 1026937276964044876) (lf 122059885166742) (lf 122059885166742)) (node (lf 140203773386943) (lf 7453232278088559411208) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14698111123) (lf 119860995645530) (lf 14698111123) (lf 14698111123)) (node (lf 106115691372703) (lf 9150503889449974857772) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967070879) (lf 9371972933313251541088) (lf 14967070879) (lf 14967070879)) (node (lf 3211553) (lf 891813890684928012) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 7453277329477995986980) (lf 13221601413)) (node (lf 55528894275619) (lf 954857689203441688) (lf 55528894275619) (lf 55528894275619)) (node (lf 13893181639) (lf 1117018059967332404) (lf 13893181639) (lf 13893181639)) (node (lf 13282128667113555558440) (lf 1071941381964808218) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1433739) (lf 83571944275992) (lf 909834889216999492) (lf 1433739)) (node (lf 97318390292621) (lf 9372062965723380514840) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 116561118314560) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 1103503967650562116) (lf 2007269) (lf 2007269))) (node (node (lf 10268893331) (lf 116560446799883) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957911) (lf 1035951066443415592) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398212635) (lf 1026932872340865100) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162371) (lf 101164197281800) (lf 3162371) (lf 3162371))) (node (node (lf 2214846491) (lf 136353670062200) (lf 2214846491) (lf 2214846491)) (node (lf 1441187619047604256) (lf 8486511174787770613804) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17248821471) (lf 16442679400) (lf 17248821471) (lf 17248821471)) (node (lf 3260715) (lf 828750302298767380) (lf 3260715) (lf 3260715)))) (node (node (node (lf 79790579942186610048679940) (lf 3162479) (lf 828755801064947750) (lf 79790579942186610048679940)) (node (lf 30239321546787) (lf 1035911484024455192) (lf 30239321546787) (lf 30239321546787)) (node (lf 57730333745161) (lf 8412616117599299239990) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315497005) (lf 1103489671851704356) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731940489) (lf 123154362794024) (lf 882809986475393086) (lf 9731940489)) (node (lf 4228243495) (lf 109955995041832) (lf 4228243495) (lf 4228243495)) (node (lf 15101141137) (lf 1116998268758081600) (lf 15101141137) (lf 15101141137)) (node (lf 2023655) (lf 828739306377019400) (lf 2023655) (lf 2023655))) (node (node (lf 18143619751945) (lf 1116998269764829248) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651826838) (lf 981879282806980652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1035951073825439840) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 74773770731528) (lf 3260681) (lf 3260681))) (node (node (lf 14966579355) (lf 1026943869403299936) (lf 14966579355) (lf 14966579355)) (node (lf 5570601027) (lf 1026920777309929524) (lf 5570601027) (lf 5570601027)) (node (lf 15504007363) (lf 1103503963624030216) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 81370840498196) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3277119) (lf 7305649325995941199894) (lf 286725)) (node (lf 1318945) (lf 123154362876000) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 918839882200645684) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304280644) (lf 1103466580496564236) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 84122371432581) (lf 3482023) (lf 882806693175001126) (lf 84122371432581)) (node (lf 88859811084653856798556166) (lf 7527091320773662916632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514207752328) (lf 8265060179407863906358) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826438291503) (lf 134701181108260) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879456905) (lf 126450682626059) (lf 891820485338775620) (lf 11879456905)) (node (lf 12819243183) (lf 125351036878888) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 918844282260521032) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988264583272) (lf 7305577260705321746440) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88520954929301) (lf 116561654906887) (lf 88520954929301) (lf 88520954929301)) (node (lf 136902151184537) (lf 1144008871808237612) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832853205) (lf 125358553514084) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 5903624713299868942348) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3293511) (lf 999881587628425238) (lf 1204359)) (node (lf 15100813465) (lf 126450951569419) (lf 15100813465) (lf 15100813465)) (node (lf 117111747289283) (lf 1144024264971190324) (lf 117111747289283) (lf 117111747289283)) (node (lf 65427854647335) (lf 1103469879568367636) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1400971) (lf 3416479) (lf 1071947978162110502) (lf 1400971)) (node (lf 26940786647049) (lf 9371846792941266337816) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132458639373) (lf 8412724203990356328502) (lf 51132458639373) (lf 51132458639373)) (node (lf 958547) (lf 134702523826218) (lf 958547) (lf 958547))) (node (node (lf 12013723795) (lf 1035922481624170540) (lf 1071967769371410506) (lf 12013723795)) (node (lf 106114751783085) (lf 918844280247222312) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098995421161226388) (lf 9371954905720602493000) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007261) (lf 6272631650169745866760) (lf 2007261) (lf 2007261))) (node (node (lf 1269787) (lf 1008918475777507404) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 954873083708637228) (lf 1564735) (lf 1564735)) (node (lf 12913288357932668928030) (lf 9150612001129799385178) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277079) (lf 738667310608580620) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 87967910264864) (lf 2483134469)) (node (lf 12013838499) (lf 116558433419288) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 1026940568519524404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 134702523662358) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647185) (lf 83571943833624) (lf 999900284157935664) (lf 647185)) (node (lf 11745452195) (lf 9371927857734559154200) (lf 11745452195) (lf 11745452195)) (node (lf 5302214727) (lf 8412616123096857378880) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 134703731900490) (lf 2023635) (lf 2023635))) (node (node (lf 117108257235077) (lf 126450682724363) (lf 117108257235077) (lf 117108257235077)) (node (lf 29140480991253) (lf 125358553464872) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769417) (lf 8265123241897275113548) (lf 66526963769417) (lf 66526963769417)) (node (lf 1148553160883421374) (lf 6494019600652427411464) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14832328845) (lf 125358553751652) (lf 14832328845) (lf 14832328845)) (node (lf 12819292319) (lf 1035944474071318572) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 1144037459111002208) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 882782499758440460) (lf 3211559) (lf 3211559)))) (node (node (node (lf 73735) (lf 3457381) (lf 101166076330020) (lf 73735)) (node (lf 55528894341157) (lf 774702705905336344) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 136347495776308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 134702523744288) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 94567328481320) (lf 108863999901766) (lf 1433759)) (node (lf 96768634470540) (lf 918828887084204072) (lf 96768634470540) (lf 96768634470540)) (node (lf 15101190349) (lf 9150566950839874437184) (lf 15101190349) (lf 15101190349)) (node (lf 8121147447) (lf 134703731114058) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671546515) (lf 1116992772475125814) (lf 10671546515) (lf 10671546515)) (node (lf 135802102669479) (lf 1117018059967332392) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 9371981929517390020684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260675) (lf 855758701897170952) (lf 3260675) (lf 3260675))) (node (node (lf 4228112411) (lf 1008926169741606923) (lf 4228112411) (lf 4228112411)) (node (lf 106115691323553) (lf 9150611975841031946284) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214564941984) (lf 1103469878763061256) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522861) (lf 765693306419363860) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286731) (lf 3440961) (lf 7305703369191469744150) (lf 286731)) (node (lf 53330676293649) (lf 1117015860944044043) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161633475) (lf 1026926274868150324) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304034852) (lf 1103478675124649996) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 684626317392527492) (lf 3252619) (lf 999900283486847014) (lf 684626317392527492)) (node (lf 127005875364007) (lf 8412535036313332006936) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 981901279213862966) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718439) (lf 792724802137096230) (lf 17114718439) (lf 17114718439))) (node (node (lf 1450129) (lf 136347495235595) (lf 1071964470836396100) (lf 1450129)) (node (lf 16040452267) (lf 139646432870440) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 1035944475950366792) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315284664) (lf 828744803935240200) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715631349911) (lf 1026930675263766600) (lf 101715631349911) (lf 101715631349911)) (node (lf 136351858475160) (lf 8264961094718503436332) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101305037) (lf 1117019165653139558) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 6493920523659648335884) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3244363) (lf 999900282681540634) (lf 1335435)) (node (lf 106113677861009) (lf 1117019160754192486) (lf 106113677861009) (lf 106113677861009)) (node (lf 125907840344261) (lf 1026932871938015284) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526599) (lf 1103478675661520916) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887797105876965343236) (lf 3539325) (lf 101166478983210) (lf 9887797105876965343236)) (node (lf 10920688686960707141640) (lf 9150503878454858579992) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12249124504285601153036) (lf 9371954895824997842998) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 974899) (lf 1071950178057830442) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 1116987274916986924) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 1035937872303685672) (lf 12953460909) (lf 12953460909)) (node (lf 14967005335) (lf 9371972920119112007752) (lf 14967005335) (lf 14967005335)) (node (lf 14093884496544902529118) (lf 738665112659066888) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1302683) (lf 1026932874555457612) (lf 1302683) (lf 1302683)) (node (lf 96114251527134608588390430) (lf 9371846803936382615596) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862875) (lf 9371981937213971415130) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162395) (lf 7453232280287582666764) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 8191102056431446442020) (lf 4630814725)) (node (lf 15235080355) (lf 1035911484024356888) (lf 15235080355) (lf 15235080355)) (node (lf 12027628456416746422278) (lf 1144034160575987764) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500755017) (lf 134700241453078) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81605370723245044590002182) (lf 918817895927611416) (lf 909823887658270768) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 9371954879332323426328) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 8412634137495366893632) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 1103489673596534846) (lf 1728691) (lf 1728691))) (node (node (lf 84022336846697872777953286) (lf 136348502523956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387172460461588500) (lf 139652204838952) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1549304248956297288) (lf 9150566957436944203852) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 17249067201) (lf 7305703361494888349704) (lf 17249067201) (lf 17249067201))) (node (node (lf 14832279693) (lf 126458065109003) (lf 14832279693) (lf 14832279693)) (node (lf 140200551833775) (lf 8265123224305089069100) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332555800609) (lf 1117018059967381604) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326247) (lf 8781541968785162420236) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122439) (lf 3309929) (lf 909817290588504100) (lf 1122439)) (node (lf 94569074278532) (lf 864774695634239512) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 8265006136212335362102) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288167125515646877738) (lf 1103503965234642976) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1187857) (lf 105557411561483) (lf 999910180299456586) (lf 1187857)) (node (lf 3288719403) (lf 1026915279751708712) (lf 3288719403) (lf 3288719403)) (node (lf 1843407) (lf 9150593972437638709312) (lf 1843407) (lf 1843407)) (node (lf 17114800375) (lf 134705073422430) (lf 17114800375) (lf 17114800375))) (node (node (lf 1253401) (lf 116561117970443) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 136347495776296) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066955) (lf 1008926177526284378) (lf 122610245066955) (lf 122610245066955)) (node (lf 3449251) (lf 7453376393276635529224) (lf 3449251) (lf 3449251))) (node (node (lf 6375858207) (lf 1026940571136852058) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620231119024) (lf 1144008871808679980) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778806339) (lf 1103478674856214536) (lf 6778806339) (lf 6778806339)) (node (lf 3309873) (lf 7305793440084505690132) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3178821) (lf 882787997316579350) (lf 548899)) (node (lf 10805829785) (lf 1035953267681312868) (lf 10805829785) (lf 10805829785)) (node (lf 42336097181763) (lf 1144019866924613684) (lf 42336097181763) (lf 42336097181763)) (node (lf 1099004218327990436) (lf 1103490769752735756) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 900803498022609030) (lf 3449251) (lf 7305793449980110340134) (lf 900803498022609030)) (node (lf 1035927981531652230) (lf 8265006119719660945432) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8043708269824413548682) (lf 116560447225910) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718383) (lf 1103486373450989606) (lf 17114718383) (lf 17114718383))) (node (node (lf 3422724115) (lf 116559775629319) (lf 999907975236354118) (lf 3422724115)) (node (lf 1450033) (lf 1116992771199516712) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 8265123239698251857992) (lf 1728707) (lf 1728707)) (node (lf 1040507) (lf 675614716802023432) (lf 1040507) (lf 1040507))) (node (node (lf 101715094446217) (lf 109960223342664) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819259547) (lf 9371765739143089799212) (lf 12819259547) (lf 12819259547)) (node (lf 1810637) (lf 1144050659022061688) (lf 1810637) (lf 1810637)) (node (lf 3178773) (lf 7305577262904345001996) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3391821) (lf 828753601639006240) (lf 1597603)) (node (lf 2885984291) (lf 136348770959466) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 119860995244084) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941351) (lf 1103490770289606676) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 13758505101) (lf 3441023) (lf 882798991359115306) (lf 13758505101)) (node (lf 58826892337187) (lf 1035944472729141272) (lf 58826892337187) (lf 58826892337187)) (node (lf 14832738507) (lf 1035927976967716918) (lf 14832738507) (lf 14832738507)) (node (lf 811059) (lf 134701986283568) (lf 811059) (lf 811059))) (node (node (lf 1243006692703223812) (lf 14228185140) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1466419) (lf 116561923375144) (lf 1466419) (lf 1466419)) (node (lf 16577716375) (lf 9372062992111659581512) (lf 16577716375) (lf 16577716375)) (node (lf 141304358887647) (lf 828753600028393480) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1794203) (lf 1117004867103031372) (lf 1794203) (lf 1794203)) (node (lf 12953575583) (lf 8412634126500250615852) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862815) (lf 8486529217773582450784) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293467) (lf 792710506137124876) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 765702102512386084) (lf 13221568645)) (node (lf 1351717) (lf 774702702281457688) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 1117015860944044084) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500738601) (lf 1103475377529241626) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433745) (lf 1026904287253135384) (lf 104465953390654) (lf 1433745)) (node (lf 11068532857727317475340) (lf 9371972893730832941080) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1827023) (lf 1008922877649223744) (lf 1827023) (lf 1827023)) (node (lf 958565) (lf 1071961173174108222) (lf 958565) (lf 958565))) (node (node (lf 10256632915856606773254) (lf 900819990092513334) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578646) (lf 1117012562409111592) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52233044189267) (lf 1008918473831350348) (lf 52233044189267) (lf 52233044189267)) (node (lf 2105569) (lf 882806691161735176) (lf 2105569) (lf 2105569))) (node (node (lf 120956615032972) (lf 136353669906439) (lf 120956615032972) (lf 120956615032972)) (node (lf 35738356162593) (lf 9150566939844758159404) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457315872) (lf 1144040757645885542) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162411) (lf 999876090070286348) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3441003) (lf 1071946878650351652) (lf 1122313)) (node (lf 1026915284114751620) (lf 981868287690702872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745221) (lf 954873084379725878) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742765) (lf 1103478676735262756) (lf 7315742765) (lf 7315742765))) (node (node (lf 2214731785) (lf 112159514787880) (lf 130854232637528) (lf 2214731785)) (node (lf 3154468903) (lf 1144008871808172072) (lf 3154468903) (lf 3154468903)) (node (lf 15101173905) (lf 9371972915721065496640) (lf 15101173905) (lf 15101173905)) (node (lf 17114783975) (lf 6051162634893771505672) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143619768329) (lf 1035933476472012864) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925158) (lf 900814488306352172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999920078253801626) (lf 1117012568583372890) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178761) (lf 8781541966586139164680) (lf 3178761) (lf 3178761))) (node (node (lf 14966595743) (lf 1117012562409111563) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 116560446799924) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1103490769484300296) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 8781541973183208931348) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 8781541974282720559126) (lf 1204357)) (node (lf 123705863954585) (lf 1117018059967332363) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926681079912863791333380) (lf 1026930672914726964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616103) (lf 134699570495500) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 352267) (lf 3187075) (lf 909818390100131878) (lf 352267)) (node (lf 57727112241189) (lf 8043681219631762702360) (lf 57727112241189) (lf 57727112241189)) (node (lf 981897982089117834) (lf 8412697182392592056374) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958065) (lf 134701315325990) (lf 1958065) (lf 1958065))) (node (node (lf 10134659219) (lf 1008900883591462956) (lf 1071965570348154950) (lf 10134659219)) (node (lf 91880723694654925561987088) (lf 1026926274868150312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 117112149942421) (lf 9371927884122838220872) (lf 117112149942421) (lf 117112149942421)) (node (lf 893021) (lf 828750301493461000) (lf 893021) (lf 893021))) (node (node (lf 828750302635278484) (lf 1144024264971190283) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12752142490) (lf 8265006130714777223212) (lf 12752142490) (lf 12752142490)) (node (lf 69825364451407) (lf 9150593986731289870426) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326229) (lf 666609717644263436) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 3178841) (lf 882793494874718240) (lf 1409359877)) (node (lf 6644097059) (lf 83566373699608) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172896167502018) (lf 14227947572) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846502) (lf 1103472078725873686) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 13758734477) (lf 83572212170776) (lf 93465468403754) (lf 13758734477)) (node (lf 10994736873683535806474) (lf 8265123213309972791320) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13758931085) (lf 1144014369366818870) (lf 13758931085) (lf 13758931085)) (node (lf 2007267) (lf 1071953476592713776) (lf 2007267) (lf 2007267))) (node (node (lf 117108257235091) (lf 123154362794036) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388643) (lf 112157300195368) (lf 12282388643) (lf 12282388643)) (node (lf 135254830104726) (lf 1035944476218802252) (lf 135254830104726) (lf 135254830104726)) (node (lf 1153061708850118878) (lf 747672310840082440) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10805797013) (lf 123159530176519) (lf 10805797013) (lf 10805797013)) (node (lf 140200686117047) (lf 9371864818334892130348) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202699612367) (lf 1035951066711900256) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244321) (lf 101164465717260) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 792723700276658212) (lf 11074183301)) (node (lf 29140078370853) (lf 8043555118842196099096) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486189767) (lf 1144039658134208564) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196222757367775272) (lf 1103472079396962336) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1695883) (lf 83572212711448) (lf 107764488273988) (lf 1695883)) (node (lf 95119232770189) (lf 94561490010152) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1117009268706312256) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 134703328591940) (lf 2007253) (lf 2007253))) (node (node (lf 100615985504407) (lf 1008906381149601846) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091751) (lf 123152416636968) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 9150611993433217990732) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 999900281473581064) (lf 3187075) (lf 3187075))) (node (node (lf 2214846487) (lf 139652204838919) (lf 2214846487) (lf 2214846487)) (node (lf 175926222913568) (lf 1008900881645305900) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321377) (lf 1103458883646619656) (lf 15101321377) (lf 15101321377)) (node (lf 3309867) (lf 720657311219318804) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79791760533807327459983364) (lf 3244399) (lf 828759099599880230) (lf 79791760533807327459983364)) (node (lf 30239724216359) (lf 83569997676568) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512069) (lf 900819988146356278) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 1103490771363348516) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 125353386082344) (lf 909831584239665214) (lf 10805715085)) (node (lf 7449468967) (lf 112155286732840) (lf 7449468967) (lf 7449468967)) (node (lf 1646737) (lf 9372062987713613070400) (lf 1646737) (lf 1646737)) (node (lf 16577781943) (lf 7305541231908302716936) (lf 16577781943) (lf 16577781943))) (node (node (lf 48930482233365) (lf 1116998268757737483) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653868811560468630) (lf 1008900880973856812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 123159530258528) (lf 6510321755) (lf 6510321755)) (node (lf 3293449) (lf 1071931485487562760) (lf 3293449) (lf 3293449))) (node (node (lf 12819095703) (lf 1026943867054456843) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 1035927976698888244) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 134699302060040) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 999880488116797460) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 548869) (lf 3309887) (lf 828753600967917590) (lf 548869)) (node (lf 53330676293663) (lf 123152416636939) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624729795) (lf 116561117970484) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 1103469879031496716) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 110510650499205) (lf 3359091) (lf 891813892429758502) (lf 110510650499205)) (node (lf 88859811120685952419553286) (lf 954863186761662488) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 8412634131997808754742) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 1103512761596231716) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187977) (lf 126453166161960) (lf 8781541999571487998020) (lf 1187977)) (node (lf 16040468655) (lf 126450682724392) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 981901280421822536) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264583256) (lf 666607517547266056) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 84122774184073) (lf 116561655423048) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565532897432) (lf 7527091331768779194412) (lf 105565532897432) (lf 105565532897432)) (node (lf 14832853197) (lf 1117018066141511780) (lf 14832853197) (lf 14832853197)) (node (lf 3293453) (lf 6051198665889813790732) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335431) (lf 3342663) (lf 828753601236353050) (lf 1335431)) (node (lf 12953329809) (lf 126453166194790) (lf 12953329809) (lf 12953329809)) (node (lf 125907840311491) (lf 116561923375156) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 1103472078591655956) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1663115) (lf 3441021) (lf 792726998811541546) (lf 1663115)) (node (lf 57727649128485) (lf 954875281389748248) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551661581) (lf 8486511180285328752694) (lf 59928551661581) (lf 59928551661581)) (node (lf 1007735) (lf 134701583630378) (lf 1007735) (lf 1007735))) (node (node (lf 14161207443) (lf 94565113888779) (lf 122052770775128) (lf 14161207443)) (node (lf 11879702701) (lf 116561654906920) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 8486529204579442917448) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17181868252) (lf 6493992579054663139336) (lf 17181868252) (lf 17181868252))) (node (node (lf 1270031589404983306) (lf 1008918473160097803) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 69823350956087) (lf 8043681230626878980140) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913288357382577569822) (lf 9371972930014716657754) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293463) (lf 738667311682322444) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 999887085186564128) (lf 4630618117)) (node (lf 15235063971) (lf 981868287690604568) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167501956) (lf 1035947767908483124) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755045) (lf 1103486372377247766) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385055) (lf 83572212269080) (lf 101166881767472) (lf 385055)) (node (lf 783720904639398026) (lf 8412724187497681911832) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 954875284074102848) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 16443179096) (lf 2023603) (lf 2023603))) (node (node (lf 14295408773) (lf 126453166161972) (lf 14295408773) (lf 14295408773)) (node (lf 1387172460461703204) (lf 126458065109032) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332287234073) (lf 8412697194487219961932) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249067257) (lf 828755799051681800) (lf 17249067257) (lf 17249067257))) (node (node (lf 10805747853) (lf 125358553464843) (lf 10805747853) (lf 10805747853)) (node (lf 17114325175) (lf 116559776137260) (lf 17114325175) (lf 17114325175)) (node (lf 53332690051161) (lf 9372063005305799114848) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227943) (lf 7453376395475658784780) (lf 3227943) (lf 3227943)))) (node (node (node (lf 188423) (lf 3539301) (lf 101166076461092) (lf 188423)) (node (lf 88253503491431971867082756) (lf 9150359763266782461976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 139646433312820) (lf 1646665) (lf 1646665)) (node (lf 58830516477995) (lf 1103486373048336416) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695903) (lf 9328558120) (lf 108864000032838) (lf 1695903)) (node (lf 95119165653132) (lf 116559775629352) (lf 95119165653132) (lf 95119165653132)) (node (lf 1695949) (lf 8412724209487914467392) (lf 1695949) (lf 1695949)) (node (lf 8523800679) (lf 134703731245130) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282159251) (lf 900825487650652224) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669463) (lf 1144039658134208552) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584816600607743361050) (lf 1117004865827848268) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3318163) (lf 7305793433487435923464) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 1008926172627337306) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744801) (lf 9371972904725949218860) (lf 141300197744801) (lf 141300197744801)) (node (lf 1859683) (lf 1103472077786349576) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 792714904183635988) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548875) (lf 3506497) (lf 101165136805910) (lf 548875)) (node (lf 10625612834976808763408) (lf 1117015862219309152) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15235375299) (lf 1035933474257109044) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 134702523580428) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7379382255801213173892) (lf 3375481) (lf 101166210678822) (lf 7379382255801213173892)) (node (lf 819750800901554310) (lf 819738702179123224) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 1008922876978135094) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 101166210785318) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 136348770959400) (lf 909835982286176326) (lf 1204243)) (node (lf 12819226791) (lf 900819985864507432) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 116561655185480) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315284664) (lf 7231799291609604079624) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715094462601) (lf 1026930675532202056) (lf 101715094462601) (lf 101715094462601)) (node (lf 1116998273120780440) (lf 8412535047308448284716) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1843421) (lf 1144040763417411686) (lf 1843421) (lf 1843421)) (node (lf 3260687) (lf 828743704692031500) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3293515) (lf 101165405372442) (lf 1597579)) (node (lf 8265006124671624741008) (lf 1144040757645852683) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125908377215173) (lf 112157300195380) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526567) (lf 134702523645972) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 999900283755282474) (lf 81000834017446539126980612)) (node (lf 10920940888539839889416) (lf 981901277200597016) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 100344827939107644646129676) (lf 1026920777712959542) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007715) (lf 134702523875376) (lf 1007715) (lf 1007715))) (node (node (lf 29138736029715) (lf 1144008872681259052) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686289) (lf 109958276907048) (lf 11879686289) (lf 11879686289)) (node (lf 14161600663) (lf 9150620998433449492552) (lf 14161600663) (lf 14161600663)) (node (lf 14093884496544902529086) (lf 8781388844198808289288) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14698143899) (lf 1035940071326973963) (lf 14698143899) (lf 14698143899)) (node (lf 11732696719070564040734) (lf 954875282731925548) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 17114603743) (lf 1117012562409242714) (lf 17114603743) (lf 17114603743)) (node (lf 3195163) (lf 765688908372852748) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3162463) (lf 747687705076613156) (lf 9463472261)) (node (lf 12013887651) (lf 83569997578264) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 1026943867054456884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 134700241584150) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187979) (lf 116558434197528) (lf 96764003287088) (lf 1187979)) (node (lf 24741897609229) (lf 8486529178191163850776) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 918839884214009920) (lf 7449862223) (lf 7449862223)) (node (lf 1108019663920054450) (lf 134702925807678) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10256524826167014998022) (lf 136348770959412) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1499191) (lf 1008926169741606952) (lf 1499191) (lf 1499191)) (node (lf 1549291054346862616) (lf 9371927886321861476428) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 2105593) (lf 792708307113869320) (lf 2105593) (lf 2105593))) (node (node (lf 87971266199692) (lf 14228185194) (lf 87971266199692) (lf 87971266199692)) (node (lf 140200551833759) (lf 8412697176895033917484) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348696) (lf 1144039658134257764) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408169) (lf 909804096448970764) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1237127) (lf 3342697) (lf 8191264186018032074788) (lf 1237127)) (node (lf 125355869642914) (lf 900803493190074392) (lf 125355869642914) (lf 125355869642914)) (node (lf 57730333745223) (lf 8412580088802280210486) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288176132714901618730) (lf 134700912672800) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1140957193) (lf 105562444922920) (lf 111063023288394) (lf 1140957193)) (node (lf 3288719399) (lf 1035922479140667432) (lf 3288719399) (lf 3288719399)) (node (lf 15101173961) (lf 8486529200181396406336) (lf 15101173961) (lf 15101173961)) (node (lf 16712130791) (lf 134706147213416) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619768341) (lf 116561118584896) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 1144050653250650152) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 1026940576035799130) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 891787498916200456) (lf 3514795) (lf 3514795))) (node (node (lf 10805829787) (lf 1035947767908483083) (lf 10805829787) (lf 10805829787)) (node (lf 1153027620231119008) (lf 9372062976718496792620) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181492323) (lf 134702523547656) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 882786897804951572) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 891795195497594902) (lf 77978150488493595035746308)) (node (lf 12953329823) (lf 1035953265466703883) (lf 12953329823) (lf 12953329823)) (node (lf 55530505183301) (lf 116561654906932) (lf 55530505183301) (lf 55530505183301)) (node (lf 134155788124324) (lf 1103492968776024076) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1138699) (lf 3473785) (lf 7453376409769309945894) (lf 1138699)) (node (lf 8486322024707295297670) (lf 8412580072309605793816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927853687049044106) (lf 1117009268035223606) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1144045712428351662) (lf 1103489671985922086) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5570207763) (lf 116559775629323) (lf 108858631192646) (lf 5570207763)) (node (lf 35737416622125) (lf 900825483422728232) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728659) (lf 8412697192288196706376) (lf 1728659) (lf 1728659)) (node (lf 1007723) (lf 675614717875765256) (lf 1007723) (lf 1007723))) (node (node (lf 101715631349897) (lf 1117002667811340360) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819194011) (lf 7527136367765052981292) (lf 12819194011) (lf 12819194011)) (node (lf 1826911) (lf 8412724223781565628506) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 7453151215494289850380) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 765699903489130528) (lf 7158066364012550996100)) (node (lf 3422855203) (lf 139646433312779) (lf 3422855203) (lf 3422855203)) (node (lf 117111747289221) (lf 123159530176564) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143297191) (lf 134700107235348) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 3473791) (lf 891806190613872682) (lf 112711552868493)) (node (lf 10994466657705893576714) (lf 116558433959960) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13758980237) (lf 9150620988537844842550) (lf 13758980237) (lf 13758980237)) (node (lf 679987) (lf 96765278355504) (lf 679987) (lf 679987))) (node (node (lf 10182836929063844724740) (lf 14228217908) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 981896874993221672) (lf 3691421747) (lf 3691421747)) (node (lf 16577519767) (lf 981901280690257996) (lf 16577519767) (lf 16577519767)) (node (lf 141304358887615) (lf 7231871349203642138632) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10671579283) (lf 1144026463994478603) (lf 10671579283) (lf 10671579283)) (node (lf 17114341567) (lf 8486421102795223040044) (lf 17114341567) (lf 17114341567)) (node (lf 14967070927) (lf 1026943867457142880) (lf 14967070927) (lf 14967070927)) (node (lf 3326235) (lf 792710507210866700) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 765702103586127908) (lf 10000375941)) (node (lf 55528088969251) (lf 7379472332187444281368) (lf 55528088969251) (lf 55528088969251)) (node (lf 13490512067) (lf 1144037459110920244) (lf 13490512067) (lf 13490512067)) (node (lf 57731139051561) (lf 134702523695130) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695889) (lf 1035911486239457304) (lf 104465953521726) (lf 1695889)) (node (lf 11068532859376786243596) (lf 1116976278525526040) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1958095) (lf 1026937276158738496) (lf 1958095) (lf 1958095)) (node (lf 958517) (lf 1103490773510832196) (lf 958517) (lf 958517))) (node (node (lf 87421443301523) (lf 116560446799879) (lf 87421443301523) (lf 87421443301523)) (node (lf 11437512780695877238806) (lf 1144034160575987752) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52233044189259) (lf 9150593979034708475980) (lf 52233044189259) (lf 52233044189259)) (node (lf 2105537) (lf 891813890416492552) (lf 2105537) (lf 2105537))) (node (node (lf 120957017686156) (lf 136353670029432) (lf 120957017686156) (lf 120957017686156)) (node (lf 175926223028272) (lf 9371927868729675431980) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401323098144) (lf 9372063008604333998182) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3195179) (lf 828744804740546580) (lf 3195179) (lf 3195179)))) (node (node (node (lf 22541129293829) (lf 3457387) (lf 999889284209819684) (lf 22541129293829)) (node (lf 125355869642884) (lf 1008889885857579032) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166948361) (lf 8043681236124437119030) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693645) (lf 134702523777060) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473609) (lf 14228185128) (lf 122058139566174) (lf 3288473609)) (node (lf 4228243499) (lf 100059182432296) (lf 4228243499) (lf 4228243499)) (node (lf 1679505) (lf 1035933474525855808) (lf 1679505) (lf 1679505)) (node (lf 2089207) (lf 6272523563778688778248) (lf 2089207) (lf 2089207))) (node (node (lf 48930482233367) (lf 1035933476740448320) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653869361651925142) (lf 918828887084269612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990912328639266970) (lf 1144034166347645018) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211529) (lf 909801897425715208) (lf 3211529) (lf 3211529))) (node (node (lf 10671579287) (lf 1117012563684425818) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 981884780365135924) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 1103492968507588616) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 909808494495481876) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 909809594007109654) (lf 1335429)) (node (lf 123708011454623) (lf 1117018061242564708) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953940559313576148996) (lf 1035937872303685684) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273252903) (lf 1103512759985618956) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 614411) (lf 3219847) (lf 909818391173873702) (lf 614411)) (node (lf 26940786663433) (lf 8412616101106624823320) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 981884781439172662) (lf 1679437) (lf 1679437)) (node (lf 2105521) (lf 1103512761730449446) (lf 2105521) (lf 2105521))) (node (node (lf 10403094675) (lf 1008900880973791243) (lf 999910174259609674) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 1035933474257109032) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330671253) (lf 8412724213885960978504) (lf 121510330671253) (lf 121510330671253)) (node (lf 1711434936395595868) (lf 7305631303900850290696) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 828746454143238280) (lf 116561923858508) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12752076954) (lf 8412580083304722071596) (lf 12752076954) (lf 12752076954)) (node (lf 69825364451359) (lf 9371954915616207143002) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162391) (lf 8781316788803793485836) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3227993) (lf 891800693055733792) (lf 2483101701)) (node (lf 6644129827) (lf 864774695634141208) (lf 6644129827) (lf 6644129827)) (node (lf 7822338331541218279556) (lf 136353669906484) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1071983720075411622) (lf 1103473178237517846) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7527046280383705464964) (lf 774702707851493400) (lf 855785096081817648) (lf 7527046280383705464964)) (node (lf 10994736874783047434250) (lf 8412697165899917639704) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14832738445) (lf 9372062982216054931510) (lf 14832738445) (lf 14832738445)) (node (lf 2007251) (lf 134702926594110) (lf 2007251) (lf 2007251))) (node (node (lf 14295408787) (lf 123154631229492) (lf 14295408787) (lf 14295408787)) (node (lf 12282388627) (lf 1117004865827602472) (lf 12282388627) (lf 12282388627)) (node (lf 135254024700054) (lf 116561923620940) (lf 135254024700054) (lf 135254024700054)) (node (lf 1153061708850118846) (lf 8191102041038283653128) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10805797005) (lf 123159530496096) (lf 10805797005) (lf 10805797005)) (node (lf 140200686117039) (lf 981901278542774316) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114587343) (lf 9150621011627589025888) (lf 17114587343) (lf 17114587343)) (node (lf 3277089) (lf 999900281742016524) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221666949) (lf 3375461) (lf 8191147092427720228900) (lf 13221666949)) (node (lf 55528357437477) (lf 8264916047727113371672) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503794375) (lf 126450951569460) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757233557544) (lf 1103473178908606496) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1302663) (lf 1116976279532273688) (lf 999906881764573252) (lf 1302663)) (node (lf 97318390243469) (lf 819749693805658152) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 1144030866470584384) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 134703462678598) (lf 2023543) (lf 2023543))) (node (node (lf 10671562903) (lf 1026920777309929483) (lf 10671562903) (lf 10671562903)) (node (lf 105015777091735) (lf 1117015860944044072) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 9371972922318135263308) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 101164197412872) (lf 3195139) (lf 3195139))) (node (node (lf 4228128799) (lf 139652204912766) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389105) (lf 9150593961442522431532) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490593) (lf 1103463281693196296) (lf 141302345490593) (lf 141302345490593)) (node (lf 3375405) (lf 828753600833699860) (lf 3375405) (lf 3375405)))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 792724799788285990) (lf 79791760605864921497911300)) (node (lf 56628540153895) (lf 1116976278525083672) (lf 56628540153895) (lf 56628540153895)) (node (lf 110514274869385) (lf 9371846809433940754486) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438324327) (lf 1103492970386636836) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879456909) (lf 125351036780555) (lf 104460584681534) (lf 11879456909)) (node (lf 7449600047) (lf 14227505192) (lf 7449600047) (lf 7449600047)) (node (lf 1843345) (lf 954875284610973768) (lf 1843345) (lf 1843345)) (node (lf 2023607) (lf 630578720528236552) (lf 2023607) (lf 2023607))) (node (node (lf 48929945329673) (lf 1116998270033264704) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719513) (lf 1026915279751774252) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241869901) (lf 1117015867118256224) (lf 6241869901) (lf 6241869901)) (node (lf 3326217) (lf 1071931485487693832) (lf 3326217) (lf 3326217))) (node (node (lf 14966579351) (lf 1026943869671735392) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 100062672109620) (lf 13356277955) (lf 13356277955)) (node (lf 1035953273856082082) (lf 1103512759717183496) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424567) (lf 1071938082557460500) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p40275 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dc265861f25354a86066878d0ef201fa3c9c79301994a7e39583ae829f01940ba814e891f1994247529d869e0a3a94dc2ab08e61d8e0328762a5331e24066427784ee0a12444c8a511121ae294bc065053600fc03d52958ef21faa949c17501ea0a7c17787caa5230194020847900f94a3e1ea8322a51b1cac34551f7817a0b9a3e5c0652452214c3e58283002200148fb522980ca1df43d39228a43f487c143528b80ca05d40a952898e560eb2402c87f10094a1e91187b08fbb214c3ee4819911a2062942c26f04e64a0e12182e4a503047490048279012209a93fc80710a61ed290dd21b019949f602c82dd24f7090c136478b8f16033293cc0ff066549de920820ea4eb0cb4172527383260e42938c06501de02ac03e926f8ef21e12936c1190299477e03891de856f027415b52578da6495a935c31907b949a691187bc8fb721fc3ed526781fe0b7c1995265825a0742931c8931019498602c81d4a4bf0c0c147525d8e0a496e38f8891114a228a3e8c8850fa1477e18191dea4b346442e852578dc21c12423c8a5108d495633e863ca4a719f43504893912a224a928c7910199493e2f4924d8c8e4502457c8b1115e47223cbc797113e1dda925c10303160232924c4d701d5491e27185c2a40301bc0fe835f02d51f5e15c80cd24021f5a3eac89d0fa9491607d808ca48708e431182888f8f22343e352418f7a1de64468778a3cf01a414f91e6a47f019c0a7523d82ea083a90ec067243948ee36b8347238e1c123f4c7d70fd20c7a8f3c03d00f51e0e44f8782a287479c18f47738d721c7c8a188868e631dcc39852398da61dcc8e452378f8a48d644f87d6a43f487c3e3522d80d248b290dc789113a1e023e1c0f305a20c7a3b5c04f00a207523b3c827019a1dac3c9475d8f861f2c3ae87670eea209490d52338f1a03323b1c0cd0f121e343ae87630eea208490dd21b00fd48c64468820a45f1f2c4298824a45b08e4142522b87fa1152914c07b00060532913c7830fd3227c3f45225814e13440755221a4420332911c88d0f4548863d1921f911a1e3290ec0cd0f1a1d8c3d1815486430c843f6c7670fd9486e003844e8f3f22743cf521980ce00fc07a8175242f01ec8f2c0cd23ca1dd290ac30f242701c41ae828ea42321fc3d9520f88fa1102906c81d0f7147ce8f987c2a417078c0a65209861e0de2903c89d0f854816036808c8f5f227c3d7481d913a2072901c0cd0f5e480644f878aa3ff1ee410851fd81a60cca8fdc0cd0f1a1d8c3d1814ea3f304740b547a58f4a21fc3e451f7829a01ec8fac79f23e722743ba51f1913e1e5a8f7c4810a7145b6053916ca3db1d9c3e551eb916621ce452887284ef1f2c06687670f2109be137801f04ed47a611c8282a3cf03343f391e5913a1e228f1c3050d414786038830f23bf0904147409380da024a8eec021006a09b28abc05522ad476e37391d98e5e1dce45787731143228438f51398dc244e28ebc7490d1a1cfa8eac6ff06fe058419e837690031b7421585910a411dc63b88800a3a71b7438751d18496093436751998b2a46628e7c6dd0e4d47360b08378a3971b8c3268702a3931b848d851c791221fc645287f0a38b13f4075476d91261db440683d6a3870c541eb51b58e3e174c8da88a287031bcc36c875307021c3a8e0c6ff0e171b643a7870aa37f1b641c1874f0e1d46f61238036a377090c02c8270a3731ba439851b784160f623fdc8b10ff546d64528856a3671b7428585930286148a8d8c7150e6146be45788b10fdd46b62c98726a2df0d243f9c71f22de1fca383c6d30e0d46ae3a991a89117222c35c47ab8dda1cfa3b7c76f0f5521164588844a3531b6438551a78eda1ffc1aa51a5873a0e7c1a082c6a34722543f951a187e2467e198832901d546762ca80b50452074a8cdc251061a0b1a8ccc227016a074a8cbc309058d465600b8815113a1d6a8c9c5cf2323224c44a88588c231b6c308470d8e8e1c328c7c6e9074e0d4a8c6c01d006610fa8c5c24504860e828c4c39d0742461e052824306160b1a8c2c3b70739460e299852b0255460603681050119178e20385e2a2ff029c26c8407093945f618f87c3113a1f9a388c6f10e21200e44e8802a2f71d34393517980e61bec2325177904645d643f87a4a2e703740718036a2e31c7c431916f912a229a123c245048e1b3a29dc6fb0a7601cc26c8464a2db136c24e516b8de21c2a8b4c4e301d5459e36186c90a791c4e3a98712a2cb16642e95163820601b40cb808c909f227442751618db21c4a8afc06d020a02422f1c0a709b212522a0c5410d8a14ea2f0c5e30bc21c9a8aec5db0bb21c9a8adc53d0a761bec8ac514d814e10048a6515989a601cc23e83ff08c9455e0368107090602428aac1f50bba454e26a85c2a2a301b4269848108c9453e03681070906023a8a6c4b309a212528a5c71f07ae228c452880aa2931b942a48706a28f165439351458afe1c6424486730ac21c7c4229143916222828a0c6d30e0a181c89fc89110c32294430513d85a61c7c3f18885115144ee38c857f0912159a27dc57d0ac513a627484fb01d544e6382872f226f223c89ac8b1115d44ce36486c50c8218ec188828ea2631b4c32c85450e1144be36986e50e0d14462878511006d44b636987070d5a0d1a895c24906120a5a381c6d30e05) (ReplayFast.packedGroup 6 0x1e643c2511fa246133c88f53398eea4cde3cf9312a66b0d1c3f8880b07ad4cce91f91750ec94cc62698500a65f1dd48f3532d87fe10fa934c5cb042249a491f517d85de18748be8284a6570a14994c7cd104e11428ffc85d23fd4c9e0ca9204a64b4a1c0d452a7a54e1e52991c1350f371e6c3b253218fda0c8a98fd1f323d14c7635c87eea637014c9025243a4861f6298cc3e1070d4c5e37b873ca62b04740b5531383c6046491f53118bd24502987c313261b1384075530b808602aa984c42d0c214c1e24092c2a60b45d491f53038e760c4c1e85301a2e2182a97fd1e90f4a482a97ed223029d4bee055800505714be61ff8440a5ef040425e80bea5eb0ffc22152f38f0a4bc6911923e8fd30bb411a87e905714bbe38f881107b14bb620284030d9d4b5e03d91f524151cde189873707a14b3e3a586f70b5e1cf295cc07b0eea4a9e3cf923ea5471fec3f7529b8206064494cc05124094a4e0858500a51f20e4451528d8f0602aa938c7c922ea0552921c7c723d148e60ba920aa45f1bfc1be47b38dfe0dd21bdc1130f650dce1b986c706f548ae917844ea43f00ec055521b823205523c6c0710f194866267928ca373026490d427780d209da8b5c069243d1cc638a8730a273027c94d48b185de4a8a3aec06b0eb922b60ee92188a7714ec29e47b385ee1eca455c2f1251d123e04f848e915301ac92148a7898e48aa452c7152471227e04c9270913b1c5489c47118db21c4244ac1dd25ad223603992b8829f07740a7488b83ba4a4a443c099254d221638a91b880ff019403f407b80ca01ea040c065010101f6032807c81070194041466f8e2e19ba336c7170cd919ae38b866a8cd31c5c33445658e3215922b0c7190ac1182636a86088c171b5430541a78136069a141c069050502be04c80ae8163026405842bd813a0af215cc09d057106a604d81a888a301ac228444f80d6113a055c0990155123604f848c889b01ac226445580d61152229c06b08a50a260348288850b01a4142428780d20a1a0aac06702a90546033815082a7019c0a9414d80ce0532245c09f091502b604c80ac86971b5c1a543498dae0d221a6c6d706990d1e36b8346857f027415f47058da61c12396c7150e59159e38c85668ac71c642b144fb8e3213ea384c6d30e111cbe38a872e8e671c5439942bb813a0aea306c6d50c19181636a86048c0f1b5430348838db245aa046c06f011922060c692ce90f7225444547ff912a1ffa431c89510c521de4528886906b229441a47e1914a1f823b0c88d0ec120fe446883e8f3322343cc485d913a4a623adc89d0eb520a644e887a902722744144811902620423fcc8130ff11f9640987e48fa7204c3e9485b90ba216a426c85d109920e642e883890e3221443b4869910a21a241bc885106d219644288648d7322c435c4809916221c2284c8090a1121fe404888290df202443748439012210a40dc8091035214e429888090db214c436485190fe2142420c87f10811efe43f87be8ebf227c3af4817913e205a3e0c89f0f811c7e456871e914722ac38f488791461c7a41dc8a90e3d1da6453871e8d73221c35c45099076142200bc769002d1d963b280168ec31d8400b475f8ebe005a3adc75b002d49de07a806524ed47a603491e8a4170464033920aa577076c95d52eb81f6013c902525f80e2497a925c06d2495474e37891d2a33702948cd5197814a465a386c6d90e191c4e36c8712892b029c24a40bf814202fa309c6db0c250a3e038828e892f029c24b449b814e126a14bc071052d0a4e0388292852301c4148429580e20a52163c0a5058d148e36e852288cb01cc232416b80de05aa047c06d011d025603680948c2f1b6c30b46158db61852294c6dd0a51149636e85248a431b7429045278dba149a048c06d01211c3e36c870ea503062494046ef8dde1c2a8afc05322bd44ae038912aa5d31d2c39352e786264922972c06f03e206340b55277a4ee01ea8fcc1f100de06148fc52bb81364aea3f1c8850fc5479e07b91e6a5c701bc0f8818b02d54b8617880f907aa0c723d1c06f03e2062c3d147b3813a07943d981a6a48b013c0379244841f03e4107526d83ca01a41a8926c8f671ecc15f52df8b861f6e28985768f671f6c3d952dda452201e42988069063202441852db80a64602046c05101191eb644e87aca5b3026407982d1008a02aa96bc11102de053296ac0a303f64ada969c4810a7d4b461309140a59f01c40f8836302d54b360f880eaa59700d422252c9848209ca963c15902551e3e0af853e8b43117c29f40cd819a1e3c43f88510b41453e02a914ea58b0c3434b52c380da014c048455b8abe156c3b952c1809e458a95fc78f019949160c79244a57b014c8b152bb8226069a95cc10d09a603aa95bc10d253b1354075521ba43602ba3d1c16b003a492a046c18701191e6e43f879a8f1b019406680650f1a22343d1929d0299083e1ea820ea56b20743ba521fa43e03328f4c2f523d14ace0c08210a563043495652af903e20ae44f882aa55b029418080ea8933029c24c478980ca03343c4889d0eea01fc0028276a5570cbc0754821819a1e243c6889d111a1dd4410807d000e113224ec0a709394aa6038830301d51f2e1a887caa54f00ec0574791819a1e4442988810d154a6e07b84c525354a9605982e8a547)) (q (ReplayFast.packedGroup 6 0x527e3678251074152761208290a93704241f48332a93313241fe862308a9525e3118452a92b125c24e858727d5524e04f84c710b95246155908ea91f0bec0f69232a91b05e40a9548b81fe0b6c05f54898dce1cbaa43c109290b07cc0755483821207d4075531b82064c6aa40c3d9101620343f88893225922be457888ea8ff193489490a30c46445aa3ed13f0e0951be037946ea8f717ac3055479a8be03ac05183a0a8e351c41c75477a4b644baa38c6f103e651c2a3ad3a5089951ce7cc81791f0151c61178751070e1c3aa37c0730a814ad695a8452a8db1574245546b80ba0522a34c1e30232069aa33c3050665519642d88a2a6bf03bc01d85dd26be1402a31c04b026951863328688a8bf029418580eaa8bb45347cb545b861e0a3aa2cc4770a9d1e5e23b879700f9515e08881191f051e5e3cb8134a51b4a343bb51fb80ce47eaa2ac7af034d514e0f192f10f62069aa28c061006d513e11a82cf056d51362fd86fd0d9d02de05b82e4a897133430d844ea89303a406b8291003e02429fac4d927e948860ee922102a5511e33583a5288b0acc1cd544381fe02faa20d1a3101950fe1d8833b073516762ce86810e5950f62ca80bd03ad50ee89a872ca87317a430348b990b622e2a1bc6550e05473e3a987269457162c29044ab895628ac3a791cea86314843648610a83f0c2c1e854058a1a148250bc6d9142d4fd62038464a7ab1814517c86310e9289605e82e890671ad43054447906612ba21ec43d0042111a50bc74f0e4d280e08080be93df100421f49cd866e1fe41a349938b3215f42e849058b0a143429144ab932622449fa8a2f24ae12ac4828a16932712ac50b8873144a236633893ce895712ac50187550956280c9ea93d88957264c4488847106a236425589cc935f161c05e81b503a912ae9fa8a2f0136027c04c941f280a501c4f785850a4e104c21a84ab135d507e2bd857d0b0227bc4d7850d086a149a4c9d43113264fd451786e1283e280c2a28706a86b1bfc2a154338dfe0ddaa18c8d9139a50be217942d8a161492a15c42f0a5150a633e85970e59509e19b83a706a9509641d942390e219b2a10c6c90c2618440308403087d507e46c89cd283b162ca01c50b0a454f9640487de91b323644e649058caa24124a2c59723912366a0e89ef0a1a4f942bd88d9135e160450181b50b5215ca46cc945028623649f2871d025a027c04e9402a83b4f9438e812d013e02742bf89af139a050c46c89452807507444887f110e60d2435a9402a83b4fd451786e10e0e152c9a28992a7cb4f94501858f139a506e36e9416a8331bfc0b08376a82f1d543935415874a0e729f2d3e5139920ce4048832a7cb142c9f2541388261482a08c6ff02c214f29f2d3f5145e1b842c9814311b21524383889910b6173c2cb859927ca27baa07c42f0c2150362fc8036a817142ca04c5930a41501e2cc8564a80b026c04f85030a1a159c4f754038cda2892a00c51327ff16249f253fd8dc21c1a9fdc8910e0d4fe63ab8726a7ef1aac38353f58e92473a9f9c4130c094fc60a38526a7df17e42fb8036a7db06d49f5c5130ae54aae19392aaa7d31aec39353e78d7e1c9a9f2c1b50ae54f8e34a80eaa7c31c1c114d26307b10866114821901d54f7e0a18522a7bb21c441d53d58b1627328e7d1cf27aa16544d7867314494f6e1d283d8a7ab4f542bd91cfa39e27329eaca250e2e026c04f809d27aa4f6c45188a1109a202433686b30ace16244f753db8136027c04e86a30d4a2734336858510f227bc4268566a7ab4f545128717114220249e78a1727b31b6c39353d78e3e1a9c38353d58dae25129e9c30d27a3090c16353cf813e02749e253cd912621d29e5d25b0e0d1ce639c839ca793224c38353c789aa13fc07553c58bd619b29e1c7590e4d4f0637b8744a77f01a4412923123da48cc0068284a77b027c264885ca777028407e80eaa773161c2bb53b780ba09ca9dac3fd08e64ece22792b5a56a01fa9d8c1f502164a72453c067114e45dc0aa53af8086019c07880ab112a1e7c3c053ad8db609ca9d5c04101ee0aac23c807ea753163c0eb53a7808211b422793a5a56a01f29d1c5b72743144c2b8539f831205aa9cec6cf048e00dc2fb8274a7370f540ef9276a73307a41a8814ca72f144c2c185a90ae14e560d1816aa5f71e0c91a92fa8fd30b2c3f4539383e20f9411753918c5a18cc367538fa5d6073a204c40b08121b3a8f9d1f3050949b61a8926d0f4a0a0a9c6d2ed087d4e2e22f8ab4a713072c9a5538789a611929c2c1490b26074a9c1c50b0a414e06349873ca6ff0c1408483e506654df68c58272a6f708cc94b91f305054de63ab83ee8fe71fcc1a5537780de07f4075537587be0cca9b9c5dd045d4dc637b874b0b5e1d029b7c07d26db49bc056536b83fe05aa9b4c105264d4d9e0c79201003a4812993c051264d4d969a783d0a6c7488c0a95361831e4b6a966c06f25994d7e24f80aca6bb0be4919535b82124d662f08500a6af154c0d453558e9a1cfa9a9c2f70f5a1f549a88011057d4d460f281a6a69f0cec1d0534d876a03aa9a5c69f0e4d4d261828201256d4d1e1009168a68b142c400534387ee1132973c1fd00de4b9a9a0c211015a1e0c3dd533fa5da110a99ec34f050d0dc61b8836b0d9d4cee177861d0d0d45a61899168a247) (q (ReplayFast.packedGroup 6 0x344038806d1ef23cf47fc850108d6187c24f8f6909663ddc7f08a29142a10d44e54ff98c8656ba7a8c5eb0ce2181a47ec6432b2601c403691270d3a23f47a08f510532242c2a28f7a91fb095423795ab053a3fe4485865311fa56c62fa8612ab5701c40368f3ca24f119c07180d10a02449c34f95aa9ff3187c7fc4a158c9a194c50a55ab80da16543938dfd08de37e2ac1c6c90d8614fa893c07100e618fcac9806d224e242c51486512af7560c7a0512780e201cc31f806d0a8a51fc7bd8f3d1ff30a74481482fa77a1dd2331c2fb0f95190eac986430cc63f8c4178ff58a8a275c7f7c6fb2b213f8e23380e301a211b4238910b224e140424f84b31fc24482331c07100e618fc233847b08f211cc331482f80e64454abe86fb2b15198e07180d100e63b7c88185010d3255ea321c6432b76119c07180df01a201cc331882f08f611e47f18edf220640fc2808193045e12ec9fc4fe381ea11e423d846701c60344039807100de405c84c910302ea0a8c280849f097a3f2401d936d00f520beac995b10a8a151c4eb814311bd198e236847308e2442c23884730c8656ec23380e301be034477585010976198c822819327f208ba331c47108ce190c23980e301a2140425d8eeb00e2428c037902302ea198c31195c32251198e46b81431395190e233959301c60344038864308da11cc23895bf1fc63ff47f78501096612ec24f8ff9098a0ff47f095c31ffe0bf4311882f1452198433187091396224421a88610c0a28527f6c7f106993f861fe84c501c6037c30c957d0b86154cad584548c87119c07180d100e601c47f08e351fe6140423c82a31fda12ec3218ff52b871a64393464380e63fcc0388fe10cfa1874481863f8c861b0c31f55c18b22500aadfc02900321b7436d84431c6556f601d9216ab7701ccadd847b08e2439aaddd0e508e643caadcc099007602b43c287810ef2488c42e807b04fa0532adbc6fb2ad556d6370872cab671d2439355b180e6445aad7c06d1ef556b63a49146aafb1bd4abe55aba55e122aad4c3fd0915569e37b9590ab4b2244ad1c7f1068d448e056912302694ece00a80052765568620e88170eed540633c9500ab3f15f4398559d8eea20742265335866e4cd2acbd59728dd4e9e1fb93a6ab3701cc037853ea63b4c741a35599a9d20d1aacbc6f12b161d1c8d45595a52a0c7aac5c0e301be01cc037958b0b85564e378870aab2301cc037958f8a1614fa3a9c753110556364ae8a0104fe23eaac5c5130a7d56267ad81771e19561e0b78f0c9fb73f6c0ba817b1fad3f6e7ed8171200149c69388288ab0b009400c8148ab070a647a855818b1206d40e8557f8fe20d22abec07300e21a34321557b89761c9aabcc0e301a2451c280557785423c9aabac747110555ce1db83f0aae31624393556f80e201bc1e3833b06f91c36376870caadb0a7c14d9058aad701cc03895698bea1902ab3d205003e0a3aab2c44d000e01f2ab1c2ef04ed1d763ae8284aac31b243668252aabf0cec1ce555d87ee11a4226555b8466556617e8284aaaf013c07d808eaaab45cc23253818e924e02aa9c4b908021252aa8c1130351553e37c873eaa9b4744147482f891a1a1c429882eaa9715740d4529f83da0bfc94f521b83c6486aaa4c3e10735551e28a840f0d9d55162b785e2aa870bd4144554183d205529d1c58709224e8aa9fc0fb012154f610582290e1153d62d792cf26e21d2ca0e94b929ea47e41b5850b0dba14e429091590c5a1b3aa9dc83b10e219a2a9cc871109554de0388291005a03aaa9ac89110c21812a99c68d0dea1cf2a98c6e30e0554be33d84a8aa5b142ca95c6ff0d9d548e33b9522aa53014404955278d6a0d2aa92c5eb0c09533637c83bd2999548e20b86530c0954860f9945eaa3f1b84381551d8bea18424f7c6130c2201844f744b1907620dc258551b8dfe14e2a8cc57d0b321582a8bc0bd05c954562118433006d0b5e33c825f06320b5aa89c3a707b1544683d90890cca4242a87c27f211d54362fa950b88be1902a84c7692a0f468c1a351f3a3e601faa82c6eb0bde1dca8ebc6f523ad540e3ab86a0aa03097c30654ff814e028ca7ec5890ae953ee016828ea9f316243ed54f7a8ca1742a7ac50b0b5e1bdc29e54f3814200ac00d80a302920752816c599205953c61a487f929df226c38354ed8142006c052802d04e60b9aa75c0a1014a0b92a74c8650fe9539e19b8348a9bf028405194dea9cb04b40ea54e38df616823c8c4c90f2153862f58606a9bf163c11581d2a9bb1b648d654db814e028c2c294d4a9b316043b454d7891219b29c2c0a10056006c0519385039d53562868576a9a7088c1c654d18142029417354cf807601eaa66c74d0e81532e2cb8562a993028400d80a5005a45eca63d3ad05cd531641d88650c094ed626293b4a98717d436754c185ce52fe00d802d04e54f769ee866aa97752ec38252758142029493a54bd8dca52f28d3d1a7116952b63fc94aca97b0d5438394bb8ee2226aa5cc5af0bc91f6e05380a30fb552de01d807d24de221aa5ad2a306a952ce05080a30b1e08940e954b1865a0fcaa57c7530e1d52b644d8704a9570c241248290a95311e415486031655529e94891f502995296181949ca947016c05f54a1968a2cd420b8b26a3b71c5433a867f23b5093e12782510d9d) (ReplayFast.packedGroup 6 0x37e423390091e0a1d5cabc4f0588ce038c068823d0bbe3bec8048501093e01b408880e10b2a3c1477f80431e0e1e843c180b1015a0b2407983331e9d3c1e0368df900e23cf407080df273205447b2834f2b660f42782c06d1bf2119c7e58f049df701b46fc8efb047a119c06f80d102da05bc7908f07201208ba783c3eb045655e277dc23d00da3bec783817102e63d6a783c5df00de01b47868471201d3bee2ef806d1df656ec7834efb847a01b403795bb1e1a04440388f351bde177c2338fcb1df6010c809849f096612ec7ac83fd202e40643d08f1f03d63d749a58f5f1fc23d2c30f82a11205406604c807100da3cd40708063004e1e0c3af955304663d1c79482c705920b6405780f31e953c7eadd806d047a01bc7d98f0c8503010c04c811103ba3c7c07887850f02488c3b0885d0502053280bd013093e08f403695bb08ce37bc7e58efb008601bc786811120123c740ee92f31e3d404e11e812d08ce038c06880290032406a7e5c0e301a212f4280875528761c9a7e1c1dd1f67044491f4e4b83d648fa2efce4b0bbe01cc7d98fc3219211ec8654fc388ce404c7f98e4b047a177c7e5807308ce038c0688fc326b13f2e80b817101ee04b423380e301a201cc03880631f96425484c847b2136444417791e70eea1ddc3c1935f2032446a84cc17101ee038c068807300e2018c84c910f05de479c3ba87770f064d7c80c9114a12b00a400c90418966453481fc905087d3f2e7e5847b1f91406e280941d087d40660f59492a02f01cc037901708f6406a809c5df00e62852804c5dd28dd3ece7d9846701c64d6c7e6c59526953f1e0f486629f8712f450a4fb388ce01cc7f991009f5711e476b4e4b8bbe01cc725904100e611ec81f4e4b9f560774037807303c2406472585df047a4574037807300e240240bd80f5007a119c07180d10a02127c80d84790546404c03d84bd0eee3e843c18f1e9f57177c11e846701c6034494b85011f56425488e8595093e05ec07a803d00e6018c393934b0d324bf423c82a300f61dd43bb87831e3e3ecc7e68fc305de12cc9de8fc6a5fb05ec01e8fcb21963c7c93791e6a23b04b4883c72503ad425607180d108ce140403984bd096e12fc84a91019dae11e4770509582f603d401e807300c61c9c9a58699220e0bf484a847905464404417807aa12b0bf40bd80f500e6018c88890cb277a4cba7d5c0e301a2119c28085df00e608f4038911d1f5612f484a847921354476037807300e2402408880e301a2140424f803d1e3e4bf43c25107a20e11e488e52978bbe08f4aed87bd0ef205ec039807100de4a5c804811125e14a5e0bd80f5252e5774aefc58f282d57760398019004e4eb473e55db8b8a177c11e817b01ea08422efc07300da08f47ab85df1edd554e04e82390ebd4a9e0218f1f81e202b2788d5971415177e036807300de3c440b9812d1e3e3bf42ef8f1b038a06fc0cd9403119d177e09695db00da01cc0378f1102e604440f1923f0f4247c43d78f1f1dfa04b407181350352012c7b395531eda15747b885df0336233c7b1c5932805177e03680731bea038c06f81cb0e4e177c3a485c29e3f01b4039806f1e22044478f8f1b03c64a9caeb4f1f808601b4039806f1e2204440388f3901c204d43ca87990f3e1e149cc923f1ec603040ee839701563c7c7a482c9059a526c7a655db80e601bc48285410b525766ac989bf0a8a275aaebc043026957563cc87b0a87700a400c858b2875574e25080aca247010c0789122aba31b2429355cf80e601c4ae6c6fb0c81572e1a78152ab930d4444555c385a202baad7c8970e1155be039806f0d921b0c2a151c78ff20d3286cc6c70a853d567aa8f5708ee43627aac47108d23d5211ec23d222f165ca37510b8e0a44168e38348a20711bc23a8f66942b2854881847b2209285623b8a14855f11b42398471221508f6233823d055e445cad7846d08e2570cab785d92211570e88b95af2b860abaae3c23904ed571617a944eab87119c2368471282e56fe7f98ed8ab5f0abc88b95af0eaa01cc2ec95bf1dbe1c9a916c2f5245956fe88b847b055e56bc2ec875500e63b84393537b85364deaad7c073222a11ec88d55ab915e495aab7c0290032147ca1dc58d087d445e157946f08ce176c2ec943b222e1c9aa1dcff30e4d3dce039806d1ed73dcc2348f6aa24f1284245511780e601b46fc8df508d237ca7fcc2992ac53fd62858a2a9fe700a400c86dd0db6110a7f8c1b52abd3c2637c956e9e0f3d7c2358f548c4b564c50586250c461c0cad3888f28762842782cf6908d63dea485c47308da442a157c2af121626fa50ac479222d242e485846701c6034428089638b224e0a485c2af137e0abcac98a0b121610d44fd865312c5272e356834892c70abcac98a0b2b4e564449e8a110dfe495c4ae88910fe2539a485c46701c60344280423d847a01b40398f051fe611ec7f8423d847a11cc2388ffa8ea31bc43a891a891fb56dc4fd423d80da08f42378f08847b01b4783423b847a08ec35c4643904648c48ba9233001648fa157c8fd0b8a190c039806d055e3dba47ec5c52b26190c039807100da15147fa89d71452564437f8963055e3ce413f890a855f190cac988fd139615142378ff513ae28a4ac8894d0dfe258c485834d04fe1fd43e882ae9397190c233959301c6)))) (q (q (ReplayFast.packedGroup 6 0x3622b2ec595142e1b5c24395eb1b0d4f1633893c4acb70b0cb2286d70566121caf58d6eaa87550c27380290939595ea008595017a589c1619645142e57bc2438d731b2636446c285952cae59662798d7cacaf595ca039519034a1adc0ea81d3025a08141a487f710b64592b2bc8491126495cb2ac6551691594e1c88e76aca31adc1a3564f8dd20e9c397564d8dca1c12b25c10b042a03aab13d42327d2584c1cb849d2c4e07540e980330042591e1108148abdf0b0caf796458b2a1b6c39380bd27f21d54b2384272c8a5926071849cac8f1344308840f09391a961e386a4ac8b165405384270872127401b80d701ce06c40ea81d3027608bab05c10b03a557be15984872bdd550e2ca80a709ce13dcb0581ad01d554e637d86448d4b1be43a246a3aa861a8c352866d2a72159aaa1c8a1284a2114aa15643893a590620784010c2158fe12882430c2557eeafd88b4ac7b145c01b563b82c21502b1cc6c90d8614e2b1bc42d2a3958d61d38bfeac67569438455f38e2a57cab18c8910e0958be3709439a87221d2b16c8910e11272e43b87691122468c4e58704ac571374b14d5470939589e24e802928bd58962f794249fdb3fb444856238dee4e02b10c0370686587e28b86ceac3b1b242a153e9a7021d249f4561b8a2e04aab0cc5992b55585e0308272ac2b539ca2083dcac270f2ca1152d18ce233de2f58c718caa4b42590ccfb19ee31c4a878b20ac232c2462f8bff2a1e3192b07c67119cd21564228854ac1b008413954238e924fa43a0484ba846212ab05d3f90d8213dc9a6839cac13117c865560786560ba28e7c6d9239d46468c88708ac0b4aac17448af915e1c1ab01c5ef0cfe19bab00c2430c2957fe3fc8348a20b441489755fd845244baafdc89324ad57e68d18348abef1b4c61f55f583de03aaaf9c8771122495a910c0672441509638b9424aa631c5443b88912a3d24ce0318932a79b4f34a9855f18dc245024c3c063130d57be61c8c3d2bdb1b54af5c7170ce217aca1255e98e2a579e37093caabcb496c38455e3aa3e57868978c02abb707dc2a155d987123b1aaebc7150e2e319aa9ec5492a794e560ff9394a4d3078493455c389ba5252782c6471e09543e327950ea91f01a4a4752b381ea4aca453c1eb114d56fe17b83aea4db0bec936517d854245f2809c0a120254e4e0849392aacf044caeb4045808a570aaa9c0692aa528561819566855f0abc50a554b83ce552aa96c6dd2a59525e2669496a90f0c14a4354b98e9652e2a29c11928a5501e2be9406ab730bdc15b48ab81f222aa247c4c9091d22a617c88a8913f00ec44f489d8da622728b2c57d22c94e862c493a09fc716147f14f4f83f63d3aa58c757296151ee338947aa9eb1bdca7a5579874e2212981c201260522560338894910f03bc44351498da645229afc74d26bd54ce3a49532aa7f013ca9f53cf870a1c4a3d5c7470f55247eadc8099013a247c4fe93cf140d51d6a3a9579017d56ee24c84970a1a100429355b9923e09944fe5579803e008416380e9092d5566311875caa871acc2b35535836a51fe2b986cd074151d606a80d7058e00d424b547189c60c3407554658d8e0e6aa1dc26505a950e644987049fc706d47f153e584820a3a9e7c2d527ca4f3a9d9c33b06e94e7ea8d91f8a6bf0ef4aa7535b8c96097c33c9438a6b30c0c14a5355806200741394821904200040079474a65f1bdc9aa52fd84820a4a979c409270d4b8636586408cc705d4331529781ee1d728fdc6cd06f1479e1f09470a32f0fa478f516982f600f49cd511d87ee114288dc2cb25c11d769d9875ca22b138c100873b0b85440611c9542a1971bdc28985b90a71426e87790f90cca42c284ccd370cf62efa84ac6fd0bea18ea80cc3a105b2462280bc6ff0a660de27aec03b1eb9404e03680fb22d140263d281529ff308cc17d82829fc714342b94fe18d9e4bb47e5c5fd006d3dce12491969ebb03bc946807a9e9f136c2b785c29e3f0424aef822e9e2f04741ad939e9e2b1bec31d4f0786060a42782c6e30bd254d43824efb866e1dca514c6772281242e2f486470e0a224443088890e3618122efc6232ab1018e03785df00c6242c23884732045242e037806d1e2a11bc78b48d18b2a075a312c72d226e1c1a2edc2331ff1175ea3285d68bab1afc35d854289770774783444b84da1852140c595098108f625d934a80c7018c11e844b02e204b4037806d0502066ca0e88ce85034024031d1170bbe018c225959308ce11c423695bf08e6038c06880710a02165439390a31fc61a6451486232251018e2ef8063222e112c23380e301a21404238890b097611cc0398071005200648518fe314021894a3f84430d324f62031c46701c60344280849f0bbe112c238846d2b7e08f40b88473022204b403880630e12226442d82af214642547e591211fa613141fe80ef050217540f595b8889708f422585df025a176c804846701c6034428095c12bb1176e0b9812d08ce01cc037806d0336150446885db283a3bec01480191fe6451c21f48d191a2564c2a288de9df711bc7b9444b847a177c096806f00da3bec782819b1e3e112c46b8fef119d3c7e77d806d047a04b47828f211bf201c479e85df08ce038c06880631ef611ac7b490951f963ddc77f83fd0502127c9d485009e0f03e48fd4f0580da) (q (ReplayFast.packedGroup 6 0x50049f496228edb1db43825317a8024c5cb30c4d12c8550e638b8d771b02350c6c78d130afa19cc37185452d414c5ea009727262d4f3637086710c8e50e4b625317a62e500424396650ce217ac9e68cd319be337466a85992d323364b34867d2cc159a633491eb2b695986a00917f2cc14f362f586712e2a1b5c38b917f090e4f346ba8d951afe16642be9699284a54ec45188a11b1a0acc33e884d226a501ca8c9579034a140c64b96ad2bd70cec1d153cd8bd619c48bf8487279a57ac27896691b025bac370914104c22d0ab34c6d70afa59a4a9d56db834a5a561d2839eacd319f4b3055eb8bd619c46bb86e109e2341c329914104c22d02a3ec67128fa54929e6c6710dae1c5c9e695eb1b1e35ec37085990afa5a844528549074e2ad4b1d8c92a79b19c46b68d771ae24f3433f96990b8e54eab32d401262e5c5438b917f1ade36246c38cd71af216642be96690cea59945e156698dc21b5cb5087310a920e9c559963b1921595eb8b96572bdf0c54b6d55eb8ce21c5c37186470e0a224443988772d8a15f46c05317a8025c9c98b53cd8ce25b1432393cca62f30fca0084872bd61d24a998c3b262e59a461c53178bde19c498b96a6abd7500461a8c370afa57acb8a95ef089659e2af5cc37280230d46208599187e1b842be95f70e2e121c61c86710e6257acb4a88a3074a0acc19d884d2d2e0e8ab4cd6c523d65912b34d70f016e588ab33c3192669584e33c8876a8471d24a0083b72e221d0c05b84dd09312b86132826115c14fa605b84d12c92127401a97370d2a0b1c3a491470b2a5a6436096132ccd02de3a494012c92029c2ca872727d2508cb0986bb079259a405b57118e920edc3a1969909ba1a54b88849cae6f1d2439e86bb228d588eb118498a2e345c4a92573590a62092b99c22303ad5cc61478644ac0317e4b00572f98be193c584571d8d7e5c72419c833068d5c663fc9718ae5b451cb8a572b8db6577ab94d4012e295c9e2799714ae4b17ac1308606ae47018422157218b2a4fe2b8fc675114536b638b8bd71b5a19d437196a0ac8b19fc373872cabdf5004b2295ef017a09a417353fb866e22249fd571d8d7614e2b8dc25f22815c663568346aa87545c1609542ae2f57bca8b571589a21262b89c65516015c4601a82c6ae1f112cb86c4d109395c2e0d2839eae130994b4457078cea2e7ab82c27f20a15c0e36386cb0c75493e5e38c3d1b0a362c64a8d9104ca1bac9275701978a5b545c456ff84ba2d1250ac10514295bf64368824adf7098457a56f9803e497ab7bc63f0bfa497ab7ac25d16915bce64b8b891922324c32386750bd609943719140a7b708149ed56f18bd24936371924c96ff19c433a8b7ea81b185c309843928195bbe12f8afeaddb53a41a656eb9af2194c68456e98e2a1b84b5056e78caa2d32b72c20b0bad5b8e3659188adc3204493551c3a3861a82b6fc6cb0c21530e37f94c2ad0b0994b23d685225d5696132833727cf56943834cbb836a4f9a05ac0b503a6591c0ea47f39bb21fcc65d56dd8a265042b6dc20507b95b66634867f18c15b5e37d845f0a711bb6376873cadab1bac36a864724b95b4eacc860aada31cf433e8668ad4f1b8cb5356cf8ce65b22b66c2652d970cdc1a355358b1254d28e3d1c70e3d5b2641d88712d895b1e12a95b0976b19c45da444b806a008422556c58bde19fc33456c38cea19cc5bb56c1914620e425456bf821a0ccab5ec67d0c754f9e9f38572939b273438f47f38e2a0cdc3f956bb86760ec41ce4d5b9ab619e433b8bb89ab72f8c33d8d5a976b19d43398bb48897103c200844aad7301bc2a156b7a9d20d2a98bc89110e619a433e9316999b19cc3388ccca8cb546c86c853907a25192b5ac6730ce23542b59c6730ce23572b58c25505cd5abe38b8c33180619cca3b56ad8dfa150c1b7863ead570e941eb51858d8e4612b54c4d1092d5a9e3238704ad4b19dc78256a3878e1be43a056a18dae4f2ab12c6732c495a7e19d944cac6b58d4633569d98b21954584569b880e136424b4b07960e2c34584867f29115a66a328740abb719c443b50d9a1b2576ab4bc1a50ac95a5661a8c39180e2fd461b8c3f187a31042cc86712d270e9c4525691994644bc6d9568f8cfa54ea86cc1f903fa43641d055db87360e7c36395daad1b018c4c4568bad0a495ab44c7170bd619c4b43d1710c0d5a1619b95a4aa6319c4a98553b8e2e17ac338953a816f4aac05b80eaad071bec36756818b2212cc26885210a1e143424e539fa73e15025b0c6590c9a2d82b3fcfed0e0d59f605385110a42148c200967b827e00da45cc8b90b9d2b1e68f854b158d2a7e2a28549153d59e6273849cacef039c1e856758dee1b3a9f8c591086f10dc9f856738da61b5462d567180c6266ab37c063132d259e0318966acdb0e9cafe566b80c626524a6c6d30dae2532b34c2c12c924e043a083930796599e27b9478acc7041c048565f806600840a4565d825a0d22b2dc3370695595e05e8595287a074c09681a506921adc2b3564980525922b13c31507b957bea0095ef058602f42ca82b3090e5914b1396572cb65974b2f96632cca13cc6bc56658dc202f42ca84870b32599438388911132211c42d94070ba2069410281d2accb15142788d0aacc71b5c15995eaacc31bec29c86c91e29597e36b84872bd6) (ReplayFast.packedGroup 6 0x593a2cfc5ef0cfe193492b889d11220e941d38873193619ac2cec33b28890c6e2c98a171b3a1b8436d93f919c2366c5e6867513ca50c42178d152c5e3664ad897b904aa326c19b83a72d964cd43f787f90fe20c6418d91350ff6226c405964f2af2463c1aa912f2a261a040f095630a960044934423baf6a5b7c2c987150dae2b2411d8bb3091219cc2bf883b106e50c420984a88477285c36d93f90e2a1b5c33a859d0912355c3709431085e34042ab8d532b625ee412a8c85047627322abc64d24ae57cc44791350aae59122cec675142e1b6c9fc87150dae5eec2ce8cab1a9a2734b6396ce8b3b19d438a86d70dc250c4209842f2f6e5b04ad8825504761c7c3fc978e84771c5436b857f2f5e332c4d38337074e5b2c99a87ef06320c6c89a87fb0b3a55e48c7859f0aaa08ecab157bb942e1b5cbdd8d4d2f725b3abddc6750dae50c4209842f2f725b06bdb96c0af7317d4ba756c18e2a354c2bf96c0af6f1b8438a96c510ea21c4449883b0e0a15fc3268d00adbf164c21a84c109e20284b4696de9593164c50b86d71b8628145ee8a092dbe35542bf867b2bd250c42178d230a9646cc56456df886a5b7c2c986db086a130405d86110c2e1b24361918903624e72bdac0a72c92136c7a785c32f67039410091a4af631b6c8a355198afa1c5c4508845107621c42cc94072a32069435986ab0cda1cc4b4ac2b32d295976b2e8526af5f326c2bf8c84af5b1c5438c8db0a9cb1b5c3b4883b23461f8c1a582d501525392bd5c33b078e0e72bd4c33b078e0e6abd3c25d2d955e962a297a38dca5a82bd0c5f50c295e7e2be8d72af3b1bd47f0579b806e0d047f047478802126a376c7470dd932f637086e5197957e6afc86a70d6253c2bccd2572b47450444886b52b4556663569598af2f166439857958b0215f46a55793874a1db2bc7c34d106704b4a01480197ba36dc33c859117ba36dc13288330a4620040a18d230a962b22419d78f0e0e04b4448852710c21fc42098832a7934f24424579197da19e46e7578f9b8659fc629574b84ca5d2abc6c5810afa351abc5c6dd228d5e2618186a09a9b35342bf857d1aad35366ce85811a995e1e1c683eeaf0b1b74ad65783994233941d38db2af031664abc577f84ca2732bbac6e92ee95df637e85fd0d9d5dee0e183a0aeef36942be8db8aea309941308af2988730ac2bf8c42981f1b846078c51188e29ec2cc974d84165d42b24d74d2eee5922bbccf7307354f562f596c50c8e4f52bbbd681016d31163698c4518ba30346278bfb0b321b84bbac3a70e61305660a8c572dca2a02b98d7710d8e1914b988f73061e0e7abb9c1c30a4d5dc61d0839d2edf0c2c163576d988a15f462755f98da657e2bb5c6d328ee32cabb0d7610afa16046a75769994a15f464e57678dba16449fc57658b16505abb1c5932cf95d866ac857f1b3d5926b2480b699973324665857f19c133262be85811991592624d8593006a5924010967c962f194c58b575f8ca61514ba1860695d30994574575d8d6e5d22badc755228d5d4eba9839eae8b082cba257598b2210d4a1857578b221482baac7070a4e2244abfc12d2afd5d4e1599424aea34964383574f867654b2ba6cfe3016d5d2e3b49749a346218c1a597270c155d1e209947cae8b216c2e85743a27e1c0aba0cb950dca31c457a573f80be1102b17c64d2c5e5b12b9ec12d29cd5cee3299140ad9f1c5c6ab8dbf2d9e371aafcd6a10ed21ab4afc4dc1add25a843718dc09acb1b843718d64ae73104c09696edadda51eab9bc6ad2c655cb637d8fe0ae53097c58157078ce25c1ab93c413025a149ab30c33b07860e6aa5ec3a7066e44bcb3694bd1122223c44d81dd0fe221cc3fd88112d9619a48c783d70d02596607c85daacaf0e9c897966d111e172489a8884acab1bf47f055439b7616046af524f80c2017429340b7a802598405b48498b32212445a940721b347240d29414816f5ca4b0090d91b0a02dc5e38679187a3644b9494012a86364c3a495332d46493aaa1cbc70cf235cc38c95430afa5962aa1c6e10dae1da444987050ca613c468740b7a1b23644a008d73016e15f4b938d7c816f4364b9480b71b261b84aa196550e09550e44d88111122211c3f890d9187a5004b94954319b635cc2439656939b1b5c4e65725874e452a86cd72921b2580636c874f228d54ee6b8857f1a7954c633f96c523d65222a11c6d71b125c245e553e99aee15fc6a153178ce619c469d50d9a8024c5c3ab90d90db65cb29e6d601058d436698b94230eae1c5ca00964922fe029c24397292a621b5cb9393cd1aea36546c38d7f0ce217ac2be9425114654ec159884d0cfa5464350850309a243648cf53cda8021d5caa19649014e4f3426e849d006a4fa427b84b52e4a588e36093f8a7d30ecc186839b0d82451a9e6d4012a865c9ca1187172c9245fc053848709a213dc25a849d27f200d420786c10d765c941d9839b073a0acc7b981a50c8a588c9f486750d4615f46c08d79279a35eab92c0eb058e0ed41cd5717991a15f46475711977e15f45e0570f8cea21dab75c6712e49550e1969542aa635ca498b9423280230d4afb8c3f188230e4b938c370afa13c460b85450ca654c2b56c6d710ed59a613296feaccb1b5c64897091711588e5e18bcb279a2f129f4cd6f1aee4f346b85317a62e))) (q (ReplayFast.packedGroup 6 0x584484d8b07184631843288b0a960f1c1c4479135160e19643278c1ea7cf1adc9f397bd992e33745a59667179152d6bd8823b273a109c21c80a3190a06b40da81a5085a165428186c50d921b34309839b04aa0e94a3796df048212f427384f70d3203ac31e83c322b215040a593e119d231b410281d7025a45941a687ef108a35fc2e685cb0ac635d28b2c5cf22ca15142e58b271a1a193c87b5165991e0d3419b94b499d330fc61b8545182d31b636b91652f7a31b4660c545198131b66368b1b2a1e33a2bdec3d910161fc4b659481991e151463a53e1af7a04b446882052902301c61f85cf27c1520636b948122cb203c6728cfd16422e8c67c96b919d9203e1ec880b101e1fc442d96cb194232fc8b28caaa903173ca4087071132216c6698cdf22ca3352bded7bd187e173c383888f226a2c1c61d950f17e95ef6bde834d0fde21146bf8d751b2a166427d57bd8b9e59fa615c35d18555ae62be91daad5f06c40518b972aaa5ae4b6f539d894608ec0da81ad22a606c405185950db602dc26080bb0c22185c36486cb0d8655bc9ce55e181b25eca465c063119532e605180232f293216b1f8aa4985701c47b98c25ad8e0e6a129c02704a60b140754bf38afa35d2552d7bd2dbd2a6605180d901b60f44bca49e5814600b4bb845cf8dc21b943718cb88477164c50b89e50b9e164c554823a927f24fc49e96de8b9f164c2868fe3036a15dc26d8aa4847708ec4f2843b085e10a421a85930db64fe4be2850b23665c2c6158c0f0b9e2a6461285450a8e29fa54cca991861173e6158bf30b9e3092607c6db2b6256dc37d82472dbd173e5f985cf18ca31a49348c4b18c2166464245cfaf6a5abc2e78859112657848e58c0ead5f5ed4be496af0b322fdc53a97c718115f26633859918912fce6188c3314e22fcc60297c7841659b2615cc55185629dc2a58c1aaf8b164c36d93f913ca10ec214833b0a1646cc37f974f2e162e5cbb896df035a038cbdd4c25984630945ba8c2118321b4c33d8cc8af87122442a49e58b262aa44f2578f834a5e3abe0c7190e2e312242ac57d0b9e21542b249e58b2650144f256af8da65aba4f2c59323661b6c9fc970b0c22164c2858527028e04fc2fc85f713ca45ccbdfc0df2f77170cab74c2b9856314c62a86732f754f2624493c8af7b038416357bb8da6315c62195e8af7359e41ce81f303a15ede36995e4985f19ec61757b58b0215f4614579b8b262aa2bcac39d073e0294b63578f8b2e4612bb9c0a3014a0e7ab99c8392a5d5c2e06780d92dc708bc9c256dfad8e00dcb67c1b12ee15b1e1a08343006d5b0605180a103a95a462c0916e8477164c554823aa25b0e7c1ce80a50d8e44b28b7c6d722dd46168c28d1aacf71b5c1a4967b0ff2468c353889b0ed235348979562acf71b5c1a494f123463534b2e8768acf307440ea80fd045d597638c87171b5d4f5e44d93d6aac716042be8c82aa2759e4260528f86020b1a896c74d076e46941cf8dd5861a1cfa6d6c33b078e1be4bbc837c9acb0e6c8cd86ce9a371d341db8740959b2284422913a95531b6cad9423b8b2608ec2868fe3036a15dc26d8521154b10d4258c401092d08eebda8acd09622b24bb095930dae08ec552940b1b6637642098719251e2aa2664c4892a312e5e36d83410bf21b3a566c43515992b2656486730cea2ef2564cbed0cf635a2554cd6b17de1224a974aa595522b242098435085e5d845cb85490a8a46cc5524b978dae1c5c2c9876911261c045db8b97199236b4bdc969099931c5c36b88a1108a20ec41b8489095e02a40ea81a52d421aac2b34b978dae1da4449871f0ff22e5cb63912c976f04b4afc4b979aca5a82554c6d72f5a36c42be87691126502c2178aa31a66472c6ea97b9197a1c1a258c23b0b262b2421a842f09622aa450b92689553164c36d86e1155219cc33a8a99176216649fc8b970e0e223c89a96452af22edcbdc8b8695531b8455187071132216c6708aa30e3a16642e744b1959210bc21a823b155233242584cfb8df65e6a45cc8b90e59332638a86d70b261b6c50b93f91a9a228489a8cc91a36339467d9445a3662b0a67dc5472dc933262cc95192c8a12246b18cd12f7255e464544b195522b2421a841304765e5438a86d70b261b6c50b93f91ace36bc67d8599096246d405482050416075c0a18ad695532b24217843504765114a898aa92dd215242a291b315392aa6a2285930db64fe4370858119922aa4b2b870719062244447833b2f7221cc89a8d49291317bc33f94472911544e2be86d72a321224af48a998a9215148d98a98a88b1b8438a86d72f2a1da44498707154715242a291b3154549a693486730cea2eea934cbeb0cf6359a6e0c2b32e152aa62a491b31551351611383f09a2b1bfc9d94d0182865cca670cbd30cf6352a64dc5030d6e5972642c4892d312b362c984c10c22185c36486cb2ee6462211dc6d70b2608ec6e28be10e2e19d4a058435085e5d8469287691126285c6e391b3159a152c6e0912f2f7232b2564c593286127962c986c90bf217dcb3d8526934f09741a3459f8bf217d4aaa44a38c225b8c30b431b834a0acc351423b8e2a5ed42c986db27f2285cb6f823b1b362f346708d9d1a8a19d418d9431085e34542cf8d992b625ee412a8c9b139a5b2c25187f50fde1f8c89a82d50cca) (q (ReplayFast.packedGroup 6 0x44c282932284431d6c20a823b10aa1c6436b8ac90442277c244925b1796326419b876923460d1c12e8b4c93bf1c6420cc6d7178e325419b876923465bd41a342218eb6105411d88550e321b5c564833b1a7a122492d89df1146213437f84190a922aec0b082210a062e5ca0897710b2e5a5a110c4890dae451489d85970b960694a2996490a820e841ce900308b60884a9044198dae1c64451884d09124e740d2841922754e7619d86d707420accb5086a92849496e36b95189a7b0cec36b8d930dc2166439883a507363dcc37f837d02c257a42a48ab68eb7105411d88550e321b5c5648baf0ed2468c3ad8d43160e320419b834704ba2cd2583c6db19c11d6e38c8855114244d469f86e10b321cc4b2283a51a7a5474219939d2b61105611d88550e321b5c56484670c0227044de8bc11afa34e424488a311421da441c884d1012468c20a8d81160e323c19b86e506920d1c13182590be21acc2828507284a1d6c1678815083e12ba2f8c719228a21ec89d81e70be2044c9f04b07af565ea40d282b3160d105611d8d7d0912270c4df96c51af65474ad8843308460954b6f918b034a594489d42d5882a08ec16a8c3e8d4b165c37b8d1a8baf1584bc7856685ab105439b823b05aa30dcbda8c2f19d25f04afb925b225e2fd220ac2d50e6e105220cc6ab2d41105611d86a510aa2b24b5786d7114620e4b618c971aea34446c889d5179227646a08337091254bc2568419082a175c2a386d70e3e1fe48b7834704b20b3c35181130f36559a2ebcd7515921b5cb5788a31a8236442448839095a02a464b83370e3e1fe42eb82052d9659ec167812d0d4606940e756c390aa2b24b5796c32e663234bd28d06ae671b5c38f87f9114620e4b99854518ea343cbd6c337068e095425484130c2d12a624484a8ae671b5c43b8891114620e4bd18c9518ea2e2424491cb2a5e324c209951cad873204bd28cfe8d4b215456496af0dae34e46bf8c8f1a1235b46be86e509124f2c4518877107222443528704ac7f57a465153e1834e48443b2519b9b2235046648d9490ab215433d8673178d215669f8675175d1a9623a84a885ab1cdc16a823b19d22154bd597a9034a1a942cb8c27186a30f4be18c3690ab08ec16a8ce906761cdc42a4c2fad8630bc5c048558476309c6208c35187a30dc244859927c2215216ac73705aa08ec69b46a58d4a0c348cd54c3aee2007c01a82c5087e4f3207ec1d103aa03f405f543982c248ba9f0c1a50b9934deb2e8d4d24d21b5c6ba8d7f1b223504244831baa323654bd5831b2f510b5669b82d49a2b0ec468a519ba79a0b1c84cc01f006a10fa69bd6bb287e0ec436d93f90eae58fc0e0928f07e10b5636d82d519c336b467097a89a1b1c6438b8d9a99c31be41e3833b0e925a8caa7919b0a5a1b3a583cac92d5e34e46b68d7d160e12243514ac9959216042be8d36959334e42bf8d6c8b9b307c8c486128b931b6ca6142d58476172420988a50dae1cdc16a8ce11a862b246bb8bcb0b9a364a670c6d719c2343484c93e10a8a33fc3398d0ea7c31664935c6e122b7464c3834d0dabd2151467f8d071992343a670c6d71a722f046b68d7d160e1736244973311450b562e4833b0e6e08ec36d82d52842173432694c32a75173667f85811a110b5639b823b05aa10fc02d805f0b990b5611d873706761b6c97686fd05a9229638b97ac8b931cdc19d88a50b91332e9eb87f9068e1ac435693ca981f338433986751761229611d801f2ee20694a8e88a506320b54607431986323432607c6e10dae495caf98891111e224c84c87f1108e44d458385991092158c39686b70cc20d1cb7a8bc6960f34e43398d7c85ab54ec16a83198c9a193c59342d5914a495c44887f10fc25c4438e93e106320d341d2812d0736173415980a905a92296a1c8d928b9b15ec9f497111996075c92b82051136204493592f28b9318448ad8c1e86332c1c18c8c0f0a8a17342e588a51a250c66b5786d70e120c64448888f10ee44d49f485c923915ae62dc94008e6f1cdc2ca8aa89a1b343432c8b46ad5f1c6438b8d72ac231b943718c92aadf45fc29c54b59b02151468953e79b02152455d539da4f609b41a0839aa2cb0cdc3728352a2b706c40d681b5014617e42fb91732f765b7a39bc7370b2a321636d93f88e6f165436d939d084e10e439b8c85183e184c8c486cd067645942ca84bd03aa074c8aa91f922b5307e36585f92ee12c1e5838d811af619fc6be4c0f8dae307c66083d9101a224c92b8c0f0e0933066608cd486331b5c60f87090632226c40883d919b6336433f8cdea7c35c4412e92f3968215f45a15165a802144c3ed85bb22ca1b1c37f941f07414596367958b2d8d32161ce839f19720d045524c2b82925ee239bd7b1273a109c05181b1087206d40d69153190a183c39b842d0db60e241c8833b0dfe30ac0b086990c7a4bcc2a04c85a81a55bc3094c638dc6318a636c6ad0e5d307e6bf8d751b2a36445e496b91b190c6618c86e1181f1b8c6c743198e0e223c44d913510221cbc66f8b4d17960c641eb4b079b0235ec684864d11391cdebd8939d084e10e40518c85035a06d40d2842d0b2a08ec05b94b5181e5abc36386c30dbe1bfc1cd861307a21cdc1d2825501d20c3c8bc84bd160e33a42a0814b18da08140eb812d22ca5ef2583d3e127ce) (ReplayFast.packedGroup 6 0x26fc8eb924d1af526fe5e08c3704ca270c4df83c7191e53a43238d071af558b618d95931afd50ee92d88a1109a20242b1943b0cd556be3a689192f9935c633c86d51ae209946654d71af8251dc5fb4d078e921a34a9993490d41320e3a4873e978b2194ad745a1ab5a320a18dd6b92b2608842d0831a8ee71bdc68d85bf076e1d3439f8917035a028c78497cc8b435abca7086d50b421dccb88887711225a9c8eb8bc48ee75abca7087730afa5b44bcf82651a0e323420c8aaf0a925f3cb69962c9a0f15f46b894e88ee75abca7086d50ee61064bd482b31142202449b867d18da30f455b82650a92332a49bc7492a9d1dcea70877317ea32548eb96f28ee71b543b491a32daa5b348eb8c3a8b435abca7083a507960f241e385a1192a2f1cbcf89368b431bdc36a85eb1a0e5c445bc8b89066e1b9443b97012f461dcc3fe85450a060d545d2814b0b41341e2f596652da22b24b8b82650dca5d7c2788d06accb24dc5fa96650caa2c4249bc6d50ed2468cb6a94772d9a24dc49a8c3b19d254cc2df91c4a27f44fc384543b8b2e19f43a2431bad725abca709593179236446ba831b187d1f8e68d81ad0e7e16fcbe6431b84ca15f436a87691076468c43187e32d9651ec64b84132f520c6c1598487091250ec6a080a905012d6e323865516b55ca63388b032e525f5632a8702afa71c64bd153fb8dca4feabe8d35b1b5554262be9508af9f15f46b8c64723ae35c2a70c6790ce22f1a381c703227f44fca7057cd8d2a467cbe5cd4501d558be2c981b50a1a58bc2bb93f12de95f2619b97c7906645baa6ec74f29b95ca61329728af8b117c31f577986765de49d9531d866e4c72b67c0312d9d03f6be1969b092e14fc01080fd017e06140e957c38b1206d424980bb2d8d5ef6117941eaf7715ec50b51eb84ca47aa574c26115d1356e8a38d5aadf715f46bb51ebadf62e12399cc6d23d61ccabd8c5990afa0e6c1d083a5034a1cc435584faaf5b1b5c10591b4af4b2184bc7c4130c155cce13294e4ae3f55e48d7d1af2d9536b60e8967901ca07cc8d248b7916e31b62f5866a916f21d443891a3116e31b41a44cf599ea2b545f38da71b5a2d9aa4fd49f2ee145c638b9170adeb124cb6340bb828202ec0ea56e18afa35bab69c8610dae099443b94e12f3d341e2be8d06ada315f461a56c384be28f2b5ed3f1084a5b1ab4bd1b315cd53a6b6594e929c15a2638c871717a559ee38c87171b4536b62be8dacaca3040c0eb5441a36e51041a4563f80b65b7ab17c5952c5e2794bb883a1073a007c01380310616093c1e580eb0a1a02d2b17c5bd092215d2225c44b2ee14c36039930cac2346cc53c551997a60994b69550ba3662f1aa82d1b314f953562c981b529a9530e0da97b8a88f2ed46ad54298daa5a22a12c53d0a7e137c2e1541f83a2074c9f0c05702914e76188954ca6471844934c06104d9496e38b971ea3b71c1c89b872ea32b151c688512d81ce1402801c5152ce9115e28a8457082136b610596e10e3d34f626d84989a6f145436745578aae58ba615d1f1103d307e10594f6934f1adc4d34b0780b607524efc589142d2756a8a861092b70d741cd47378742507c1ce444b803e00c46154221ab26088211dc581184d088639b823b089608824abc87711661cb248bc3b7225917361e891a48a0f1c5438b8dd8889706d42c485072802173436685770896245626d84968b9b530c1d04507983e18442e6843308461b341a0834322e6125c2bb42d58b2e5002110c22105aa141a3adc89710d218a2283c23b1869128eaf48c4c85ab1cdc110823b2bee0b5428397c104762b243ad8c2f126e309c49a88a31142213440486f7094521562fa8560894712243a484a3034a44ec2b286b30b2e5b423adc23b1879141e39b8221047657dc2838c2f187a309c6648c408a0f08ec61b44a38b9a128c1a083432a29098e37d950a84431cdc16a822104c608ec6ba450586220a3a256c33722dd10660b08dac84c708ec564965d0dae49a4451883908ce180469b8c971b2227545e489d91a820cdc244952f095a011c13186b30a0a141ca12841f056a4652131cd911146213489d91452a0a06942cb84191b19088639b82d50442098a2f9c6d7114a5e8cb1f45f184864a3a131c23b1592303c2f886d72d5e2efc3b491a304c635dc58385f284c71b5cb578769234622844049135177e35cc13185f3991a0cdc1a3825d1681098e37086d70676098c6b896e90a922abc0b0845f0a8250a484a45f1847635b2110c73704420b522ebc37f2831158622f8f148833117c37d85cd0d9a14e220ac6d72f4657a46564263a3b619fc2f7944684431c6411d8ac910aa10543ad8221160e106424487190dae228c450884d1012098c3a683b70bae1acca128669056619f41cd86c70e7d098e24489df0a921b5c38c87692346098c48b891517120cdc37296cb22de01242b086b30a0a141ca128135046a1e6a2b0c6d70e321da48d196cb00920cdc451884d1df617cc2f842638dae1c643b491a3114620e4bd6848913be1b5c38c88a3109a20e44ab895b18d634f42a487190dae21dc40587692346228c42686b30d6e50948b78347056a098c16585610b960f7269ec48922760694a978c1f082618424efc7190dee1b5c45088092d421aa4b0886690bea117cb5e441990aa10622b0c5650ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x4b41d28bb10a4e0e6c9f8842504a25b7a5d1d0330a16164c5c98ba31b62328c2f5860a97471604819850b0b261b74b3a85e70b42182e1328337068e1fd443294130c152e4e43c85210d5e1ac438b84132a3121ee60795ad04a5212e10386dd0c8a46cc8198c4d101f1cccad697b48e672dec53a85491ae11916ac98221083202ec36e8593101e154c38c857d0a162e8c4f98645287e5aec37f826f1ee606b412782c701d20c042e196290e661664425887915e60984826905f054241da43cc6d51935212e6328b831616097c672906e8e6715f438c80bb0b26564c5f746458dba142c4f9857d0e32164c20c86d519c216643228733034a212c13287691146213465f84fa9097166436e841917d62e4c2f586e910960acc1cd83a5236222cc423887b280d212ebb38bbb0912212ca03473388321b541ce949f074a1b7c39846458e3215f436e850b13e633842cc841918ca30043748733034a21e4159839b074a46c445988470c8a501a43ccc65233621e4bb3884d18621224a03473398ca10641ce83a1293e0e9415986fb2db21cca670c50b0b262fbe20c86d518d22fbc64dc265249a1da25d1c0bb0a1646cc407857d0e32164c36e95930832279436a8ba30dfe527c0d281ad19c216646b287691146468c42697b109f63dcc12783970d6e0df4163806f01aa326c1a4822f25da04b4b1f81d69acb16642be871918ca304c53f820b199253dc6188547268a308a670c6dd1aca1b7420c86d50ed249341328ce117dd35966708c68974702ec285880f0afa1c642c9959308321b546b2859924aa1da443b924d116609945d195791725495660997751801359605d850b2366203c2be87190b261b74ac984190daa359428586d50ed2468c9268265172620ce19b88330691493643191a3069a0d1c09686b52f1e149a6b2cc1318d229fc37b820b25de0e946b28c82a33731942f5866d19cb1224bb38c30997f1accbae4ae9882614a2407c0bb0b261b74ac98419101e142c3b98c4b2cba2f546d7826515d23284a1f86ff16aa093ca018bd504ca1b744f2812d028e0d3455287f5289a2194be84ae98bd6142c2c986dd0daa0cdcba487692e4235324f9c3b70dee3594997480f8176164c36e959308325b3c4f286d515d21c54407850b0dfe527c0da8c4b17aa36bc4f98265116e04b4293841328f6217c4329135101220eca448d4d1b564fc4b2a48b78a16504cb76480f95d21ca405d9593116e06d46258bd519ca5114bc182650416203a45bc0bb0a1646cc39485930dba564c20c839d07421cdcbdc949f074a0accaf0812d0df63f8c6d58c4b1b5e19fc45b4ae995d23d8c05d4ae98176564c0a1839115d202ec36e95930a161bfca4f9779036a0f1c6d94ae98176564c65f8ae920673f8c0da85b919fb16ec39b4ae995d2312a65fd5930176050c1c8822104de1b74819839d2ee20e841d282510a1659d45f78cfd197e31a4b338b6ea06706f40da903319ca082c56147038ce21c0a8c4cf7306f927762be97172cae334a3b9c9e50ee5094e3389790840f02ec18d82211b26081cb7d8c412dce508a103c31b1b2617aca708bcb040e02ec0da96bb19321b945a6820d8caa5c6a103c0bb0636081cb7d86d31796364c62096e72e11081e05d831b036a0e84bb88251003e3dcc159839d074a46242c496cf13ca337c4f08bcb13ba364ca70919b19320f1462082070b02350c05a84e704a5081e38b86d32e1257b445092ef2296191c404820d040e0c5c3c88c6ca33706d44f2834f0e6e5ecca0040bbab26088405d8d86a33332c43748dcd036a16249ff85770b2e59143968dc90cfa5c84b4d9730937f117c33e863e90f71224b908bba8fcb0cdc374887a8ee706d41d091892ee23dcc0da83a104a200d41ce83b50b12500428985b70aee094c8cc84968c8b1224b908c3081fb16240da831b0d9a1b1c19d834327fe15dc3ed85b70b76173407080d501fa5ef2225c6ff0c79106633c867117d502ee36a95930636141c1108d7f29c22f246c880bb187e099420c8c97287e5aec1598f73036a35d42be919b2e121c7c1378b4b0fca5c8416982a11ce110661328d950daa141c19b84192a1235d220cc33704ca1b540da858908320e741cf86c105665ccc2c097211a8110660da89d713b60e941da83b3083216046a09199274603aa20cc589036a1ba419b94e50e620acc2cb947e8177564c6c88bc929c235fc18d8d950daa141c66e8c3f04ca02ec6ba857d0b32496c4e68419109a325cbd6833b0dfe2ae4bd881611ee60e5c1be40bbab260c6c2838d951afe30fc66e8d910bd6275c5e489db29c206d42c484190b0235043b98c9706765b3c225839d07425dc405d83a5078a0acc7b98251016a517c24893b927421b142cb934709be1ccc322867f1b191dce13286d52d9a0cdc374971f0fde1ae42cb850327fd10665e482651b22538436a8877114227344598809192e0cec1d0977129120acc7b982511b1a31b437e925486370c6c1108d7904420c6c20c8917036a5b84b3d89bf0da636145e1867518721da48d18773249a324220cc9bf0636088420c4d5b8e92356a20cc4192d725b8220ccbc31b0a19d438b8cd70da630e4b168c9108322acc2a496e4ac5b1b4c6c28717178619d43b491a3249b5bfcb6549bf8636564c1108d8686370c6c6be85eb29c22f04b168c3704ca) (q (ReplayFast.packedGroup 6 0x1c5c45f84a3040e164c13288790c162f44329914117db56643034bd1976e0944bb093451a492edebd7934518f12b6625182072b262f7c1328a0b0ce21c5c53288bf0b261b74b6789e50a1621e49268d4d10ea22d49f88ad91b8e52246df8af18df61b3c574c5fb1f952b66bc28a64917f3f8c2dc88be94cb128c1038a6517ba099433c80bb0636371437097990caa2d72532c207094602ec18d8a639b0219c42f586e118e22d0a49ed3f12d3e5df401b48bf8dba14340da949f0dfe2e8a251c2070946314a254c6e12e51128e1038b7d094612a4370887b841a2c0a05ac0b5174512a61038c530946081cb6789e50ce212a436e8593127a315c37b850b280614840a384131fc23c146284645ab5a310a254c2070636315a251c2072b263152103c645094615f4254887b0a9222fc103859914c6542c5324a638dc21c6436a867915e1081e45f864510f6152425484a30afa1c641038cbf0cf25dfc8d98ad904a22a3a45fc64510f6152425484a30afa19c42f58ae90dc216646388bb72d2e5b3c4f288bf14b61b742c9850b280614840a384131e0a5cb45314a5994b6295c9a28cc914b12ede37086710e321b54578c2650e621da445183a5234621341ce8347034a1adc2b14ae98ce2191443d85490952128c2be87192d9e279410386dd0b262edca01850b2366051c2908a69117e5e742098f0514c52b760968ae890f712a4251864504422b745e8887b15e2511cbb394e095e32fb42cc86e10afa1c1c5f786b318e22bc243dc5990dc215f443d8ba12dd21c1c44c885b0ba253841058cbfa36629925f6c57d10f71b5443d4bd195ba12a4251857d0e32191411082070a16164c36e8bd117da356c1288c47af462e425e8c67910f12b7625484a30c8a2f4456e4c1f840a53da602c9bf22912f46338857d2dd12ede285867110f12b7610385930ce212a4251857d0c8a2edca01472d8afa19c4be944a98c8a2b742a48839094612a432286e115ba152439686790a8a5b3c4f288c5236627ce1068afe918b29cc53788c50dba164c2859403268a14840a38a710826108424493d519f629ea254c64515ba152425482070dba142c8d989f315012b76251864504422b745e885990afa464cb4e951e97df22444478847226a43642b14bd189522b741038bef18cd2b765e884a90946191460286e116f25d9c5bb84891092224ca1b8adc980b12a41038b8517df1b7428589f297a32fbc25484a30c8a30143708bd12ece4f2457e4c15937e1c1a602cbef0bd619c43228c0504a22c3412f8655158130165f786dd0ce212a4251857d0e32191436a850b13e62f125f7c4a30c8a29b41034bd18ce2097cbea4a6d8b321b842be915a841b17ac338820c937f1d5c4478899226a216c8e485d1074a0814bc344a98c8a29b42a4872d095220e6a828c3c8e5b2de48d98a54895319c43228a6d0a921514251857d0daa1cb42c991b30a1629bc290925b268a104c41c84a914e11cb6338864514da128c2be87190daa564c1038ce90dc2166492d884d10ee5ec44598f732c8a1cb44df8c3a94db128c2be87190c8a1b545368b810cf251dc5ff8c3d04a2579c6334a6d8ce2128c2be87190c8a1b54af38bd1236619c4251857d0e32191436a8a6d04a23052536c6710afa1c6436a8bc50a1646cc36e86710afa1c64b6786d50dee59d4a4f81a517de165c5369477183e29aa536d1b30dba15f45368bf1229222444238565091256b46024befa36606b40b59166915f1b844574bd18ce2128c32286d5040e15f4af44bc5a8ee300a580c6710afa1c6436a947695832f143034aa58dba2a92425c8a517ae328c37285f28947212c36e84a3154b164c9fc484b89461dcc32282070dc2212ca708bee90f719e4af4484b8ee631242f58b7b0cf21b84b89971b160117ce2f58593181e5d9cab185f2894719144f286d510961bfc65f86dd0b2646cc285949f036a128c12888a510f61b845608bd317362974338854927961c1c2c08891111e226c5d88873226a20449f89489236e2a945e84ac18a160994623854928061484b9c8ac0988f1b8433c952d0bce0994285967f0e0e04b444897a50a4d21ee65f850b10961bfc36e949f036a09444528645094654b42f391b30b26088443d8bd7158a099443c85492ec24d1468e975f0ca65cda128cf0904a1128e28586ff0dba527c0da91b313ca1b545bd89391812312453a86790a92082c1288c4d09461b84bda870727e22244447889b10e644d4408948907b2311c552c3a5289a5df4552839a84a354b428585930dba1bfc4f297a91ec609440a3852125da5b7a65fc84b0c8a081c05a8c35177e1b8433c8bef9ae617ac6388b40816b5b3c0da8513280216241ce97710aee16ec2db83c3003e009c01a8497016a51e24eed44d2efa5b7a425c64510961ca45f78ba30b8e164c8d989dd17362e2c52e8b93874e152410595fc93bb142c36e86e10e2a19e41328b932f32191c32989dd181e558c9a28c7693bb179c2f586cf0df636a22e3cbbf0e2a099464d89dd2e2e334c2e3971e993719e4bbf8c8c981f099433c86d5263a140c3054bef90961ca43228ba318122fdc61a91b314ea1ccc5ddc5492cad2e8e0da8cfd2801212e32289e50442081c36e8593109646cc285903310f62e8cb448b9b17162f5c48c8a5d0dca0cdcb3a854904165a84a7895fd0b02) (ReplayFast.packedGroup 6 0x2a8c2a4842111b62374b634275946a28c456b80370a8e108469842538ac60834103833b0be609d420c82530afa327cb428bd284a7081c10685630be609d420c859306761b0419a822110964fe465e87f30e0e094c33c888f17a62e845c88857a26a5e02425c207041a158c2f9827508320cec36083350442356c3f9c6d527ae1fe41a382652d12311a20cc59306760cd436681b527fe15dc26d8a65025a53c4b5c8cbc84eb17cc2b18593041a081c366959308322fac13a850710960834ac98beb04ca28c420c8a350ac6164c103833b06860d0436686d5036a4ffc2bb85b714ca04b40a387f3006e16042498d6684eb17cc106959317d6081c20c85630b261b3413a965d109736bc2be887884eb0834ac98beb04ca28c420c8a350ac6164c103833b06821b1c36086cd044206d49ff85772c5e245c2de8a651ace050c0a38581071609d473c88788be7083436a959318ca2e0433c85f318ce575c4258c490afa579a425c207041a25242b1859306821b340da93ff0aee16dc532880f828e59f22f9c20d040e2e0433c959318ca0cec5ff86d52d725f04624857d28ed158e106820706761b3418d80bb0ac6152455b8c3d29c2274c64a8d93139e2f1c38a977f0af65e7c2c081b50aee5f0c69f4563840e0cec05d820d063632f42f985628e6716249fc45f3992a56945e345c7af8651d22b1cc3d041b081c19d834306821b1c36083350d9a564c45b85c70e66083440785932366158c2a285492b22148c290812d028e104c2d088c11712295a2d0c2652d6e51ea2b1d1b30b2619c42b185a10be615f42c0884b14ba2ec43708bef268a2e9a2f9c5f30bd61b848d987071122218442b8599137d215e2c9891912365d9c5d8952317162e9a2f9c5eb0ce25d022d0c5930bd619c438b8b390afa212c37085f28ac746cc2f586710e2e1d341db89171a361cfc05181a5035a165c2df85a12b5e15f4bc382050ba2215c42c884711264fdc2b145a18b26099459c96470afa1682407c20d0e66171c45b85eb0ce2081c19d86c10636203c5e586e118e22b9a407c5eb0ce21c5c40786e118e22c44bbf97211591203eb7d977f1931083645b820706860d0436386cd101e46cc1068549118e2eda106c207067622dc2e38733101e296453483432b2608345bd8b8516e21664462420d94b2203c8d987330b8e22dc103833b06860d043669593127208343708c14918b46cc49d89bf236619c4af191490ca6231c462493b980a29d249cd1b30b2617ac106859912722fdc49d8a7522925d9c4488c2910c2548c60c8b8b8a462ecc2904a59901e46cc39985c7116e081c19d834306821b1c36695930e9a0edc48b8d1b0146165c5db8a5914d35d9cbda4a59af0e19c438b86d5183d203e45b831b101e2de2106cc030dca083458647f584ca0d2c3fa8865282651ea4f9c16b15362aec29f969927151cb63968706901f310437089f28e67081c2c486c127f2171a396c891111e21cc89a93c52d2a47222e3c8b70bd619c438b820706760cd436686d501fa171c2c991b32e161ccc4078b8b0afa21e439685450a922964534472d8afa19c439696e917292e2e5e28a5d17ae2e6c5c98b8a978b0994305834719462a243fc86e10a9253ba407c5930ce21c5c19d86c1066a1b34407857d1603310c291480fa366164c2f586710e2e203c52e8b8b0a921b94b508bef0b022e9c9a28bb0901f164c59c860b0b4316042d04733a3660cec1a183410d8e1b345db880f0e6615f433887170daa579c5e24733981231345fb96570e65203e19d86c11602203a5dbd1b30b2615142a495910a4614845378bb3828e2e262108036960315f48d986710e2e0cec36a8b0117e229ac10593cb29ee1b8c2cb953317f9203e8d9880e8b8f081c07e88b70ce20cec18d8bb3176e171c2be8bcb0b322e64b498b888b8f171c5eb4bb797660c6c10380fd116e19c438b833b066a1b5413295090b8e5bec64d4bb3840e03f4b68831b116e19c419d8c351882301c5fa85992d2503f62e680fc96731b54ba548b7840e22dc05d8ad98b26588a3f1c3b70fc6245a45bc0bb0b2619c438b8207066a1b34ac985cd15b222dc1328bd50afa5f1a45bc593068e1fd4432947b0826149c09688b695b3081c05d85cd236619c438b86c70d821b54ac98c1314fe312c105857d1aca4bbc63483a52b5a1d24618873f09125a3a2e6d1b32e16164c19d834306821b347f181b50aee5ae42dd8dad0b9a051c07080d5006e08bc24980bf03a529962c9852703aa12e4add48018a1609943058879195a2edc370973a840f299455282068947164c43c97671a99081e53285930946081cac98221117e2b646868d9b1b862f7433c850b10f215fc6aa88010dc21b946e2825119512b6656c867114ca22fc25182070b261b744f286d50a1646cc5e886e116722f3448e8a5f169e1adc19b8b8d0dfe527c0d28acd17664d149f88ba90aae27745ed4acd8e2e15fc5664b4f8a1619c438b8c50967319c456c85eb09462f443708c7114ca142c38b88bf0b26081c1328c0f10f245043238653176e2d3c2bf8b390a161b744f2934527e25a344ee8d2097a329948d9850b15b219c438b88bf0946081c2c98bd1179a2f8452f8251171a1b9419b8c5197de2ea49a28bb3280615fc621c12d22dd2fbe329854b28fa5c9ca784bd194ca142c56c85eb0ce2))) (q (ReplayFast.packedGroup 6 0x5b844e489c51a762acc0da97c3277102d610685810afa15ec1a5833b066a1b3405d8207044202d413a978d2eda5da44f689e927e21b94129427586760cd436681b52802536cb5c85770b6e2994096814704ea1b84a7889412dea30b213acc5d220a32ca05ac20d0b020d2c36080b5040e0884254425384ea5b1a106c34b0d8e1b3405d820704420c6c2c991b3041a152454f94030a42564446a814708425b1a106c221016a0d2c3608253067602ec103820d01760d2c19d8221063646cc05a86c104a61b1c36987172b261d341db8d1b0b2e307cbc3420d8da657a4106431b844202d41a586c104a602ec3698207063636242518d6f199212a6b908d3a89470c6c11080b506961b04129833b06861b1c19a86cd01761c5c10381b50b1250042bb85972bc2121c25185450a9230e44f9822324ca45ba251c221040e02ec18d834b1b1250042cb85890fb61b8438386cd0b1206d42bb8343111e226489a885b236217441d28205073e4694a0f81d301c2171a20ac75707e10d2e05a8aa5016a081c110834b0ee65b821a5c31b016a02ec10382210ee60d2c1d896bb0dfe5de40d2837f082a1b4c6c486e10e0e22443f888470946166427d8bc31872269c5a244a38e2e5c3c5e7434b816a1dcc18d80bb0da61c5c10382211b120d2c2a28d6f1786342c2cc867510ee20ec45088b310e22114a4495b52f62360c33e8f732f890d2e254871718725e8c6484253ae422ed2106c71717ce19d4bb540b58176081c110820d016a1b3419d80fd0696164c8d982530afa5da46718da717762afa1a5c7172dc2128a05ac20d0176081c11089e506961c742be80b50dba22fc28591b32f1a338c6d389e9157e4fc437085492cae1c1c64e8891111e21cc89a948913ba368205ac207044202d4b70434b841a02ec10382210aaa22fc8d9834b2e0e19d45f38bcf14c21b842cc85492e990d2e36987170696152454f8abf15aa4d146648aaa86971b4caf386d319e9094e38b82532e0e19d45c78be717262982129cc4504a60d2c2a48a8c8aab083405d8207044202d42aa84a90dfe1b4c38b85590a922f0c6c48d6f1566496c370859902c2213439897b1074a46222acc6d32bce1b4c62e8be7199609745b345558e2e128e25184a98cea2f0a251c6d310ee22cc6488d8919ae5e046b744158a922aca129c6d32f4657a4659420d840e088418d86dd2d72128c106831b0442081c05d96b90dba094c8d9970b06760d0c1a086c7066a1b342c986d30e2e12a443b871f069645bc40587f918de2e3c64e8a8d025a46dc1a38549041636b41d296a107ba069435486ab082912a63698bb728ee2fea13ac4252ea9083618d8251041a088418d86dd04a65ae42c980bb040e142c8d986f72cea527c2f381a504ea128ead6978c84eb1b4c38b88771016224413a834b18de2a342a4820b236e4f2c66583dd074a1aac5c784158e2e0b2ca1d434b866e2c0213acc9d22922afa129d5ad1769083618d82512d720c6c05d86d30e2e081c1108bfb16fe5db4a3b85492c2102ee11082072b262f9462d86d70cea02ec1068dd104a60d2c36683350d960d0419d8275040e0884ac98dd10176164c36e81b527fe46642bb85b7116655fc532434b84a6081cac98221041a37445f28c5b0dae19d405d877304eb369466497671ab9094e1039593044208346e88be518b61b5c33a8cf304a60cec65886e9074e03f46d297772f2d094e1039593044233cc1068dd117ca316c36b867501761b7450d8a1f0e2e5b3c45f8da52eee16646648877107635744598871291255e42858dc9127a32c2106c221040e564c50d8a1f041a1d3437b87e2841b0884103959317ca316c33a80bb0b261c5c106977704a61b3419a8b0084a7081cac982210e2e2f9433a820d2eee316c05d85930a1609442918cb1025a12b2106c221040e564c62d80bb0b261b7450d8a1f0a1a06d445f93ff0aee0cd436385bd14ca58bc09696911ab9081eac982070d9a0cd41a08343067608341298c531b862f746548265068e1fe444d82750b261b945048a050e0a194c29185211766348a13ac20d1afa094e106820706860d0419a86cd04ea164c1a582530a4614840968143028e104c20a85a1123a248452f80370a9610845d4441584ea081c366859304a6148c0a381430a420d2c106834114ee24fc2a584211835094e25484a3069609d42c9820d040e0cec110825315b217ac33887170daa247c20a8555171a2f345f08b9d27f60e9c2ac9531297915562f586710e2e2002129c4a909460d2c13a8593041a081c19d83350d9a06d49ff85770b2e16dc2438a6504a604b43fa44a989460d2c1068b7d0952315a251c4a32d720d2c13a85930bd619c438b820d040e0cec36083350d9a15545c68bcd0dca46cc5a78a5e8aab164c3058b392b5a5eba251c207041a5ae41a5833b0d822fe437286710e2e1b5432293ca8697564c106820718aa1b3413a85930ce22f7c19a85eb04ca5d2445a833b1956282c507871706860d0436a8b390ac6371c37485cd1b3a35349f88037084a149c096834b0fde128c35c8ced0aaa55e22e6c20704ea2b642e64563ab26081c36096b92b5a353213ac27501760c6c1068a6284eb02ec106820706762df45fc86e510f5094e5c68be10dca1cb2106c20706860d043669593041a158c2c982530a4614840a1814704ea) (q (ReplayFast.packedGroup 6 0x1cac8864c5586ea50e41c848d5971231420d9c1b311a93146289952a98974b7c2ba4c4781a644b2622cb8b14ca1a82621d67112ce59bc031889d18530e9c4aa4c0981ca47f205dc6db2bbe1d5c36d91ad0eae1b6c05d872697fb1b2c12293228177302411385950eae2ff405d4c1f83ee048c0b54c098eae03fc05d832d29620b941f883b1072e0e340e7813b01fe0cb41728393181209ac93a85950eae1b6ca108b8b0d420344532972d2a39306684e8f77053e433205dc57b01753056030861098131d5c36d8c090e4d303e2008036981315ec07f81c5017530165a1827f1af5100e005885c838b0cb417440ff88061b6c9fc81cb01fe52c45f540ff88061b6c9fc81c52e42072c60280ff07be577c3ab8c09016903fe3ab839d07e21b2c19680ff29461852602c4030db64fe40e295df2e421d5c02c918b180930260598b8a8573199415c4c0584da02cc5fec32d17152fe6206849497ef4cc42a04bf199ba0e9c64b49bfa36222144df4bef8cfe26425f5c6db0be52f7e36b95f697bb562ca374bdb861e0a425ecc3130d2d2f56089935124fe56fa5e6c4df08c92f161be8388976706ac0e881f10255100e5e280591766100c13685f90c212eee374942697671b6caef8bbb1766100c05980bd2a3a2f325e8d1730a012f3e2358f6e979b4e1c36186c9170214e25e3d1732f7e00da5e2c4030c2d24f62c4893c9777100c3084bb7a1aa2ed6878872b21e924f628d81b3127a24542bb493d8b1224f42b98497036645ca5d9c4030bee18420d7c1af0ae5100e36d95df016a02cc36d8403085210d4aef805b01422ed41348bb2976b02cc36d8403085210d4aef805b0142184c2fc8bb38a02038c51844038db6577c05a805b017a10fc20186db2bbe02cc2fb861305ba0ffc2808b8101d251925c5cb8b0d412ea61c4833b25da0d841cd4215835a0f1410a815d04052e9e0e681cb03452e8637e8b9d97121b3a5cdc03d00f9269e4d38f292ada412a5cac2010a812e4e37f961e97130cf45c44b9180b64bda5c6c6ff02c2509429f80e708c9299606a80d70d2d269e53289a69717135c2804b89867e00da5c0c4d50a012dfe03188f096f70c441484b4f953615246844b398dc2476a312c6e10c492c061c88b4d2116419414d8f5a95b32ae48ca8d7e95a3193c4c84ac79ab212246cf4aa38bee184a534c5811a85299615282991e69298e9d8854094bf0e248794a5d9ebe2966863829f211d295e37f8517067e1b3a518c5930a2200dc09f852294370c645b78d350ca2375a505d4b51b2927fe0b094110a82145423249f3a22a170c0ff922e93db05740cd49e98dfe47324f2cf5b1eba3ef24eeccc119b926fe3738cb6934f41f4ab68f4a904301ac410495d80be05224a0c0d701ce08ba49fc8c120fa0a8c7a5493d8b1215c249dc8fb0c9e280249cc97b124323ac3278974923f46bcb27491b941623ec4ae950f1401246613f918e922f2d7c13f8dbe91b702cc0e948d58a3615ca462c70524ae318a460c2a105563cd245fd5fb2b6922deb198c4090f702cc1724879835a0714075830705c921661d9934c90af13cc05a484b974a152c52d480f9a1e152c55b48018df618f23fac53f26d614e2322c6cd27e206d432247f38bd6548a3f1c2652f311cb6159872c8ee706d42bb4731958615fc556472d890e19b2383c0d501a60f42322c6cd29b65bd42bb460b87220de22f9d5df0169173618283d08b8f341c8eb45b7878e475a2d6c7150e2e364a2d0c4131e09158e2d795328ab3006c0a496c08aaf0edc9b845558b52500227ac3c501d5139611291e689535bbc5bc44a3835a578220cc9e5016a06d4bb8919d004e03ac24885ab27410d2e1e581ad07390c6e20b86572a0109d61e486950e7d09462d9874284430f246ea839a841b13d427280ea840f1d2c2c785ad197502d61109593040e02d46dc89fb017615ec07e825104ea35442bf8d970a1a06d410689050aee0d044074275a3664d1456340fd817615ec1038221016a27ec4ff95931b72094413a86cd066a0cec6278ca50dca53c40968527063635442bf8d97036a03f40e881d5044e528a18dc6cd2d7909d612886dd0176081c11080b51b6e2f6433a95931b721b4c4fd89ff2d9e08346cb857f1aa209d46dd850b268a4fc468f855715e236d213ac207016a088405d8251041a365c2bf97851aa102ee1038221016a36dc38b8bd90cea02ec3668335189e45bc0968d7904a7164c29140bb840e088405a8db70e2e2f6433a95931b721b4c4fd89ff2d9e094436e8593017636ec627825310ee20ec65288b310e252246da86fd0a16500c29081471fc102ee10380b5044209446db8bd9189e02ec129c7170cea164cbe44251840e088405a8d788177094465240b5840e564c11080b51b9a09d405d857d1b46094c6c242758a9236148d98ad081770884ac98207016a373405d86dd0b26094cb3d8da318b209d419d8caf0dca5e8c3838d5b27f2223c6e7885719e109d61108207016a02ec1298da30b261b74ac98dcd23662b4413a8dcf0dc2166438393f911325d146784275816a081c1108c590176094cb3d86dd2b2637346ad82512f4632ba129c2212b26081c05a8dcd18b21064106c773117d02ee11082071b0a02d6103822101760d2c366820d0af6160405a854904a646cc2908a9f08562aaa129c5810d9a) (ReplayFast.packedGroup 6 0x125a6a8c6d52c250cae195832501d534de2bf87689a4b162ca7a4d2380a2023a664c05f087d33060859248845308a438246938d264f8a2d9c5b3270132e61839482877f0f041df80ea993716a4637cd0f0a8a35f2622cfe91eb605c48074c438166581a614c05501252fc605080a709812f3e1578f69179e3dea5f7c1670a7e2f3429e4bd182ce0de25d4cb89172506aea12812b835604aa5cec16128222c8636694329603118c3478f1495a3028c05280d901b64d9465c476dad8e00dc09d81b10a2e1db205fc0fb017d2a662fb84290c21286e6648cd293cb1ebc3bb48b78c6a1b3a43cc22b2751167e33f8c3a89eb1bf432040ffa902325a05dd069193641d205bc0ff016e02ec21a96810501048637e8511173902ee5f581212b6209a405b951d087610a42fa80bb0db6577c27a95cf146113d62c996c102865c2a090c0b70b2650c45f5843902420cec65e86db2bbe02dc214843b146200940688bd0887317e4134861282432fac05b8593017603fc09084390c2e2ea4308826b04d20b942fb8a9915460b04621443981762fac09086db2bbe02dc2c980ff085210ec8d9970b09ea0b94160843889eb0c9c21c82e704d22c8221cc2c318862a8a090d6712cde018c5bf8ad117dd02de05b951d0242109c2ca8beb2b6209a413585f501fe1b6c393843905ca029416084e709ee1a644008071051e13d4551443982421b6c7e64121816e2fac07f81212a3a56c4135843f07fe17d4a1082690db65a7c21c86db2695048605b85f52a3a2facad8826b087e0ffca10826901fe1b6c014802f2d3e048421cc2e505820a3cae64121865e0b648ef86410c7e1b1c3478879203102de05b84390b2a2fac05d80ff0db6577c2cf89e509ee08bc0d681f303aa0e74090946a8b3f1b6c2ca934b05d110e621c80bb016e2fac07f86db2bbe167c45b89e583ae074c08f946a916f2504949459f8db6577c1748617231a184c4ae86cb2f72075c0d68f1e8873163c3918c45016e2fac2cf826b04d210e405d858f2e160cbc2c78611170217dca378b208b3f185c21ccbeb016e163c39180bb01fe1b6c21c826b087e508462283ff065e0c9c16c8b8128c910e68c6895d0b12163c2bd839105920b9c17482b329560cbc04a859f185252ac2c78439039e311c78f459f94162c0221cc58f03820e641cb87b3183e33044f288b71ab2277205bc0b717d603fc50d82e5058231bca5584390176167c6908c431b2a2fc45a590bf21060a8486b4c6f9436163c5e3c72318892ea6134826b17512e3605181ce94372fac5c6826904d6286c21c966f1753184436585f7197a2c825c6c617143710e45f586db171a52948af826b2bbe02ec21f82d9064e0b2407f86db175236540b68d2117e2286c62383d0971b2fac21c82c9017603fc36d82e729562e3430986cb0d864e340a0805503aa0e5c6ca816d0b3e50e45f88a1a916f418c7dc8f53116e3d725c6c0bb17d603fc173832708720b2436d8d952842184c36586c30bee4e340a08055295605b45c68d231a422fc45e38d24971b2e341c44c2997be36346a08d751b221224b124bc7872e0f440f981ce916f420c14d8f528b9f363433f8d908873173c05bc0ff17d61b6caef8595017610e41408611016e4d2c36585f722da3d3c1728ba318de52ac4f4443997d603fc05d86db2bbe10e4134826b0b2a05b416484271f9a0b9405282c12956167c6908c43154601b4b38896700c630a450d459f871231bc19d8d3688730b9c3098617014a0b0ca5586c90d961b0c2fb88b7087250345e3859f00de2e8c1bc838919e71bfc0b0853e98870e5c1e881f303a5173e2e78c4319e62fac12a86db2bbe03fc9a582e5295634846a88ce90632282cb4594809aa30c648794cf397d609a413586db017603fc1c4833b0dfe4e3463781b519e60b94a558d37872e50e2679ccbd0db6577c80c8611036217dc5e34c438b9e2fac0b682c9017603fc17394ab0c26185c36585f7087e050402a81d5072e50e41c48d369437349486b45cf97d6173c50d826b04d218442c785890d9617dc45b8cbd178d2fbe0318c4317de59aa590d6c7006e06c480c4aa3806e06c4bca4a1b8b9e185a45bc6cb0d9206c409d876d82b604aa2e7cd5107fe10045f58cf30176163c39182c901fe2a8c12a8c4505b2457ca528d210b9e22dc18c89dd0eda282a45bcb211882326450d8337116d2c862e78c4516420c643b6c3152162439c877908f1ebe3f046ad876d013a01ac26282f501de0ea497d878a96432c8418c8d5b8d3a426a551caa31aa135661d394809aa32fac07f843f04d60b9ca55805519e605b41648d378632348a692cfb921063d4c1518f5c9a47423c8338f5f1f820a6c7ae4d21867627a24f2cf5b20ca279414d908a9a1b311c2e14cf381760e2419d86db1a1a02ec67983889a1b17dc67ec6ff1a6d33ee09d92c699eb41cc7bd829b214533cea108b8d8b1e16245c64cf1872e073a676c5491a7133962d493ea99c7419c7e082cf2161338661a857f184d33262bf8cc699833f6c78e95871e0532fe37d961e997b028c05283a0996335fc2c08d40995b3e8c82d82cd20a5318e63190fa94d329a46c04c0f814e303a64fc2010739327664e90a71f6a0b3c82e4c9d993a0b2c1688fae993b3e94166905499371cac8384c6f83a649cc0ea4c69819e036c1994c63a212)))) (q (q (ReplayFast.packedGroup 6 0x4f8e39286db0dba006c01780a1019e03743ed84432a2614029efc5451af14f5e36d86dd25e94f5635d86bf03ea07c429e53cb9af6152455a53c994fe099456953a38d761afc0af853d03ea066a9d0c337074e3f829c5c12d0e4a5b029b7c6c119794d6e35d86bf2b354716240953e938b1aec35e845f0c761afc29c84e30a7e07fc34884fd1389275e3488cc093931a4435049c580de04b439296c101d523e636d86bd0d761b6436e86bf11f2275c4e48d87138a193c32c8d831a164d6c8e249d78d7a1aec36c86dd0d7e192c32a86571b1a275c4ed936f1a2123e636d86bd0d761b6436e86bf11ee2d1447c8b4b0ca6191c5938b4726df117c8e2c53f0c7614e40ff84e30d2247129adc6db0dba342c22f8d82a69b118c2a053238dfa0df298ed07526b21a828c2c1f503de46128d6c6dd23594c4612f8f50a6170c3caa6440d881a15b424e52fb849e0b1a950c26517d94a7694e92a0a5ef0b0c1d0436986d20a3a92cd25928054bc622f863aa58f09845f652a384aa4502950c52115612ea65d480369973138c65c529d8a162ac22e0c6f70b821d0264fc1fb193d42062898bf8a09f161c2b84f2da09e55ec796504fa09e0a7c14d9060a09f413c15290809e830a9c14c8f40a52f09049db431da34e0a9418e47e38dc219e43f152958a1633ca3d5c6dd0b0a1c9a376c6ed26921eaa93fc5992b6949ce02180f1015619ec95350558b26415205fc04f017d49962859410a4b750742c5925980be148292ac4b700ae280a926c0a5061a3302892c2fb050d444e2669558a22301041fc84a12b424286077807e8b9f19f42e7873f1b29427e82c9067218e0a648475059a0b20a9c14e907ca0b34164150904a8d471c5c2be86a2a12f425c84f91110c46449284bd113212e186c85051138c3e1874889522f8c3e188c7ff4c5b804202425fdcf931f123e54266823307ee11a46b24af396ca2c2c1328af2971f097412f8c5a96e32dc45fd825d171d2dc6130825f16e1486650f892d04ca253a8fed4fb01d5469e01f91a6a3cf0aac04151db807e01f28e6d589030205d480751cb852a0a441b291d0a36f04640d443678b161d64102941d0bca147405486dd2396047402f818926d60d9c8db51cb8eb2162c36e934b07e546de0e9806f014650fc1d8833b049e4bb45514f719ee215747b6431da52a0c728d7c35102a5469e152807aa337466c3bd519d85f621728cdc8410a9d46661fe84c5089d465601d807c8963134425851938fda22aa8c6c2ed06454626029861104e545ce081916d83e208ba8a9c1ff22a545261248309051d44b69f2805301aa4812886c0510291442608691058902024287dc61d2ab61f34437865aa1b34efc22790d5801e005413b50bf8802245284ed7350d0d41de033806906ad41d61888294a0e305840d04beda0e21aa45f65071ab461c12837c6e3262141a607b959500fd418e346863aa0bf4a8cb65505d8bf61184320440f8d9215cc2bb840f1229416e36686c70a79296e52d8549178141562888520a0a718dc24248fd8bd6219443888fd0c0d41361968414a06745b4ab7501980c2303a52cc075127e2962809c6230c3a439a7f4c2ef252d3f8637491a711093f6eb598dcd1acf19dc6b34fcda762134c29c4fcb858202d23b2c3f9009a1d927e1c06525413ee605280a105c623927dac03d022603d40d489e500f93ebe0f58fb29f4b132caae41378f4247c409b4fa3820e01b4100929c9ef7029418480ea9eef13141fe844c9edf044c0ed81a89e2311dc250936e9747172c0f092b28f2f00f43cb4a0587ce1c9a0aac1eb02a9280607b807e93f706d4366839c92e325c41be48c9a366232239cc6c70d8a06d439c93fe8de31bc44bd47338b0221da071c6ff01be1ccc37b86c701c601cc03785411746170a4f1c589298526960da839c931313341198d6492e30e9445748d3ad4a234a49dc54524b2472a399c0e30dee037ca3785c30d761cca48ec6f700e601bc28985b90a85246e038806f11f71b2c361837881c323ec0708f1091fb31b412a82b305c1038647e8a010dc624ecb188063131223f45008019004e21cc0708749123624741968a1109e219f44d28a050bde19cc33586690566122417089e3275a55c248ec0e10e922184031898911fa24ec50080e300e200a448e935b13f61b6c27889a51e125634393858913c6125484f84891409246e47e893b14021b8c382889710d2038448d867d140a17bc3148f092b19246e47e893b14021b8c3808705113620444b8874900e21a8418a8f6f0712246a7b7d6ab2a9d28463ab832d0d41038647e893b14021b8c382888f226a21cc031898909e226945088a0101c60384039807100de281434b85ef0cfe59143398669214a165c244958d286a144c4f148fd9ede195447e4f6f80e601c431f957d0cfa28445029257113a22441d288730df601c4039863f0cfa1904ab586cb13f60e6c1598c6c9ea7574430a4f4b885e547277dc63716f539e60b78fc284eb1d2413a4281817a0a023b9c5890ee537562c993de98db19c46364dd18ce254926e3c2012025011607980449b7303c49854ce58b0633920d9c589036536be2c294049b5b1b5cb394d9d8dae3bea6cdc17325e1365e17f921892171b544854791813e1e42321c0670c8535c6024846f07ee180c20f4d658c4648ac2ef4d5989e6) (q (ReplayFast.packedGroup 6 0x536c2a980a71e260ff426280a11de600bc00d80a30a2611549dc881f088a20ac8938f0e8a9b0d9c77e8f250df6563c4ed4367aee63bf463480dd01b60364050802f00360294051852d19ca170c79285c51e7213cc4ed852128061104940846722aa153477f8f2106ce4d922a6c0a70a9a20f440e8f771eb13ce62c589da99cb037406780a7005e006c05194db19ca4ee422284850a013cae05280a307421b3436385389e4b037406c87510b853c6e05180a52bd53bf68eb8efd0e1a28d405380a51e8e3d6434686651ec13bf634680db005a484c31f4ef79dee3c941688f4498d34b1c6348efd0d1a3c6a77ecefd14693c6e0528f49014e3db47ba866514693bf60538f6d143e3c6c27984f9136a3dc44cc84171ecd31a6050801b014a00b479c838104e63cac17380a11dfa02947a482cf18d223941538f4c9e73186406d802d051e3ce400d8fed014a3d2414e93e3246e48b29f1c0a51e920284ae28efca58f4b1cac993d5943e4e2e325890e9ee300bc00d89b5088a1224a6d89f69e37037406c8f1b0b86536c4ed4f1b81463c6c0538f7129fa27da9b8cf750c3a3ce2963c90701b6006c01682911e720a747f6c2731e55219e32a82611fda495a356cdd128fa219c35695fea5435d0c6e8529d8e3a49be32a92c6a343109424984c0a33749bc4434bc58a7a137c29f445b83e61af435d95cf178a03ac231845b2e392f1635e86bb061e0c4c31e49c58e4a4b7c05180ea88b74d1c31d434584823bea098d35b11f23b2c4e2919b068a04b435d86bf02624f5429f845b1789301622d853e82a319dc5f64131868a04c40cb91a1233605b447c86d91bfa393c75d803d022203dc0a84bc58e4a0424b608bc4938b23e4098834523364d6c36c8c050dba33a49ea86bb0d7e14f429f84df253a27120a8c07d0eea1e7ca1081511da60d3c1f08388a53b393c35d86bf0dba1b6429e853f09be4f54360872102164f8ca028bc50d424d1c1888ed306fa3a741a880fe978b1aec36086d9290e0fa49548bc4a343466c6028345026223e435e86bb0e421b6436e86bf08ce018c67493d50a7e14f426f89c5032e37f423b8edd02164f8c8ac89d70d424aa431e49c5825a067c081953f138a024473b801b2c0a0c828cdc34502620634837c8f91d9530161a28225026118ae37294ad2d95173e17080b48b3f05840cd43578d6a0d1a1a2c131025a0d140cd806f034623e435d86d90dba1afc1ab859f0b9e05841c4936f192e057c29c85970c560e94ad583b7193118ae36e8b110db6324413086d9192e1aec39083f110d61cfc64c9257112221847a88c948b9f1b740b08bf48b3f23e4098812d068a068c0cd835700de1af435d86c10db21b7435f834f07124dbc2e78c3f02be14e42cb862b180a310445f867d07364524a9c859f1879301639083f10d7621ac39f462b8dba1b6461f83a52b560edc62045cf826204b41a2819b03460d5c31586bf0d7614e42cb86d90dba057c19b834f26de0e24037814b0b9e0e947f083b71b29173e35f86bb0a721b6436e8b4b069e1af4360872107e221ac1cd91492a72173c6c6827f1d3d21ae18392b68c570cdc098812d068a066c1a786d903460e2447c814b0dca1c14448888f0fe21fec1aa83a52d964134190c62b0db61b741908ae68c571b6c36e966886af41bc098812d068a066c037814b034623e436d87210db21b74224919b02be05841c4936f253a35fc6bc8c37191e1b9419b835708c652ec1aa83a523410d5e6bd8c050bd218ac1ab877110d54a7673785cb1dd9466e098812d068a14cc0cd506f826204b41a2819b0e421c942f285c50a660d14098816d11f239bc6fe8ee1007a03d42388dc1a33601f255ac47f0a7d0d1609888f9068a063c76543458d761afc29f84810689271636d805304e6090c137953f22be0b923c3c81d10791ade35d86bf0a7d0d1609687252a7e075a190c261178504c647c834502fa39bc1a288f9026215240bf817d025a0c8494e89c50db61b746bc8b4304c230da190c34511f204c42a5854902fe05f49c5812d0d761b6436e86bf1bde0e441c686b7044e34241908539280a1e1c34a935e8f0f4554304c1b52d750c8636e8c370db635e45a1826108be35ec27886e30bd228a469c413182fe05f40b9812d0db21b7455a8c3f026241bc19087250c12075a190c3d30dba1b6461f86db1b0e2d2c130929d1bde379c1f083e91be20c840df927d1bc637046f543219bda0bc436d86dd0db230fc6c38b4b04c2379c13782c91bba03cc05583210f0d4a7698d8e84a0df1b641c88e451cca45cc6f74ab5825a271636c93710d6f08ac43c8609a5d637921a2c3450db21b7455c43458dba29cc47c92a126b60d12195c32b2f950d1636e8a4504c21c941a284130c122ad44e28a9b0a8a105c94e84f3154d182636e906f0ce22ada1a2c6dd148a09843048ab50dc60d1435b923a8c134e2c36e89c515361514558860915761b84a3e8ab6a6e30e4476552a18db61b74559490b8cf24a82304c72526e24b3ca5c831327aa3302284c22b0bc9005e1fd8509002d0d162f486e30e0a242c448834510c21822a13c783254d508e23e8edca84307a47d954138e4a1c8410e85b10bc945c6338917084531b9411445bf8b7e4e02a02d3d526b61aec35f8fcd01d54fee36c86dd19d21b6c5e482651b0d4fde36d86dd1a15) (ReplayFast.packedGroup 6 0x1b6c36c86dd0da20cbc16487a10f06242405784a7094a105c6c394a10cb2376c6fe84772bc902be057888701e2379410e933092131e843c180e701b201cc39283270592127c26080af110e101c0788de5276207bca4a490188ce0cbc048805111f238e447ac1311dd523ce02d93d691df0be4a3048e980261132473c8e720ce423c14d8f5e91cf239c151829d1e51239e82582a91e6923961d081f9073522d610e85e48fbb24fc52e47b597fa09ba25fc101097e2e022acc29d05463cba245c5c3189603aa1b4cf2d0ab20da424546f588d22a6a375c6031a1519a657c8ae11639156679682a705520a747994367820a0d4e02a809084e327bc21e4023805a006c06780db00461c041a983670cd20b241998271120e0a443db826d07124162138c66904e20b2400d802d0ab119a6138835306ce19a4375802f003625dc11e8ad08dd7028405296b101b603643db977329d60e941e88315047a251c99a89608cd3006c016826d0fb908f62b1823c8c9b19cc5664367a4ea31a4138435384e2006c016835324ea1bac65e43538046193c48489830c9a23cc27888f5091219cc2f7836706a600b406d861905221c640b686d3019e029c05088a1101219a4b62867d0c3a244c84b8fad0e921a8424083331e760b247ae423d8bea1a3437a823d0c75157e23e861084e3008c480865529da239413883671306008c480865306a653b44c786550e3202944a188ef287e5dfc47442718046240432a88e70046240432a80a51212033c06d94ed07a60ccc016801b04e22394329855f1306029c0508265195a122427887b486a7154c05080a30afa22d41a984f102861f9411281ce86a7248c1a9498f8ce219e4494490186ce240493a898e92031edc0118901003600b4139870101b6033c1478389213e5344199498fa96602d24c1d4f91305262e36486c520c5260e1b391b31375250e01189430caa239a491c4f3138522d62bf857d130613cc4c5436786ce4e12442c58f25d1199e2c5942a86cf0364067866706ce08ba3f2c7e5135215f44d147e58afe16044f347dd8046239432a864f124656c449247b5804626b432a88f48ccf5cac01184f90abe196432989008abf008c4c7865511e5156613695b086a726ec2bf89a0857b0e441bb40238056564c4ed802313ee536c2c48558847f02845c6402393b60d4c06c80cf2dc6564c011855313b60d4c50780dd01b2028c9c2977307c20edc51c85c32059008eac9835313b61c642a98a0f01ba036401180a7014200bc00d80a50146253c3db8cbd2f2a5c2c9c286d712ca0cd41d283b707ca0f8451c85c30b3222147f090c521da3efc85788b528d20b342af87e50f6a08fc33387dd05793396217938293b746cc4ed423d8db6033c3a4951d0d4211f411e933093b7564c4ed4c4b81ba036405380a31895296605080a30326074a1a9c35329be158c4e2c02f00362b422a6c28f0c790d4e1a9802f003600b401584f92aa90e1601d865f214221bc3bf4353870a0d4a1b4c2a305560aa4824435386a6537c1b3d27501690d4e1b383690a9a008c06c80dd019e036c8fe80a501460e844cc83528a9b008c06c80dd019e036c8fe890f06660e2452c4369814a028caf580db01b20294051883126c90d9e3db836906ce00b492f89c486cf0d9c2a68c698036029401680a307421bae13686cb0c2515361a983858e9e15348d44353814202944b28a2d121e253c375827f066e5dcc1d282e706a6095482f4369aee631a41b494eb01b600b414b80d9019e006c902826d070a0f44aba890f0712427a1c2c02d003609b406d829701ba0edc9e78bd912ca28d44a7892d147228b4487825d0cfe5c121b4d4eb06d2006c016826d19ca55d4496436998d25dcc06d80d9014a028c1e883a106d21b1c51694af070a0f849c249c5814a028c4e24ce58142029477b8ce51dea0b2c77c4ce5859a0b3c7934a1fa42206a21b4c0db01ba1a5c016829726e2187c1b4436786ce564c50f938b145a31a606e80db01b2008c06780a5014647f44e2c3a113331b1c97046f39f0e180c7c9436786ce266437980cf003646fc90249999332028c78d89c52d7625fa4e2c0db01b2029405183d326c92666aba8a1f1332243c32591d714592666aba93d5145a1be4346863f0c760dbcac14831814a028c1e395ea86cf0d9c3dbc0a501464d3a245d5771e450d9e1b38c6901b603642a6848b06d2187c516977323560f422b4c0db01ba1a5a1b4c0db01ba1a5c06d802d052e029c79d80a506d1122e06d802d052e029c052848b0ad23cec1b4c3691e86186c513448b891615a630f95751459122e06d802d052e028c78c80d9005615a4785816b0916044c78081891e69122e06d802d052e028c78c80a71e765dcc39d8f3f0aba079c245456981b600b414b80a31e32078c08c80a71e7615a42338f7728aa207a2b4c56908de3cf22b4d5751331122e0538f3b07fa13140518f19005e006c0d487b10f6e48c4418844d0916119c235849f08823cda2a6c6c719790da679886651e850d9e05280a306ce1b1c1d043678ad215341b3814b2c3a5dcc06d802d0c820da465e4569814e028ca7e8efd2ee6339406e80db01b2008c06780a701464b7c4e285690df602940518ef30d960e82779c0db005a19041b486ce99cb029c05185830aee1b3465e43678c3231a479583670a9a))) (q (ReplayFast.packedGroup 6 0x387c26784cd1c3657749d848f9815e0cb40ab84a5143e0b2444f48878fae129416c89090db652fc22c87250d7e0cbc19388f90d3a38744438e1709a25aa424e84f1135207bc0fa857293531af435d888d255218ec4d448878d3a387c16c86bd1c3a382c36d94bf0d760c9c3328ad1111a385431d861b294a288c4d484eb110d2b4670f87250d761c8435f81ef03e607d470285730e7e384470d872b0aba36c247cc32d02ae129450f82c901de23e4a5b4a1f8db21b740b6839128d615340bf8ec691f31f5c25282d912121b6ca5f8065064e0cb424f88f91c16384c34e809d0082387470f96a905f2385c1fc892302da01f43ba881d10ba512c0ec888d1c29248e36c83911c1d23e624f87d7094a0b6448486d9065a0b24b5488f90942227c0b683911d8123e647c86d907223b12252c7d7065a0b2470480af094923e60b6889e905f1b64b2947d788b21b4616d86c1037e0e8222cc327065a116407a80ef1cba499c70344a5913e1b640b6965288b3116447c8e6e88b31294057869d0d7a1aec193832d05921f5c31e863b00e2134c44386d109e211644178e7b1db2499c0c0889f1c2520be0ec80650082287c16d82df1ce63a1c74082f91246060473f882f00f9287e03a86d9143e09048ef93ad00ba5aa44f683910a9a3b1c7628e0f02f629760208f10943f0b247408e090302227a368c1d90592287c933824123be4eb41a7816900720174368807d0eea1ddc3cf878315a2054c52e8e4895a338746dc8e388da306043684a5da5221dd43bb879f0f06054c7108db91c05287e0ec8e851cf6287c8a4834f02d238f40ba815323ea4a4250fce870dba0b9c73989231cfe199468747d7815e1a7403286db0db20c9c50f8071294a0a44a558e851d0e00d41188e730fae4e1c73e861b15a11f5e34e8e8705f2027416484f109d65aa44438e7f03b2199426487d6943f1294057869d064e0cb450f926705b2242457c8a5d004e00649d64af9a70e26a476e89131dde3a747558ee1069e0fdc26688a90c4648aa4d4c6db0db226a4568cd2f165a19546934a5d8d3a287c16c86c109d623944434a1f8dba3a147438e710c3a0a8c5a344a5815e1a7436d86bd0d761b7419384a5087a11f431d89e70522585c7428e871cfa39c417e82a32225279e36d86dd003e4b2a3c4c2fd05461e22443c6db065e4aac95680a129811296057832d0592127c27884bd13060b647428e090076221c3c287790949055e36c832d13ce055c09d839082af009401581572556279c08f87250d820cbc1968a1f03a60b6c1d04a1f827613b4117415782ae1b6c9aa8e77007e279c08e8e45004a00ac01886bb0d820c9c16480e7143e05d47329487038e0ddc75f8e0f051e03bc0558e910f0a0a6c1a887c71ff1287e07389e7023a391408f8e5703c61b6c9aa8e7702ae01940878033003a009401580310e4a1afc1938a5d0402521c76485731cae026c39286db0dba074c16d80bd1d4a111424a82351d823b143b2855d143d297672286bb0d820ddc75f828f1d220a6c119926c93cf0cb436c8a5d0722279c7634a5d94ba1b0435f8725176529761938a5c959b09846114a5d804a00ac35d86bf111a4adc0ad8542941f0d3c06380c103d24dec767835d1d3527be36c95d893cf055c03a802500561aec35f832d026215349d1815b178a4aaa2a6c6d9072238ba22dc1311c5d055e197801d08b60cb42a6832702ad276e0af89bb993e14f24d6c1311c51055e00e8091004a00ac35d86bf090213ac07581570a7d26a64d4861d0c3e3b8a4d4ce9f0c363a6222dc32d065e00742a6816d0db64d540878031064e379c480834f02b2378434e80af1bfa37fc22d8de503ba05343d391ed135226b41488de90c3a0a74aad49ad8d7a1aec97849a9803a02bc6fe86db26aa379c01986dd08861bac6f9445b8d3a37fc6fe86db26aa379c00e854d0066009401586bb0e421b6436e93b11bf61cf44d484431be6180c6968d2b16561cac3278df108b6349a4d4c025005613acb2549a38326263e6fc81311bbd240636c83891bdd15369028946894b1b6403e807f02da0aa4b2940af815e12942a68edd1dae11bc76c454d894a0cb4057854d08ce1b6c36c86dd065e3fcc21e915709ce12f4480839113064ab40ae86b693071b6c36e82e712125c8a4bbd4ab294a0b9a480cec31d9611cc6f7454d8db20e244898ec31d8211cc8ab8dee894b02bc23386bd0d761b64193832d0d3a12941c48ec127ae456400f854c894b0c9c4bb8023111a24040578467065a12946f9894727ae017c9d144a5864e25dc011888d12ee11ec0ec834f015e0cb40b486d11c9a12940a94977920202bc23386db0dba0c9c19682c91dba37f4489843d27ae23cc34e8065093e12cc00d80391c3a3bbc773888d01de13240ec91b9078a0bfc76940af815e11dc4b0c4791dd5250e26788ac815f02bc4808dfc815f1b6419680af071224046f740af88ea11ac76f834f00460c9c19689010d3a22344a1894702ba02ba4a3c6d9072237ba4a1cdff0db61b6416d82df1bd6379c30189231bee19945b186591b99248e25b969a92271b641c48eca921300d401094c68da31b640b683911d8d129623382c908f6129470c88f31db112963d0878301de487a057c16d03b224042528153015e387423c8ddc894b378423c8e4e815f011c209890108ce) (q (ReplayFast.packedGroup 6 0x3e8a3c4c61d054209dc04e809b1f160e5c7c1427785de01a413b9143046208e4164976f1f15000630e80010f112d3e26c80730c3a0a84a2f8f8b047248b48be920705961dd47c3969b09663e4c9d593071de12be67c085331f350006000800d23e52b662998f808f973e04a3987ca95a301dc7c74a599f3211bc7ce4a239f1e22a60c78ef109cb11c47cc407780ee3e14972818d02463e0c0f293191f2101de0ed81e103be3e0c7cd8f91183e05b40c785331de23e647ca847100ee48c43bc956480ef14b429a8e010fd601dc9858f8880ef14cc1cb8f8b1f2a307c0c78ef11f3211c40b680771f3e4c0c1e983df1f1a0a7c191407780ee525c00393a480ef13343118239013a0bf403780691c023594227829f0536207c4129231104e3e347c391ed0efe22a41a78077246613940b6818d274e01f47c28f930072076c0f081df1f063e6c7c880a3024614d42968247072a4bb401b407781ea01dc7c29553021e4b92272cc1f1f06076c0f28f851f2204242729392943f3e7414e8f8726c23e3a507c18f1f1d27be081818b012926ee31183f7099a11524d6c235056f0b2c15b49a9a4364a1ca3449a38b7e03aa4c1cad9169e152c2a28ab0829b053431b831109c222541e7869692ef19e433b8bbc924715246bc490987aa40da480c52b0a62474244ac63720e9221e81d8f1d02f240020d7c5bb035d1f6607a923c8f83296c5e445c1971250ca2a6c16908b71bfc29e41af8b1206ba0abc7490b81053631b831109c205343a48696829b0c4431b84e10b821a5a057c32d029a02bc0ab89471bca268c0a68def02af055c05786d9065a116c1c881971c4a04c4735445b9d8e116c0abc0af02ae1b741979327221a064473240af829a055c36e832f065a02bc1a789010a9a0144886818701221aec35f92d28d6f0fdca25454d865a1b64057834f08b30e24717813113dd02be0ab832d015e1adc22c86dd221a153222cc0af0d6e0cbc22c808d0da3116c7634459840a02bc35b84590d82067402886d105b65dea368c59f0e4a1aec36082e703a645241cb83768d6f08140a6832d128e1adc0d040af88b208140a687250db61b64196839107120d8c1ae816d015e37840cd8df114b24a5c6f387c105920b6c6f581c3046a1b446f147c18d3a1af435d832712ee18ec44686bb0d821afc4dd40af865a1b641c484590d7a1aec9b487c10d3a455c0578e391c661f644bb863b051612048c48e270c064fda3ecc32d0db20e241b186bb0d7e013c884853e8f834da436c832d08b20e241ae8363059204c472687c11d9e225416d82df0f423a9c7409235046a56e22cfc6db259111660a684591bd23a6c74893691359116622c859f0d6f0cb40a6894702c224022cfc459065e0cb4046854d031e38bc22c832d065e02342a6818f0691153636c83910a99116635b8459029a1c9435d86c10db20cb4164859f07220e241be87d91bc237749d78ddf14b201cc35f934928211f6635d86bd065e1a7426984810c7a02443ebc02108c91f0670c8e4d275e38da2cfc14d0d761b04197832d05920de44808e0f1c8a4ebc7178051220911660a686bb0d820cb435b845906f2471448044598d820b7c16d80a1029a1aec36c8327065a0e441c4816d06fa116444681f9238a37846f58dfd1bc60a7497f44599bce4da4133ce810262389a0a6c14d01ea099c19686d90712167c1af835d069e0e440b687d705b6116405791db0eea1e7c90387c126f6031c14d91e902a639023e0ce3f112a48e471481c31ca50536133832d0db20e242cf835d029a0d3c1c8816d0fae0b6c22c803f1cc2397c14d91e9240e1dd4491459f829a0cb436c826707120d3c1c8816d0fae0b6c22c803f00ea167c3e0819b03861f6448482a91d551f663eb80750db20cb41338391029a116416d83890b3e1f040cd81c3069e05b41648235110e03d43ec48879cce38ec3688e508fb31f5c03a86d9065a099c1c8814d08b20b6c1c4859f0f82066c0e1834f02da00fc3ec8e471cb24b5c1548ed28da31b4490547d988b208d436c832d04ce0e440b6803f059256e43ec8779015e01f23e0c34f02da06241b18e251c5638c471480f505ee4dea2cfc14d065a1b641338389072201d4096859e829b099c36c832d072206340c9816d0fae053471081bf28a6388a368c7a1246a56e20a6c2670db20cb41c8818d07120d3c0b687d705b6116401f806502623a9c726809d046a0444507814d0f421d7c1fa86db0dba02e405e84451db20fdc1fc8edf2d363b92133c7d70da21f5c0ab86dd065a099c9f0854d8a9a0d260988ec684cf1164443816d1cca03d422c87d705b63a9411a803f062a0b2403d87750eee1f543d687c104ce260c09681c31cae56e40ed927707ae202c3f883490236069a4c1c0750345248e0578080921339547208e6101ea4b5a47cc1dd02a5221e1548eca8faf02bc22c803f0db20cb416487d702da0e4449180ef1d960aa494690a08faf02bc19682c90fae227c49147d7815e116412a82e7065e0c9c19682c90fae221c01f87250db2074c44f8e0701ea01f43ba879f072e38440ef8e0f071206241a78e19291a380a443c0a528091f5e22c825505ce1c940eb80a5065e0c9ca0244a589ba125a22cc7d7094a0b6448486db0dba11644c1806109e2111222cc6db094a52fc3eb8459064e02bc44388f90d3a) (ReplayFast.packedGroup 6 0x7ec7c194572472529c3d491751f26209c3bd8e1500fa146c003844f098a5172201c31d02523e7c77880f51f22076407380e500ca3804201834f23be3e1c01f9075051e452403d86190c6a18dc7c5877923a23e5471193b509963e5c2068f9a88073bc407a81d908063e1c01f8e5100f5100e0948f9f1de203d47c88e5f1f2a11cc72c80831f361dd40fd879f24723e0a18ecef101ea3e440ec80e51f1a0bc41ea82ab058e0d3c9909228858f3bc47c883d505e203d49f28f87063a0b241658f8b04920b1a094cef101ea3e440ec80e5169e1e347c181fb1f361cac0948f8d05563984455834f0fd64f943bc91a71f0d04a677880f50f1a3e0c0fd8f9b099e2d3c7c881d901ca037c06c80651c0222b41548f871f1e09049f28e59294a0d3c1b283591f2a18c436781291c2a3e4c94894a708061dd2456cf9b099e39f41a791df1f0e22b48a4809d1f1539f67c88f9b0e56133c33e80f503b248a44298d970c324f04a528911115a3e1a730c0f507aa0aac96e83ac9cbf039431b949c9cb303d40ec84730996208417f82f11f3e2e4e34e8f8c8f1b2d3c0ec8ef101362e4c7ca861b099a11cc3b1878d055209047c34b93840a052c0d282031c02240408c8b4f01ca3bc43c684c91f2e396420381d901ca037c0118ef11c024f941a794a71f2601848ac8c0f171218c45c9478d8232026c0ec80e50f192d3e07380d301ca037c77880c305f20bfc1798f8b1f223e34124952103fa07e47c28f811f0605d45a78e599f0e00fc15492d7069e0a3a5a7c3c523bd0a26039802301d6517c175830f060a3e2c7c48f8d04720a2414280f70f9a21fc99d8665169e3e5a4a1c1f304023e144a18f9a88bb0924120830f0bfa00b400f800d240a024472c8f9508ba11fc7ce93770c2a1bcc0ce8e0f26ea381272cc5fd08923c5271fc4eb2551376e0118df71f2238fc6ed8f8a9bef0bc417f8df69c7f0bb417c8df79f1a3e7c08684d72551298e7c083030522298c082809108ce48140b6800d1f0a3e741a7915722121a747c98f951f3e0fdc47c91772895298e7c0830300e23e3c1ae835900aa3e4c30c800d1f0a04147ce834f1f3211d40bb8a63012a12047ca88f922ee4472531cf9d00aa3e4c7cc84751f22014cbd086f30046022434e85c71f3e34b43958f9b25aa0e7250ac10925991e8e7c983f71bed00363d18e3f1f2a00347ce802300da455c7c983f71f1e4af48b1801f003a220450a8a6316f637dc7cf4a63851a298a50acf8f22c6007c7ce9157257a1bcc0cb800d2292285414997a11c091e8e7c787a31c7e00347ce802300da4af47c382a71f1a0c0c53147a3801a37ec3d14e3f9f1e040c0cb8481012937fe2408c5b22a100367c48f9d020600347cf8e3f1f1a37fc96d8095240a3e1c2338055053a396271fcdff1c7e3e547ce82a10206025498d846708fe3e1c72cc6f321f500367c48f9d02061a747c68e3f1f2a00346ff8095263611fc37986171c0938fe6ff8f9d05423e648ab8f9307ee11bc30f82ef26363e1c119932a978b119c23c846507fe3e4a006c4e1020601b40529521061a3e4407592cd05f607bc7c08f8306a2486c3d391ed001a08cc71f82828513008c30f861d1f2a4c3c7cf400d978a3e1a005c1e900ce0d440059233243a1f1c00882888017002c006927099373e7c26684cf09923e547cd8f971f32117cb4d917f2b8216a42dc86ef14161a0464d8d909c8b39141094e5783ba077c72acf8106de3e42729c2ed05960c7a728d1f5251539160b6817502d63e0215bc2ed056d359623d80f70eea479c0c089bb82163e124d6c2fd020e35944dd8f9509a626b47228e478c3a3e724d6c06d0f8a1f2491a917502a648fc1a894571f22028c96181f928be3e1c0758f8b060a26b47c64e45aab64b0c7c347a58026005491f87a5050926ee6b2810705fa188c2668e41293226ec22a8f971f260fd426884b300aa406a720c823104a45d48f6923f00220a126b2c4670902120c7ca8f9307ee13344dd8d65104600449824e3180da3e040ee8b8d22ae3e4c72084811f3a3e542a082a113763e3441193491c61390608392c31f0e38fe14e8f9c9c6345d48d78f909c5701b408280ea9c53077c178885c9c47027417b92329c3f06347c74e1b85de0bd47c692b11f15385697694509c273e3c1b18f809c23187c7ce4e0f849209041734e07820e007c8824e059f163e1c7c682e305960a9c5764e0387d23e3a6ffc1971f1d37ee1b18f8e9bef186c7c986f308d6512cb7e865a9bd75be40484de581020a8c1548f891bc74f947c34ddba29236e61ae8f8e995b0274ae34277820e09dc23392c284ef09dc07c8f85178b4af47c742779f3a0bf4266862318d2308c43e868b0fd6041c03690d9064607641d48f9104ee3e6c26a945f178931a61508f9c9847188c26692310f8e113c00a85de97fb3e4c258c4b309612f167c582f50472188c14287cd178a3e723c4c0f903c21e225e2c827292e11bc7cc4bbd80da041c5d9d347171b008c7ce49ef93de3e2c91687cd10fe1a1c3328f9715b315bc8bf49ef89be0804036945f02063e140ee8ad884ef0bbc150861d04ee0a143e68827099e1e240f581e11f023e142298f95090227ba13bc61d0542008c1778231001a001411c8f8b06160b1c1648397063e3e0c3f5877900fe3bc45c68f9b099e079c13b4b8d8616)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a60068f851f02077471889ac81a70a8c7ce400f801e3e2406981291de200347c28f9d02aa3e340f7829d1f1e3e1c96193611f3207647c0882322ea08ca0f7c1291de200347c28f9903f21ea40f78f81046705dc0078f8911f2092420641ef82aa3e340948ef11f1e0eb47ce800f1f12034c0fe9361031e3e447c3920505f608cc01081ef05090eb67cc87cd03f3209c0ec8f9d02523bc40078f8901a6455c04881f9004207ba0fcc1291de205547c6882703b2457c4378f9d1f261bcc23a865a83b33e740948ef1001e3e24233848109063e547c9861f223905567ce81291de200347c2800f1f12076415082ef01f20554233848109063e547c9861f07ee4364994863483df186430f91511f2905560078f891f3a0a840948ef101a6455c9618f930de6185c59584751f3104a67ce800f1f120a8c0fc80f51f0a07c40f781f31f023e0c7c88351080604a493687a722ea00148f6877b02aa186489241f983f2003c7c482a303b20eb47ca861f08e6436417d8f910cc609248fa8082875b100c1d6466383e607f47c281751f010eb63318f97013e07e47cc800f1f120a8c1d68f9b08f6020c3ba87790f3e523c1248f908f1b0a8c17e80008cc7101c0078f8905460eb4073917f037252520fcc00f1f120a8c07380c5075a3e6c26584c71f2a3e5c20381f908ce11e47c984b31ab2311a0fcc0c5075a3e6c2658f9503f21dd42018082875b003c7c481d903fe08040fa8f81075a3e4231ac0cb001e3e2430f84cb050e3e6c0ff82011f0210361a88f90863b4d5c24e41f98f3e03140078f8903b207e47c8831d1f3607fc0fa8f81075b198c7c241f983e607f40fc8f851f02515c0a7431d818a032c0078f8903b2039c2cb84c71f2e101c3e581f72929092e07c80f71f0a0034778424983b207f40fc878d1f01058e179832282ab020423c84731f2645647ca412983e207bc7c0920b1f05003e00781291de237ec20641298806055400781f11f0a03d403281ff1f3607f47c8812903b2039403d877d0ef21fb40b1828f229209047c58f872236388c7c684cf0d3a3e7a0b1cdfb001d055600780e501be0364700803f00823e1c7c9824105220a3c37e836d02c63852007c1291f0205547cf800f1de20924201831d10a5003e1258f950c6a003a125c40d02aa0394703829114c61bf43188f8d1f1e3e7c179800d1f0a0d3c09481d91c020d741ac8f910d9e0f5445587e710060eb4395852b1f35003e206834f001a3e140aa8f9f1f02092c5318f8d01f2003c22ecdb91f21092e069801f08b909267c0812903b23bc4201885301ea3e64a4691750ef6020c0aec47b1f3905567c0812901ca092c147815d069e18d477881751f0a3e3c0f781f503e6515c7cd8f910492055231acf81001a3e140bb8f988497034c00f824b08bb1174902424b84963bc47c081750c6909263d087a9246a209c4568231048209247c38f8b2b720b24165949b1f1922b61488efb0c323e547ce84cb08e6114a429cf8503e63e440fa8f9b03de3e0c09480e504960a44147815d0c320d3c7cf920b0f4e214c6cb424b9f0a07cc0f7824b04920e8a3c6d457247d11760b68f81081a0d3c0068f85025207640ce835d1f221174703815d1f3e298c17f8f8d01f20f5419193630fd51176006819d02da3e04206834f1f0a23e43d087af0a8210341ae81fb28ae07ec7c193511f211036006840d03f6073a206c0e5051e034c00f92051c0e057c2a0412981a603942068f8108ba04a43c6828f003e201e50792048f1b1034709445d881a3e0406980e502da11747789205003e37ec147445d881a3e040728f8f08ba0d8c9f2440d8f1a1034778840302511e3606980e5051e007c120878d02da481422e8ef08f1b0394147801f01a604a4048848101ca0a3c1208f870f1a3e741538b928f1b0394147824d1e2a0a52206c40d0516052c7ce8a631f1a0a9c7c3805304e617d48ab9188881b034c072949d05220a547c3801f240a3e741538f8f1f1a0dfc707833282533e7477881d901ca380420682a91f363e1c7c793e506c60d741ac834f06ca3e047c881291f0a07bc7c1945724161e843d387af100e552c0d4929f1f2e154cb158f9e881b07fc10081f51f0204a47c2415d81ca0a447ce8efb1f2a0a3c1a7861903b23e64237840d02ba3e040a987a922ea209c3bd8451223a001c7c9808122ae3bc2206cefb1f2a03941488f9d1f3211bc147834f0c32034c321840d1f3607fc0fa8f811f0a04a447c92050f520154413911d1f25103677d8f9501ca0a3c265840d02d23e02321c1fd172918d677881d904823e1c01f845d0c6a3e440f981fd03f23e147c0945701ea4ae231ac24904960e9431a8f8503de0e8a31ac2491f160bdc1d28ef10482117404e8f87007e01940ec80f5242e18d47cd8f9d03fe04a47c04635899605347ca445d9f0e0aa47ce440d83b20394148828f1df618641a78f951f3a054c23787a9104e114a201c4031f0a07c4a39440383023e6218ec67d069e034c072828f22920a541208f8b1f0e027417c831d12861174778431d869e0394147824d052a19f418e8e071e29003e0ec82ff099a190c910809d001e3e2c22a861929550c767ce81299de203d47c881d901ca037c06c8e0102523e7c18e840305523e1c7c7824127ca529472f836506b20d3c30c862f1f2a1b3c2398e591f36) (ReplayFast.packedGroup 6 0x187c7c4463588e6208c41391750efe054c725834f000637922efc24b1f1a03d47018f8483b33bc41258f8d060e0c0c1808f9f1f123e2c30e82a3245a1f3441381d91f2a11cca4b41d99de2092c7c683031f120a8c1838f9f0c3a0c047c5922d0f9220141828f9101ea3e140ec8e1f0ad701dc007816b0a660d3c94f8f9a83b33e04a39824b1f1a0c0c7c483051f220a8c1838f9f0c3a03040ec449d801e03b4011824b1f1a0eb47cf888d01d63e5426883e307fa3e5a22ec81d1eed0f8e239944a8753003c0388f7b1f161df43f687751052019401180eb25520c441878f8d1f3e3e4412582ab09924ef40b183a911dd0e8e0f09492863b172c1ea8212858f04341d6414f9f0a3bc4163814f17250b1e5c6800f10d60b1a0a7c175018a032403b800f00e201cc7c48f951116572414f84c500c60d3c7c88f9701064c0c39d877b07a60e8c3df94571f0639142e2814e858f3e147788f8d063a130c00780eb07c63e2422e82c70c6a4f1c1a78f851de20c7406484c3001e170c24e855328ae3e0c992928a858f3bc418e8175058d1276700856a88bb3e1477883e31f120c74700873b08ba12742b5cf4f1f2e13147ca863712020a4224ed457029e3e0a22ec00f278d0f8e18e800f111657247c7834f1f224c0c1f1845d28ae3e0c9e3814f819244542a99325029d11760078e01278e44542b58726874721e47a7431d86220c4c7c495c91f2101de03b81b11f05049e3118c69024d05de7088127a77e435422a40778056009403b81a500660074b63961a824b0c3c6dc828e81a7003409481771f09001614f840d000a0a0a03bc45d021e00cc0918f83013601dc06981251f3e0c1c1888f8d1f12092c03481271f2a14cc7cd95c31f2e552c2639202824f01dc0928f9f06223e24093830d1f1608e422e801d01aa0c1c7c6831d1c220a1218ec29f100e3bc2093c077024a3e7c1888f8900d2048c7c183071f1a092c06980e90136117408780330f8a1f1c3d7849d2465049603b81271f1a048c1828301024a0e8a093c127024a00c4700831d1f12177c7ca885302ce0a4a2efc31d1f12092c2ef8ef10f1a3e3c0918f83024a049c22e803106c61e8c149478d85563e722efc07701aa0074403431d98d2092c069807702463e0c04d845d063a3e6c26785df1de2391c0068f8500d2092c92887ed195a3e2c18588ab1f21177e06985df1f3a196e23d8f988bbf1e347ce431d914e01a412580d300ee048c7c1809b08ba49443f691ed063a3e442ef8ef1001a22ac7c245df81a601a40918f830136117491985331f2a1394611431d86163e2c11c85df11f1034e03b80e901aa048c7c1845d004a00ac06081e703b607947cd8f851f224d1c0069487061e3e7c7788f8d1f120a7c2998f9509ca444a03bc02b004a003c03b80eb137622b47cf88a702463e0c0ed80d31f2e00ac012800f00ee03ac076865b1f1201a404d845d021e00cc95f92110639034e4568f9f099200ac012800f00ee03ac076865b1f1201a40918f830136049422e810f01a63e548c189ad1f35034e4568f9f0cb63e2431180d2915b22dc0158025001e01dc07588ad1f22049c09280331c022f6430c93911f2a034c7cb84f7092d034e069802b004a003c03b80eb01da196c7c481231f0611742628a6303b626ea531ca5921b126b60f392bf12874844aa548b780560094007807701d603b44568f910cb63e2403481231f06026c093845d00661ca439d8f9b03ce250c7cb84c70aba4afc42885a681a700ac03b865b1f1228047ce407780ee035c4568f910cb63e240918127116e1354268857901a63e0c2688f9709aa3e6c2ae84d31f3e18fc7c484d31f2a188c5a940d381a63bc49b38f8e80ef130c4568f9108ba26b47c7835f00ed26b64d68a0f89b659224d6c1231f06026c22e84c30cb63e2403492bf242226b47cf92332462043c7cb954b1f36137c7ca862307fa296422749ad821e138c26e89ad1f3512760d484c50aa612747cb4a01801e0a841518f8d1c563bc24d6d54b1f2d250e24e84970b0e15ca47cc5331f2922de012802b001e03b492448ad82460e94092839c914f049409184cf099a3e6c8c18f948cb737ec32d48538c6218e436747a39c02198c7cf84cd0c32026c7ce847315a21d8a32dc031051d117632d82eb00620a3c32d87a31f3e0bfc22e47a7914e3e023d1c02b05d6009432d8033003a00c470096c70a2e0a44331c62f116d196e7c4802505fa3e7c00784d71c35031e06381ed00ee0d7c7c846358e523e140ee834f019e3e3400781751f1e0d747c88df71cc23e72206c29f1401100e270800f060e2e3471543ad860e492215cc0f5030201f2124c8811f1d08ce17c82b883f33e6408384d502523e540068f8500da003c7ce802308de03ac0fc8f8d01f208cc5de8311061a3e447c48f8b07aa055430f922d0f8e1fac8c642339f1a3e740838f951f3e455c9618f87054e1e8a0fcc06d09aa041c0078f9d004603ac7ca92a9060e3e24917863f02aa2cb2094c129020e316a094c4df179a04a40fc8f8883df003c17582f303dd07e67ce802300da003c083915725863dec95497a10de638120f7ce2b1f1907661a890092249055614e82a11f0e457c7c64129801a3e1426f85331f0207745e6861900da003c08381291f3e2ef47ce8f9100460d440758153061a1e9c7c591ed2201)) (q (ReplayFast.packedGroup 6 0x3e4a0ecc03f018e3e740068ef105560bac038824b00ee380412081d920323e4c9d5877d0fda0c7c0f7c2c90be50766120803f001a3bc415580c706123e2c1888f9f05d603a406d807100ee3e5c33283a927563e4c030803707fe3e542398b2e818f01c400792251f2e07640638f9483b301c400784d303b1031e038800f018e3e6c26a81d9971a03aa063c0711f3a131401f824b001a3bc4007802301d6135c7cf861b05e644e40638f8e807f3e3401f8f9c818f031c0f58f8081a745248ef82e6807f0034778802301a618640f781d91f121f2ca5282491f0e00fc2698f950c3611cc7cf807f09ba1dd422e8f9683b3034c011800f0c3a187c7cf8f95060e4c32069c00d1de2034c0388f890546240c069807300e21a7431f40d3804600347788077001e380406982a305523e247c38f8f2552477c120836506c6130c1ac84531c2a3e4c2698f95274e05b415b91971f09034e0fc8f9f00460034778800f05fa034c7c4863f04ee4ab40758f8b03b20c149168f910f92481c4028775075a003432d8ef081a70bf40fc8f9f004600347788077001e4aa426184631f2a11cc26884d51bb63e5c7cd83fd07c6209c3bf80d323be3e1c01f84030102114c0b6816a81a7003477883fd07c6209c3bf8823100a027c2398023001e38041a786fd100e034c3b1808101ea114c0b68f8506de177c78f42fd8046003c17e8f890f960c0ca528f870492100c1d54249801a3bc403b80f508a609247c2440ba3a20a42201c00d1de211cc01f84c325690bf60fc8f9f00460034778800f05fa09dc95680eb1f160764182922d1f221f2490388050eea100c7ca84cd0539100e0068ef1178a003477883ad810605b42b5947284ef0bf4011800d1de2003c07484c304ee0a741d5c88d1f290a76239875c84ef00347788077001e114c24e83ad104a05b48f6933d02d507e6011800f058d07be0068ef105460aa47c494a51f0d034e0068ef100ee38040018041007e3e4c7c391df048238541a7836d0f4d00360838f9d04ee034c7cf802300da003c00682c71f1900367c480d31f3e3e74011806d001e49247ce82a103f23e5430f80d31f3e00347c2830d06263e2c7c881ef24590a1e02a920484ef034c7cf8f9d004601b40078311020e03ac06984d71f3d07e608381f88413014c93d41f981a63e7c2018f8d09c23e74011800d1f0a01b400780eb05d60c4418683131f123e2c7c882a10472049430c828503df1f1c3f588aa81a73e7406986190c3604947ca4129812251243eb4125820e37fa069cf9d01a6455c7cc81291f1204947c3829d17f504960698f95099a3e748ab8f9308d60fdc227882523da04940948f8905fa07e4083802300da003c13b8f8d03de3e2c9168a1f1f020d447c8830509d603aa0fcc1071f3a01b4007828722020a847c58f8d03df13ac9564129825212ac09280d31f2a13347ce91571f2611ac1fb844f104e041c0358023001a3e1400794ab1f160be40f78e570f26092c71f8f8c83df52ac7c58f9d26b24bf47c682e31f0e0a9c1658aee8253034c7ce867d004601b403b863f0252014c12080370bf63c52094c67d01a618fc0929157020e01b400797a1025213ac7bd415585e648ca094cf9d22ae1bcc09281070046003c71f8e04824b3e740698f9522ae3e4c2358f99099a0fdc227882310a2041c0068f85012a05b40fc8f9b03c2172c2d2872b1f223e3c9b3854081a7134c7ce802300da01dc06981251f1a0a841538f891f0e014c120803707fe102c8c4412581a63e74011800f020a4aa47c4848102a9034e7ce8023001e034c7c481251f1a0414954412581a63e2470381251f36041c240809502da07e2092cf9d004607bc0068f85025204947c84129899e1cac455868b10521f9a069cf9d004607bc0068f8501a63e6c0f081291f220eac7c6824b041222aa1d5c0d31f3604a47c8872b099e3e7401181ef00da003c08292ad1f1648b43e6887f0d1504a62678f9d004600347c2800f0f123e341828e2a81a73e7401181ef001a3e1406980c903be076c7c889ef1f05034e7ce802303de04a47c6824b041221ac7c08f990902034a104c0691f3a008c03680770fd61f9c3e393bd050a556c7cb82311f0e101c029803682533e7401181ef00da003c08292ad1c563e2c182922d1f221f24402812906a23e3c7c0818f0ad504a691687c9100a0eac1d7922d0f8a48d411c800d1f0a0afc3408665195a3e5c104969b09e204a2435c00d1f0a01dc4558f911f1e063c900480783d607b472a47cb801e1e9608692a8856f05d4709429781aa52747c3877d0fda1dd43ea82971f221e947c08363056d1e963ba87d5052e3e4406a949d1f0e1df43f6879f03d2572c15bd12b1f16042c88d8f84852f0354a4e8f8706ba0a5c8958231056e3e2a3d1c03f01da0ae403f8f85054a04247c64005853e0bbc1258077001e1de43e38083000a05b4a39834f02d518d67c081e90f95177e7c883d325110eb607a8f851c3e008c1258f8d001e01d40ec888d1f2a11cc076806f075a3e7c30d92b701ea3e1450a807702d6177c4a086ff0a7213a4364863b1541114ea398f810046092c7c6800f00ea07644468f9508e6031406080c308a63e6c95b84d500e23e24500861f0f4a39042274453a8e63e04011824b1f1a003c03a81d9111a3e5423980c5018218d424e845300e2) (q (ReplayFast.packedGroup 6 0x168e18982010ad6074c0da911501464f1a2b5c5890b1e44522acc17d28c514de0bd8fb489cb1b2c19f833d13a913861df81570d2510b6216861689bb191c371923a893b1d341f783ed19721cfa247c05f2cbe110a22ec031006a4264a06844288a7017c99f420985b20822228c54f107a20fc40e87bd089a03240628210889f132c2e5844d0f0e153a224c4771746490415c440d82261e5a201c4c728d90eb602e9260875706942cb855d0af229d21d4d2c517b20e6a1b2c74f23a50c7e33b86731b9d0c7659986551a590c2637b8c8285fb1adc2668766856f014c049429d90c21fc4a938606852f19dc3388d4a85131b5c8a54285850a429483c829b1efd0a162ac8f430552414213bc6af2281092e1308b56849317ec230863a8427134425b8498801b00347db8fa705963ec20fccc4503f23f5c0bf8f0c83f305e40b98f0283d30cb41f641d99ef23df43958f64800f01c4003417785ea32b20b1d1cd110d0576361940e82ab04eca1e414f97e635fa093c6cb0d860dd2063c0e317b901fe189948480ef12e43a3403f81f20552006c00d21520b3c830400d85a20b3482b4005896e280c01096a880070904a52826f24d25472000c0011f3a0014001800d1de2042c7cc9473033611ec27e8a40800b003477880050f1a3e32014c1dd0fb1003e06a828e80170d44141400784823852002c10d0001000e000810d000200347788f8d1f32000c6b28f9c80073e640068ef102ba00347788f8d00063e2400287bd109e001c7ca85331f363e647c680031f120bbc0068ef1000203b4032810b1f0a06040f085cb0746084c7cb8f8f07a60f547c8835f0e0e1ca42d1855322fd001e7c680031f120bbc0068ef1053e001c3ba881d240e29647088285002a1142003c00d1de23e340018f89053e00040768077001e001c0b5816d1446020a003c00d1de23e340018f89053e000407680d1019e01dc70086ff000e3e6c2968f9908e21e8c03f80831f0e010409382471c2a3e4a003c2ef001a3bc414f80010996001c0f089ba800f00040768176800701dc00780031bf605aa001c00101aa38040b080031f2a14bc29b954c800705840b68f8d000203b406a800d1de2000c3ba91a71bc5000e0b0816d1f1a000407680d5001a3bc440e8f8f11524f947bb8f871f2e0a948d382970c3244745fe4001800e000c7ca8073007e031c7c482ef001a3bc414f824b00ca003c26980011f3a008c075830d1f1602740059233195a1de430c93ab22b23e4a005c00100063e5403984d3001e3e7401180eb0626002a000cf9d00023e5c04f8f9f00063e542698007007e031c7c482ef001a3bc414f824b00ca003c30e82891f22002c3c893bd22d60e9c3f3816280173e440f481ed15f100067cf800700063e5401f80c71f120bbc0068ef1053e092c0148f9100164fd42338f9d0c6a000429981ed1f35002e30c80c700063e5401f8f9f00523e440038f8905de0034778829f0496002c7c085331f323e6c0f68f9d08f60002093c077001e05b40b5835b1f1d00a60018f9509a6001c0068ef1007e031c7c4829f001e0a247ce400780063e54039803f018e3e24177800d1de20a7c125800f0986001c31a94731f22517c7c58029024e3e7c8ac8f93008201ec3ba8f9d240e18749164127993600a60148f9b007e031c7c482ef04960034778829f000e18d47c880031f2a01cc5d94029807e031c7c482ef04960034778829f000e18d47c880031f2a01cc00784cf098e3e7c7cb83132449001e0018f9500e60034778803f018e3e2414f8077001e3804003816b069e14bc2998f991f36133c2638f9f1f2e3e745c68407244a11ec1868f8b23d2481c3ba840d275600e47c98b892caa4562003c0c900063e540068ef1007e031c7c4824b02da14cc7cc8f9b099e3e7c7ce8b8d08f64b9c0028f910f7a3e3c0c6831d1f09000e00380c90005001e0068ef1007e092c0638f8905de0a7c708829d1f39000e001806f005213140038f96805300fc0638f8905de0034778829f049605da003c00d1de2003c91284e5007e031c7c482ef001a3bc414f824b22263e7c7ce830d0c3e3e2c91687cd240e209c3ba8451000e1032001c449007e031c7c482ef001a3bc414f824b1f0200a430c81271f3e3e740118473053a132c7cd80031f224d1cac195ce80070a7c1a891250f92481c8ba87752a82000c2064127807e031c7c482ef0496049a014c03f018e3e24177824b00523e7c093c4cd024d00a67c0803f018e3e24177800d1de20a7c125800f1f3a187c23984ab1fd244e44588f971f36053c0148f8b245a481c3ba9473010500a69268029132213c448a40c7818e00fc0068ef103b21e3417583111f3e0c247c5830f1f2207e423380e9049600347788077049209dc3ba87e7010622ac7c78f85110251ca13bc09d049600347788065001e1f54409882910ba38a434481ed03ca3e143948f9b1f0617742e182bf1e9e154c00a848f1f2d092617583111f3e0c247c5830f1f2207e40068ef1099a13242678f951f2e3e6c23e8f9d1f264eac3ba93531f0613c4aa241f9801a3bc41258467013a019403b86651f2e12c47c9804100fe1dd43be87ed11563e3c7c288811f0207a442e84cd1f2a13c4b4d41d9818e0c247c583111f3e00fc125800d1de23e7415581d91f0e1fa472986650fd63e5c3bc84b12756) (ReplayFast.packedGroup 6 0x34a489d8d0288cb18dc39184648b3f18dc39182c908cb0ccc35042e3aa7e065c0ca81d682b33f1481e93af2029048681290471faa4ebc7fe40d781ae04848a4835910a50486a9f800f05ce065c0ca93a90169035ea9f8197032a441a049c00f00aa11fc1ff81210122024c06b81950b3e1192090c47f07fe4e1c5d4847f0242176402a800f00da0ffc0ac86390c6e4f5c285859f027a474401b8c0f014a028401182e3001a426c4944ba988fe30a22cfc1592b8256c42204159ab62110a090c05508fe02441ff847f00aa4f5c03680cf01ae2e24232828b0c622fea007c06d00a609042cf81590122003c06780d5293a04843188bfd07fe2ea2090c06d00a609042cf8159001e024406780d5293a2fcc317827317fa048437e8c4506764e32622c06d00a609042cf8159001e024406780d5293a2fcc317827317fa109c5d44bf9a04641147e993af1ff50486214812097e7014c0ac809101aa52741208bf3001d15b62b684db17f130f637f853f2b061b345fdccfd175105668ab824117f630f45fe824100a601b497e829102b209cc06d93ef231130f68ab82410902560c8c44c23916e1492610c04b083d146e36785198a361462608d4e30a2a58f25ffc2250b1e074228cc519006d2ff602982730bea46225fdc053240a0354a4e915704822fec317918897f72fec8968053240a03545f9949c97f7014c90280d5293a455c120863123112fce120909504e5252e3a5894a97bb016413949e59ede27945844bd5a2ce20025e2c0a528e12ef607b82ab2b2a4eaa5d9d12f226e593a4f9c9f322cd003e0078090972b47ac5868b8584be09845c24b938a2614f25c6d0f92026423a5b0c0011fca0b347f34b4fad8e1cda58bc1fd03e24de46044b09807a03d40bd807a95f322049578f7695df1d34ab949ef93de10e4a8a4ad18d8e1b2c31e4aa1817a544a3e1c6d522e1011602292270f85272e36989ca94fb142ca019295116e0ffc2904a638dc6193c3824a5987120672511c79f1cf1287e2d8854c942b0f64931925693df27bc3084a019402195432c8cc494032c5c58e49f3979a560a4f7d3ef04d6185a4eac43913a926fe38083888b83036c5c485c0819b026c2ae84c70199170637f92090b8126ee07794ce935b132490e494b8e8201fca5c49498dae301a205c6cb081525066bc86711af924f666c867f19b524eeb078cea922b0bec17b907a92070e44205490181c6564247cc6c70a7d23be8ac95829173038cac548b7827a051401b48b1aee6469203fc10b00fd1abe37386ae8a6f076c29b444980821122005c2fb001522b62c291a091530a947a048a781ee479a445c1f526e51f6601887d88f931f248eb4887853e5242440c4c52b5114263ac850884931bec124487f85ba46ea2ecc1051bd512fe2ec84be90f303bc8ca486b865a0b82432c03b214121460c59172907f1bec82e483d82e63eba41cc0711ef520a637b85be904b142c92d48078eae5f32402c1111b351fae8e489be8fd3138c4f947e78dae332a3ecc01d12791f5e0f28bd48c8b164432247cb8ce253a23e4d57d1a0d1ece19e977c8f4f162465d47a38ca62d823c6c47d26611e26aa895d52acd1d8e02e91bc8d6f0b3490f46a588d61ada2e3c6c523f516e60a3813f15d10f861ff920e84532d2432a8d8481fb08a407e959318ca25244a585c72e5d08a63b18c5318ce1e342cc8c490b121d8c62987a718ce1e342cc93ed189103f661e8229074a564c632876318a603f460891b32a7a29f2114c22918ce1bdc3a483e12b2631943b18c531292252c0ab830923ae1d043498c5f0b2e16e4624857d127613f461042298ec6314c39487a704521a943c44229ab2631943d383e101fa30443b18c530a9230f453e926517fe58d41144789ab26319439487a707c21d8c629951f1132216c2e896490afa30f4a6a8c4887c303f4608876318a6082c41c40fd81fa165c3b18c5307c2319c352c599280231221f0c6a501fb1d8c3c483e101f91e4e346935e8f131d8c62995930f1231921f0c94b12920f8463387b318ca1e4c3b18c530f460e043748bfe8f67319c3c9876318a61b843d143e18dee16fc3d983e10f8b0edc82643e18dee16fc3ab83e1042e5f3499747b3865a1d5c1f694b1044e0efa2dec5bd27011eae196928503891e9e2cb878d8f1a20e23d1ca110cfa22e23c6c78d0f26319c3b18c530ea631942a4926a8f271d5c3b18c530afa30f43d58c488f1b1e3462c959318221d8c629816d18ce31941c88549115e30f41d296350a161bfc19d93b30b921e46a55839a8f1b2c240b6876318a6564c63283910caa152487947898a9220e23c3c45f0df6142c29c47678da657ca284c58f0a1101fe26b807e8ec71d548d68c3c8ebb1b74bb241e98eae07a23a3c09900ca03bcade47078df614fa0b5c7b302d504a624084d3020e01b41819109025237ac00d86fb290e4ec4590853c8de7065c04a46af8bde19fc314468b8daa342a344c53f023a1fd2205c37706f20c3c20544058a16500c290805f088200cc20283ff0a7214fc0ff818902d63c5ca9646818dca196e369925c893b0edc24e8d1a8c0f16e4b6e435784c21b5c41d871f10ca1fe41ab86068c6b15249fe42fd80d60bf22fdc1270c7910568cf84148b47220c1c4456b8ad6074c0da91150b46177e9ad95de8b4b018cb37889d1335)))) (q (q (ReplayFast.packedGroup 6 0x64049499180322f1206bc01901ad263600c8c3c89830064260451b8032146a28cc0190a31056600c8158893b006424e494b8032252a4c3c01917f5260600c8c2292f7006460843cf80320f3a4bac01914f91d8e00c8762916f006445b496b803227ba2e0c0190b8125a600c8b4e92cf00644ea45b9803216e203fc01900fd139600c84e488bb006422e495980322ba24aac01915e1105600c841482530064094495380323852163c019058d253600c89a286570064195493980322e8249ac01927dd122e00c848a92670064b1046ed80321bb2490c01920a9247600c89d6923700649264901803230921dfc019077d23e600c8cc091ef00647e6469380321a4a478c019197123ae00c8aa28edb00643b648df8032592a46ac01911a9216600c885891b70064518420d8032083246bc0191711191600c8644900f006440348d380325b1a467c0192f29233600c940c91970064bb148c18032545245cc0192a4122a600c92ac8fef0064a4147d38032517a387c01928f11c2e00c94868de3006495546b580324eea10cc0190431194600c93c68c5300649d8462780324d1a311c0192691177e00c92b68ba700648cf40eb803203aa274c01909d100de00c80368a23006428845a5803244ca270c0190dee09d44148749228e1b0465e834b09ee03aa225c6770ce23412212c6790ce22eaa1ded26f164d0e0e32a86471659038e38b871501c634ca1a3c9fb0ee505de366877281c75ae438c87171a31037e00c953527fe0b0c28c40c7884a5d5a039c019017a2894193832f0b2a50f40ea84e701ad01c6145844a803300642ef959680df07840bb406d866e04b48854019803201b427c8b7e80db240447b40278cee07e2012c5970a11006600c8027130d0066480858b004a1d6436e807100da00649a58368804f13e4063891d09f2038cac88027222e01bc2ca899e80df26e427c80e3129a01cc037853f0a0645144e740d1853237a2013c02509f24d6c8bd80c68033006401393ad0e4d018e1de837c804b009403195930721018e068806309f23c240634063804a03441c180632cde23c449980df00c609844c682550ca201c4037806d1152184cad886cb0d8626441be864f0dc65e4a06fc02501a224cc1c1966f00c623c406f89910c9e298c3718891112e1fc443483470d6a0cd4784899b0b4a189c27086288b4b19fc4ca44e180c63c244c880710c4616941d2943881bf018c37e956b131a59ac32a929d2851034603180df01a2564c4cb41f98e3234da070c0c100f9037e01283890e1613e407140d1937e00960688711004a037c46f88cf01c2162c9a28ff51fde3394466841311a6235a070c02501be240446740df81be07e4070807300e201bc2a086f109c2165c102812d126a038c45c853f123a171c4dc89590afa539c3fb885b0ba507e60a184e081bf01bc0368225034100960b6806f00da009400c87d32b4e01bc036870f02c6037c037806d03f206f403988c10e6e232636688f89183246cba7470f82da01bc036870e8fa705240fc46f180de01b40d040d181a201bc03986f10f9f1bfcac746f18de2232c037806d03f25614378c98701a201cc94a40d180de01b406881a102c6232a068c06312aa194406f80d100de01b410286f1119608bc0fc812d0f9e24cca7387f110160f6469283a713351f3e037806d11961c3eac281f88de3018c4aa820500de01b40cf812d0e2259bc372865100e201b44998337221658544608b7e8ca31bc44ba86510032009cadb82728ca31944038806d11ce23aa378c6190de21c0449c86510e1e01cc0388b8c8eb717a43ad470f80de194403887cf074a0dcc4a9870f0de11f3e33e865100e601c403787cf12a60dcc2e387d311921ceca1a48c98de222744c047d38c32248437847cf8de21944038870faa1e23aa378c97b0e9e1944378870e8ca31944071870b0f9e260478483888f9f1944070959312f6259c27889690b0225ac37087cf222e456a3e7c5491191194627c89668c9b089c46d463980be2c1a24ec3b72ee612722e7c5cf0c72372432b8d2e8c7319443258d2a8b9f2cc45b2864916d1167e36586c70d9a19049ce970289c301b4037819e8983139c27b848a88cb52ac9d943cf8db62e5cb1042e38d425afc06a80e90a010ab62fc82410c25080e1e7815682b31bdc13a874906121a8439e83cb256d04a627083bf061100060838001024301440484093851a52145ce40018002041ca9f80930242062c31b84630252080c31c8b9322fe05643504203831604a40838463001e07d42ee88390b9d048608384630c6e024ca9f809100360484299815f25521a84b2481598e461d542608500824300040ce40d7814657d2042c72107e5000600085d90c6e1bbca81838880030e0c1bf828d069e035c2819663003e4854042801b2a7e063c0cb819502da18e431b800f01265e8413c807505c61c8c39f859f08ca0ba418a888d285a144c2958203034a0ab45a28b271696194c5fc800102b21514a50858d16850006000809902423fac7ff8fd91fba133c17f80f124410ab6a16857b2f4236b446888a5055a0ac43e787d31136193492b8bf28c9b21dc18f8d42855b36b45d487cf055a2b3432c86551a2e34a43268d02959b36b45fe865715992ff66e68d5d0c9a36925d4cdad108e2ea45f9cfdb10ed2ea632c86551a2e) (q (ReplayFast.packedGroup 6 0x13f4075816904020af210ec1630002008c22f863f13321a343488bab033713f4075419987860f140754163800213ac19d845f2dae15040b48bf306de0e6c27e8838817710142258d2880330b845ee82e48003000428586dd067a1bf400c867d0d1a00e43128597017618dc2a1836d0cc502ee00080190cfa0cf434680390c4a165c380926507222ce41d2850b004620fc09385931175006600087010492006405d87f724c902ee000824900321c041c880bb02c60db43fb905a82c71c041c88001049200643fb80010492006405d850b0dba1bf442985388177142c37e863f15a219441bc854d02ce0b8a00cc8251fea13cc22040018032165c19e80010cfa1a3431280388003066c0b08199051a092401180bb2e06235c1ac84630002058a05dc0190dfa07640cd8161017606620ecc6c90a5618ea05dc70708c618c405d86ce8337066414680190b2e076419e86fd0e02008c1c884370f9200e445783a503360cec1bb419b82d21654260419980320cf437e80230c7e2b444b887c90071006619d8018807300e418e40198032066431b819b0a8100e632c80388337006401186910d1e0cf40b08169043a10da0ccc0190cfa54cc19e86fd0e0206641be83a516722e720ccc16117e60e447638bc482c7237c0a081988177008c39086a10f4a01be0578c088073194c5b3401980de00641b6905a803301bc011803902c24d342a0800101760d74838810b003102ee01c94110d7e008c03781610a8200049a6828d2a660cf437e816308a602ea0b1c8df033502ee94b80bb173900e6037828b051a54cc19e8a010e02008c1c8843721ea3b1c87884cf173a4ff45db8bb511360dbc408934d22ce403c4c381eb0072470c1148163096e02647de4229807243ac04f8163a01e019c011869f09ee430c04a80eb05e63d6c0f982ab01ee058c90b406f83b20cf437e8701004618fc5ea8ad108c605840b48391086e43d48788375099e01bc10ec4f701d501be845861901aa17ec1858095045e24fc86190ad207603e403741d989e60874348833d086e07640118aa283b31a44347875500462fea05dcc6303b252a405d421d89e60cf421b8ba10eaa08742d88c23051a478c608421d89e605843aa802309fe15049a68bd5051a0004075821d116a066c2bd812d2bf24c5c1144437887a1c041c890dd2942195432c8d0a867b0cf421b8ba90a8a0dca21bc4f3086e1b74285969f17f110de19e8ba0880b112c3398d0286e72bec32a8c1c867b1c0401184050b8e1b7428584370fee1a34317883f06e64a54316880f248e1fa40fa833d11ae260445b805513d9203e36e8905028a23521b9c6dd0a1618bc1c883728c5f18dc317870702d20db4628924686e7008c1b99115120a16e4ba747f7804609244078161252a118c50f828d051600044ba88b703361fdc5fe4a1f82c2142c37e80231822200410085fd12ea16143e49424901f0924285802307221944407870708c618c445d85910b0a1f2468648bb8dba496449c480f85160924285802302ce0dbc01b91d724b216148a946518c7e2b4480b4437880a171c28586dd0dfa1c04932854d0a7a14e41c88167086e0b8c316974e886f1bf41b686310d9d0b8e231850b004620044ac843701d649643918bfd065e1644171443781aa17ec5fe84372661171e5578d0b0caa2c9a202c6fd004613cc407858b0a1620947fa8405143e110441f8249051a19442e3480f9402008c4078b210b6222ec3488650917716c42cb8563173a308c1468c11074a22ec8e44b21901e05843aa8023269a303c27f86911641203e38080230722203c3488aa30b8d0dce37e837506e614cc4cc45c78d221a3c01184ff01d605a450f85410c6e171a611c0230ca13046568943891770e943aa88bb1022470a607c1610eaa008c5ea934d051a2fee27f8b2181d6163c45a4aaf8cb2194c5a24aa38b621942407c7010722303c14685630eaa1bf401184f309fe13b404a80eb02d2287c5518b21114a0e940f9880f0d42058c18a8bfb155e4c5c1444c0f8492008c400863f101e1b240938463143e3564279843d09fe025407587d30bf624fca5090ab21b619948714aaf955e15fc5534bfd8e461a825fdca970ca62a425fcc82508823fd24b8c5970a6625c25f9c6c90a5e13d25e2d3912a35149e3b18526975716c42dd87e89753306c3298c4e9743305c3298c38973b344c3298d88972f08040754b89a7b656025bfd4cd09c64d7a4c6c1671319252e2d7894a89d3058401194e308be1b24b1d84f50b620a3427445fb8dfa0c1418385fa92971d2c4a54b69878e3fc25a7c28b09e90cae271832a965b04fc01b4b078b0234ea578c7150e2e373a574c3bb01d5255628a8954959b104c7fa4aa38b522e4a47ec67111f92a7e05e859503a529f62cc959e8eb31d6411583f0804b0094ad54a31867607ec1ce49fb8daa53124f7c33709b9024e3a491ad0125275e3a491ac93ab193c69349cf90be2024636494b92961cf24dfcd2b153e347a4c4c3fd131126e6b6594e704aa04b44cf49a38b26142ca018521028e4be4344499fa87a57bc512499ba27e03f2403c1fd0a85128e1db9773100e085c82684a284a30cc43a68250932f1a749e04995876e5dcc3a68d45025320a409442518ba61a4c12843bd8a1216d42ef4093aaea342c6888c17077a342c3388d0e8033) (ReplayFast.packedGroup 6 0x1e8c18e80010072008c4b584eb0e020e242af84fd0d422ff43a485a5006600740db81b1068625a41d081f305ba074a2d2c7a3087200041498039004625ac27c86170c2641648ac8b470b3e05040ad88ee8b3f439430d90f48abf10e436d80010bea157c2cf85a52d05160e2c1838d04462164826431d863a000401c883f0df6117c3c8483f8f4600e4429803909fa13ac011869101d61e8c000845f107e216a429c00108be214a45dd6b51b6d15d633b8d3e837306e445d85750d9a327a45dc1b90aed22de1e581b6916b1bc416c88e4836f00cc00e8901119e0b040db80ea915f1d2401186f10d261a82095c3430a2e0594095485b90b62266360859e90b71bec64f88e5058616942a181fd183e0e7241fc45f0f1e1b3441f48539e2a18fc2fe9149003120fe0af8c9f0a8104ee09d88df02b6296228ccd3b0afe35ba0abc3cb02ad09260118593281e10bc28c86c9049224d241ccb071af1209627c80b4901f248c55942bd96b60af23fbc59323661a2637d845f0a161a24a01423b847630da3d2cc8f0b0232023d1c0b509f200e23c8c69d2dee18ea3c7c6fb08be1e3a34dc6910c7d1956a708bc30cea36121f7c6fb2a190c6662388f880730c6401c87010b260fba2e3cd25016d16e62bf85811b310fbe039821e877f0cb44ca4373877e2f6218cc039063101ce55480b68073171c36e95df0072171c2c987f70dba16e4393800106e60fbc12a80730df646cc4d145b98b26008c21c85191532236a1f7c3ef0caa591a039c02300e616e434d4655a366195234dca25017a1a6c06988008edf21ec5c543ef80020fba32ac701137e1954594854914810fbe63d865507dd00e62e3875d0071194e2c586dd278500e63d2880f0f46186432986590ede28045ac80390a8a1e42407c0010fee160c38085c70a1637541c647f7816a1d742e3472f8dc21cba3f7c7ef0ff6463a3f4cc8d0afe32022e3c5c70f4b1c0401187c9016d1e8e01187c88f234ff444791352af22ecc26783a7113620443fd88910fe22c1447f96cb17764594b3683d703ba59623b7c0011626196463d47598a962aca347c9590c79086e3ab821b07d90fbe0008b0f0ca62c4a10dc3ef0436174a331c57f177d130626095688ca3016402e81d68c6342cc48490a68c5f00dc49a8cfc800f164c67240018002001c01184528c172304a8e40638a2e18c2000c62f000e000436d870100461d24328850b0c162a64331843b11ae54b42fc89350776059c0314663800218bc328860b0a16001c3a486f90db61c0430b8611048e1b2c1dd806302ce198a031c6f900c6240a331c00700021b6c328850b0df2185c54c80230ec61492328c62f06310f361e68695126d18be01187c9000d182e54c862e8a4f163c9e144f589ea430a0d5c035006600840d544f585563d6a003c00709f213d228cc01d0876182c54c86db0046184436486c30a4d092609f8524843b08042e141ab8046230449a8610800f1c0400084f5000e06ac01184e50dfe08741c8851902ce25ac05a421d800213d40038023043a02d437f802309ca28444b5843916f609220d5c00109ea13c401184e50dfe058405a896b00661f6428b813b03550eee1488b7b2f1109260b3837c82834f2c32781410a9229120a0cd7b0c9e2d0a003c141000213d4a8e95b10046139438080072a3a10cc27595b109fa09241dd8217209a49eca1f4141828213d231bc6fd0d220a3431e46358ce603f2318c6ff17dd18be2859411179a33ca2fdc6cb0bf5182e01186170c2610ec49a45fb8d861462213c4270c21172630b84271199160ea588023142201fc0f4451986f214641bb45798e0202da2a6c5f713e513de18191ca89cf13dc27380ea8a330ab45ed44f58e0202dc00040078bea1bf436d80230b92295c0038bf30c1513a633984892d9113060078484889719f449b44378cee19c46b043db97123fc21c1c42111b50db633b8732830714642bc40018002087c27c8182867b0cec225420b8b061c9a0c1c001043e008c2298001086e10141b6833b05c613a419e82bd070618d4105889911361dbc42d8811132613043278da11fe2278c1d2812d07b60aac0c144c1800213a415e8437080a0cf41b6838304160b8c31a889910b6264c2608b5089d300041718437080a0db4323865516b6293458f820b0c6a226442d899316a613067f883a505aa22ba229c3c70e921be4b5182751462058a225c791287110de00091b30639101620286470caa2d6c2a48a4c880b0cf42a482bc863b101418e8d82880b191c32a8b46870733bc3278b1c86db000410f84f90002087c1d896bb287e008c27584fd1f9606b406b8414863b193c5a242e385c60c7215ec2bd16b10cf6525864f159d0c765b3864f1b950b8e323865516d50af63278db4835f144c0d74229a796193c32389231495087e3d183830f4627545954051833a068402896628003000437e822906760ec410f943e845300041d880b500462844826891d077608a2124c7570046174c4e480ea8453085c826421f89fe13b410f8f7306fa05a44548758843f008c508869101d60eec10f904c843b0eec1dc816283371b7428686ce82c713ac0cd40018002058c0a0c6fd0046117c0b084e92c76538cac1851303b2262c27a9247051607d44bd8089028227b20b1c00109d60cec000821d051a058c37e87010046))) (q (ReplayFast.packedGroup 6 0x1c144488cd710e61c0438184f113b904ae1c7812f007204ac00b806d0eaa1b94382888f226a224c112858f2966173c2f285970b5255e43698d77262e07e46a143998db6221427c80b6825f04bc1c7c12b0e02163c03984f9025504be095806d0072005c66687170b1e08943aa85e50b52286c340412b816a005c8d9816d007204bc09586e500721c1444987010da634e433981f9057a35b2095c039002e05b41c791b3025e1b9438288910fe215141cc8c27134233fca73812d12d60c741a1812b03621cda1ccc7170ce622da097c71707325ad4340823b025e35e21ccc717262e1a0411d812f160d0e3e01c870114bd0c7641481570dee09d418e826b04d21b6c37888df01d61db405985f72006073c1cc82e4863b534437892a501d50af63ec85890fb6096e4b5807280db46cc00b404da9b61f9200bc38f002e0134547854b0a9231f464a8ca9268a162c7fa831d191233942098cb52d4a32ba026c01700da013455b41afae7a03f2036c38f0a92152c00b804d1a1e13e46be404d802e1b9401c850b0b26148c03680fc802f005c0268a87002e013438b838f0072096cbac8a850ce65d64542850b0b26500c672852114d604b45418429139615142bf8a8b035e2a2212dc017009a00e4546850b0b26500c290825b14d501361c7854b002e013415e84f918e9013601c838f002e152c2a48593009a13bc6728d252eb231cc63f86730ece15fc2aa8c7689df339463c404d871e164c36e80170a961524aef804c87f751f435686e118050e2e4828daf04b704b420986ac809b329463c86710d124e0c2d08ca6802f005c05a972b071e1b9400b804d0072195405a87170cb6096c42b80390a76242c613857f0aaa30d212dca5b10ae15543318bae809b096c48e80170dca0e3c01c87010da6164c02687051122224c3f885c70cce10bc277812d1b5e539c53a8c2f03f229c212dc91d002e215c01c86e50e0a22443f888930da6511c12d8a791556539c0fc812d120a2afa12dc6e50e0a224c369812f28fa29c420981f91b5e29d2097c6e50e0a22443f894e70c56223c3fd833720ee096a00bc38f002e04bc5398039071e242400b812f0dca1c1444887f129ce0cdcb65888f0ff641dc12d8ab30db6577c1c5425b80921c1444888730e2e1b4c2f588d928fa096c444811707f61e6ca31438b94e61b94382889b102222443f8871713722a9c33986810b022ac2097c0390b261d74026c6e50e0a2244430804d14ee15142858a6f0a4210bc2098dd114f10136372870511221fc44194017802e1b6c1c789090dca00e4382889311221fc444787fb1136204448e95df0a921b4c61b94e7137205cc6768bbb0ce607e46c096b91ad9005e01c838f12122474380838b002e163ca7986e50e0a223c89a889110e6013461c855511aa19c42f5947d228230d4620841304aa55e43878597184e5924aef84891d89013637287051136204444787fb11221fc438b94e7137205cc98b8bbb0d02155446a93e8802f152437280390e0a226c40888910fe21c5c369880f186e25044e089bd0bd651f48a0833729ce26e4340804d04b622240978ced0afe005a48ec38f0dca00e438288910fe2247436e8593282e15242a58ce51066306a48ec039071e164ca0d85490dca1c1444887f110c2142ca018521025a104ca738dd1189d24264848a9312121b941c780390dba164ca0b8593152a15145488ce528165d1c54b4909871e15243728909123a301c66a92d12e56335a48ec909071e15242a586dd0b262474aef8ce51985247636e95df0dca302c673893b19ed242658c838f0a921b74aef8b1a92072d8cbd38be28aeb15d46c2490184c25b2a47fc89110c22b346e848f9812a555ca94965091ef051c09f8934871f1c0401c838f21e5157e14f855e8a77155428c425f95c219a412f8b72835f06bc9cb85a9262a14ea46ac58f0b9d1c0e3388702919f024c68947038e0617ac95088cd84aa104c38748b78b021a0245ac2c32ac11c6e074871a915f03bc52e454d8bea1532445c3c51461076637d81d88b9f1bdc4a540dfa9fe037a10fc21f0b9d1ade07786b684ef1a9c13b445d805a1172038c5fd00e108f611e87c890b7042c44547d980661f62429c0931a59109e2fb8426907f1c5c9ee47f780ca485a1d5c48707551c6e06e88f684ef1c6c13b445d803e1172206c17f08191e8e07c8e288f2f042ca024765813e1d923c8c17f0f2d16962d28bc88e5b5dcc480470fa3ee1cb414045a5974a15145e0459fa5da017c2224585882e2a9a282c54b157513d6b708d78880b0f2c1e4870e863b162c34442e387de141442a42df85be510a15ecc8f0a922a1a124c58519c906de42c81b68277068c08e81a0807304ec4eb813b154a0c7401c813b049213e415e82e30b260004380838923664e0c20291570962456453685930dba46b49a5869909ea53542cf8b528b0710bc30b455f85de41a218ec00100721fdc09dc13b09e200e20a0c05d039d04ee3d1803900021c0401184fd09d6160c01c87a3063a157c09d80390f46008c4b584eb09fa050445b88ae828300e427584fd0f46008c5ec81b68277008c3d1803909d60c744b585a50066125c0008701071213e42af843905260c9c09d8141068622d20a0c4670c2e455c8ac88e721ca43ac87a908b1312419209dc0010e02008c09d81408b4b) (q (ReplayFast.packedGroup 6 0x313c31a8974853b194c2058c38804b08ac82683a50049050e205831b02860a74331876d0002242c9378af48cc7102c18d8143053a1db40008b0d18662e143408c570b0209dc331865a8d030a7418d81430eba3104000890b17950a760a1831b0002102c37089090d021f8ca23829d15ca31c42f3974e853b102c32980010fc60a744818aea853b102ca23800124ae22444308261053a1834399c12d082650b2340c31b028624dc34086790002495c44887150da61f9c399468182860c6c49b800124ae224443087f30d022bf23f9c00124ae2244430897109f21fcc57d4971926e1f9e00087e6926f000492b88930e2a1b4c5bb8677126e53645be493796ee000492b889110c213e45ba87f38fe603f2484c1430636000420589090fc6265c4b8899292132de400089970fcf495c44888610d034c4407e41438636102c340876d18ba2d9c5f3825d1b1224246dd95430fce15240a18ad492131a04205875d1b111a0618d8aa50002102c34087670c12146218dc039154a102c4cc840b0636242449b431b88160c6c4c4898a86370c6c205875d13332d344cbcb4515ce1f8c57f431b8eba0c6a49bcc5d196624dc5f3431b8636102c6c489099796242c620431b8eba102c92b889110c224244cb87e309f2309c18d8c16932f495c44887f119225e9c61c4909a4ae22443f88bc31212264e9378b789317511c3b347338e662c0a481c58112050fb61f894d307d91e9e0da87a72ae2165c36094152b55262641c929d047525c62059446921319e4484867712e1260613089ee92e324045bb49599d0a3a7414d8dfc8af30c4c1f8440bab6215e45f5895912e21c0430986cb0d9253444b586db036233ec361840a8af325c42bc89590e0226041c884648817059c1c8840a88cb1be41e384652f5126061e3833c87e70dfc11183f291ef1b2447b852492b325645f5440b8d92102a0a1c37f0286088c4c080bf034526062c98d008bf717ec309497784460dfc83847338e662bf24bac5810ecd25c65f5801712b30efcad8895910d5256e2c9861511ee3d4a4acca1112af135c9624955ac9253f22dac10505d1094612885b5132d252e8cd89ba927f07ec075493b8df624ca49bc25d0c55248e3aa820a923b52ac4ad45058a0a344a48cd28f07be0e6a484c6770cf22e1a481c6e10e2a495c32d88911206354433b8ae492072bb433d8b3a91cb02ccb05424d849a24d406d8290801b029400648cd926a146a006c023014200341b48fb8916f00b401785fe91334bac96d82e49113135c26a87429097273c7a842df80b20b7a156c2ad05250a66851907319ea0a649b490ce9067043428048078b2a2a82333c6671a211fa636a93008fcb0bdc17a90928fb7179c9f945af8b5e27fa3b6c9770ed9198e35486628f375acc6b3476d9abe19ec5f34703873623941e846c581d259da208c6c50d861042356cd0b27be361a344c71512ad1a0634086770cf22eba333c6671b0d1a065e1867b1a75199e20b8d408cc71b54b4346558d8e1b3410088068813102429f44618a5e0de21ccc46111310c76890839921790af615e8b6c855f2f3c15791030639190e65f8955006d04de08881371f6518764258bc88be307d492345cf8b26165421e45b98eae2ff42d6c3f300fe0fb22d4d08b02f2401a097cf55025d15d62ba861d0c3e43a22bad0870c364242277c05f08850fee8258fa9059e41ea1ccc66522510d5e16c85f0863b0abc7b5430f820e025215ecb3f09122d52097c12f21b906be87490910c3e43e2097cf5b08da4392095c5b91a9215f46a9406da89a256449c4017802e46cc0958c95025e01b4380839880db04ac00b806d23663242036c12f09e600e400b812b025e01b40d782250fd215ec2d4823d8eaa17920d7cd25283a3fd4096841307f504be09781af0e3a04ac00b91b319222fd49378b10835f01b4097c4ef025d01b6036812b0e2e00e46488bf50ce20d5c588412f8256005c0d7812f0e2e04ac0368c810ce604ac01c865b0ece1b8c64c823d192504be0958017025e06be8d987a4825f04ac097871700721c04369806d0ed2224c38297b70ece1b8c07f8c991926117c8eb868d0c865c0c31f830f197a058a097c6710ce6321a095c1af2e5604bc095801701fa06bc19b80390dca442c096870511221fc444982252b02240c01c86d31216215c5dc8bd3288e07e20d7c0b5025f04ac3728039025e1c14448889b0fe220440d789b901f906be00b812b035e46cc69f41af857a04ac38081af07321d742ba41af857a005c09586e500721c1444887f1035e2ffc8d986e500721c1444986d303f206d46b942bd8b5a005c095812f0dca00e438288910fe206bc44787fb01fa0af419b862b14120954ad88dbd16ba0c7448c8dc4857b16b400b812b025e1b9401c870511221fc40d7888f226a1c048d989d3063a0af46c997811ae516b600b91b3025634fc00b91b3025635f400b812b0b5a46cc2ba45ad8b02005c8d986e50072196cb5796b90b59171e2c481b5081d04be09580172366336a095c70102560e3c09745a1ac92144c827412f8256215c095812f0072005c37287051136204444887f1137216848d98c388b4319c4382889110e6218429dc5eb28fa23347a844ef8e020e3a097c12f10ae04aa097c701025e04ac1c7c59509e201ca097c12b002e00e437291b309e6) (ReplayFast.packedGroup 6 0x814a7382550fe2289440596268c8b5eec05a84930c8a0f7466e4645af7602d424983470c891fae18f926f25e519162bd86450d0f095451280af2695191638e8bed186d18d638e887c87cb144c0b083e4892705541a38cd71b0e124c0aa84f5036a2da47f88a9f1b120e941028a148927055400b8d86868f00e465881551b0e00e466e834707bb30fc658814f036a26bc7f88a9f025a0e9410283d910161fc41a6826116950d1e01c814f196233740118c97036a26bc54f812d040a30fca7387f110160f641ee83a5062a26941a38a250d9a1b04363834309261d8a2b9c3cd01d50f9eb1b80b6871f0004ad5427b84d209ac466417182e2252a0aac595142e0e3a08fd2750b2a10e421385c902aa047c00e86870c2e4f6447583e704f5047e21385c90ae650f408f8a9e8ae7109c13584390b2a1b6c50288ea82ab088c0aa439f9b1a374c3228d630ce6265c31a89711bae1c546df8a2d1312372436a836d114222cc42288ad2bda0acc6e98d63115a28b44c48dc912e2375c2b98dab036a0e7c7f183a1074a165c19d87ea8ae7265c6df85732db6501a456c487091253546d54645932e02d46e989711bae1c546df8a2d071e02f46e48d8d12ea15f46d5860d836a143432288ad07420b0c306497589e217ac1c7821f0e1d25c63a489708dd325ac05b45739ac6166463086d71ba610dc8a286ab14f90e7e2c489751bae33e41a389a51fe206d424386cd0d9632dc1cf8c610ae60e9c37482b30b2e374c8d8971f116609544398613278a37224cbc75d1b19264e1db8a1109ae2f624c5c2c105c926262c9879b00e5261e05a904d038307049fc49758eae25c68d68d8c92bb1c54b9246f382061bca4adc4d5172d1d6e371875b2d4d250e04e935c926f371c2b544158c4e02842b54227882a089c075492184de3a14484c90915e514460a38510921324245c79751170524265b28b8f17c90e6601783990c8518be36d862e92071c7cb8c865a92030cdc1d3944091fb00e431548f7807257c2474c6d50dae307246dc26b04d200da45ad3e71b292276b2096a88cd318442fb96a883af075c0e9811f2219097e12f8669181a09745cf488997865bfc61c428b8f660a2c45a406d80da3d8a43ecbed133501b609f814706561b74a05851d0f6e01b2438cdab194209fc5aa47c380721b8432d470f8ce21b543e194291076104c12a88710e1d128e0da957108771b041d044298afe128a1e7c50b085210ec1e7486b8dae471a42fca450a922d0a42cc0390e091fee2968535048d14c6298852b048d1d964a187648fe71e7c40e84cb11d2392a25ac4b50e4d16d697585b501291f9e032806b1ead1bb634e86ec8fc74f2453347db800222723d5c023014e02943d3d09b1469170621984230b8223023cdc42f11ee18420aac42702aa17223b6d4ab17b60e6a2e4c439006e09ac2e445c182ce0cfc2e082908c2b17e41348614867f1bfc19f4687886a256a340c061006d19e6308861300c2261a331c8530b32345a1b6c6d506d911962db84648ca715f45a0465184c250a22f6c5ed1476098452a433f867e2f4224dd54709350d2e326834a8c73164c0a386390a4919360a384310a4918d66df85811ac518369f888da8bdb0994b6143e58e0233a4a718c3a80db0cec036425f8c02097a1c1c01b005e110c5f8434b87062482195c1e9002d09ee05e8595287a09ec0e9431fada230da0f4c03903d108863a683b70696088468d832b0e7d09ee08f895c83d309ec2ca831f0bda07a41f383e52a2e28948a3839704860eb49d641e98bda088c18f8701071a07a22f6c27b063e02f42ca81d3065a41341cb9516863f0c7c05a43bd94e6152461b431f89e609ea13ec27d064a0ef218dc0352c1909f61158aee84f7180413d83bf0bad09ee55287570e02180431a832d004a0fb412a83a5063609ec18f8c4084f71b8492b889d2b56224444784cf10c21fc43fd8f51169203f464a8653066e4594b2d96f12282183483b835504fa09ec02581110bda1a1c43e89d10ec10c6e3808635065a1d5c1f680250c0253b42c7822b0ca21eac059831a8c6b18042ebc26f004908b636a867904ca44f20e2c86b045a07122c5cff50fb654b22c2c33b0335155e2c28a9a8a13272c35386b1221513a6300879a80c700cc03140c78a1e031a251c71709d103360f380cc85fb11ac17e43bda9be0ef214ec50b273d0096012829d093b2dfc9af84a329990a76012874d0e020a74196927518860fb41e0869314210a7605a8557004908b63a683b7058241348c288890d69050e2c58adc82530edcbb9874d0dee20a40948157093a174c1c6822d07e1009601c8aa50286009414e840b0a120c7e5a68d4304c20c7c6c985eb1ea22b048a0885f0dca202464c8609287e0ec419d82b30bae19b455d8549158d1426012840b1b11050e0a194df045621ac82683970b1e193418dc85909aa1422012c66302860a74012875724ae224443087a7154a2b2431a868106361db45368549154d1db66a596eb166d0c6e92b88910e2a0c6a340c8611afa5bac5a14663828600943ab840b0f4e2a9431a880f1af229b46b746358eae0cb411186352099194e3388677167a2404644431b8cee5ab214ec29d154a310214ec03902860a7492b88970eae0cb418d80fc8c6b0e94929889c8637494c47e429d8072102c616840b053a))))) (q (q (q (ReplayFast.packedGroup 6 0x5cc4574145a116401c844800d210a03fc2338173028a12048438f77103e208c3c191752626409c0de81c3206a3ea402380f12ba5051680390891e6a0034842804101fe119c0b988af1f52071c0e19035204e4ce415c400d81fe119c0b9848308fa3cd4843800d200e12c4844817f1eee3ea44119175038604f2006c4b101fe11f484384831e6a119c0b99089001a070c0bf8fa8801b035400680ff211e008c0a29035204e076c23e9087211213142418f3501ea422c233817302fa423426a81ff01d60bac410417d82fa2e8a0a2c05f023a05120c8c81d0f3e1134009923e828b06140a44121a522423a07fd08b001a1c440a2908502423cd423b81910126282c096829d13ba0b5407f8ce9066e1fbca7342d5801a1c448458d2113050a760a29085211604840c8800d0e221ab44c189771d2207a4b90866683230034388908b19d204b400681450e220484842908b1e6a11dc7498191053a169433a8c6f1a610a760a290852116048479a8477001a1c444c182c91e6a05cc039889f174e3ea20c8c983023e45bc256833513d203fa0c3c34702fd05160a290872116061c79a819102e612f42598fa9070242220c8c145210e11c4006817301aa3324200908907023ddc7d48823038e1efc81a8ba3170242320c3c05f01aa02420bed20d1eed0516006805f25ea0ffc0aa843e824303540904021a626401a006c0d5001a0514842802121120fe40be9331170242348438173211611a4227829d206905f60a280212112119c84283f902e64e0c0e68fa9008e128420d8815103620743bf8f7710f200d684384811e69008600684d1028a36bc24a80350042232a0a2c4b1028a423c2418f3508ce003406a878d210e147c84481731d223ddc413877f114e0b520a2c00d01aa1e3428084d7211e1c4431f857500720e7a09ed313204d0036bc58963018e422c0be813d028a164424f84bd085614742598435211200340c88187206a13d4269915922f21a6484780230d1d13d6845908709ea11be237908e89eb422c84383fd02e6024c2278af9211a14fc2a984d50d8e327c2e1400d9f5205cc7488f35001a421c1c0c47102ff0ff4262959d10f10036269915922f24d2c34c9285001a1a3a0bec5911d2205f481a908b12c6453c25e842b09663cd47d49089007605fc84391590dde4d2c84787dd08f600e4598417f88e20ff4262959d057105f69a2859102e605f4259908b211205fc28e8571211a06f4813855d157a2a742a28365158505fe3ab885a82fb54a479a81731d2242149a5908f0fba11e4520417381aa05b40be903502e63cd484585a902fe07c47ef91f90dfe13d4296822f0702260c285871b2ece4a4a296c17d206a3a442f044f59d2203540b6817d206a05cc79a85a903e2422c0bf8fdf09f208bc0e493f889931a7483e42d5a69641f20b9c17d206a05cc2ee908d211605b48a7908505aa120484790871f4a207c40b929b26363f7c6b8904a82e705f481a817325363f7a0b9d08b02da453c842817d206a04b40b9900703e22144a1684f50e4616542649089014e13442e985b88993422c2648fa9094233b48b08d4089eb05b4096817d206a422c0b9900710a213240ea8d15183d13260be9035038e3f7c0b6908b02fe4bac79a42d582da02520bec16d01aa0b5479a817d200e05bc94c8fde82fb0b5479a80d5211605f40468fde812b035404a449385721dec3df92b287cb14cc803431f85ba4f4206ac10d0202041c83e8fa91e6a0c7c06a888713750f7623c908e86d73cd4843834788e6423a076c47b211d03563bb878301aa42440838f3502023ea401d810d20fa03b405592d90d6e412c16493d320f50c7e0838f35021640d416ac1812115035684580ed021a041c0808fa9021640d416a90851e6a00ec23b82b9063e1ddc3c1907d01aa1adc055907b05924f42192c39720f50c7e192877685ab043483e82f3020e3cd403281011f5200ec04c810b206a03b474882d5210e1334845847105721dd43bb881d0f4621743c1908303c2076c0ee908d204e401c18f8123020e042c0678347272a1bfc1b587fb12a50d1e09180cf0a6a14b422683f50ec50c963c1907d063f4b6482542d5821a41f417981071e6a04047d4803b0132042c81a8e912116060416a8533200e0c7c26484b121110c7e0ee83ff01da033c3fb84bb134e043c298868085ab041c79a810b206a422c0c0810d20fa0bcc03281011f520264076908d0b96133c0f091fe847738e439342218e02181c24993ca823f047c0a7c2c90169047e18f8221029e0b5411d8347023e0f9427a4221868e0b542bd832522f6532436086bb04410c960da857b189608ec1a382d5153e0f7431483250582545a1eec57b27d50d1e18f8bc905aa15ec5738b79253a32145e1431f85aa15ec8e7423b85aa15ec50b8cb1159218240f487a51072102c12a88fd04750b56bdd80b5068e0c7c6588ac907ba2da47f88a69074a0b54ad544938c0e58244c143dd863e5eec00b8cb0863f5eec05a834709260c7c0a78cdd07ba325c61f81b5135e1f2c6c843ddaf760c7c05a8cdd07ba124a18fc6452f7602d424983470af60cac18f86870c690f9638e87ea863f1c741f2831f24de194a1f2c57b0d0e1c745f696f107ca0ef2322d7bb016a124c322832b192e33740a78493068e06d44d78c3f1b861f2e54f812d0f96) (q (ReplayFast.packedGroup 6 0x47940624077a11642341028021211200347ef80d5040213543e9907b00ee421402583f900f63cd40d1806508ee03d406287770ef2205c20d84a11f52028431390911286076c0ee9027200e048c0cc936a80f700347ef8077210a4234010908902e6035403d90911b8e189c7d480a30942448c055c113204d01ee0068077211a080406a84d50fa6081403d823f0c4501ee83d82f900424224332867d001a422c842908f08ea01ec843848117fa14a4687407b8d4a186c84e4077808e422c07680f5001a3f7c01e908d0402035426a87d321160ae43bb878300ee3ea405583fb0702423a03bc7750faa080406a84d50fa641ec01080a11722189c4ad82c92a220bac15d40359c961ea44139342804300340108fa9006a013c03b807b210a12e423f833480f701dc20384d900f6409c060908d03ce00347ef811300423ea40b994630f2a1eb40d48553096e125203bc0c1211a422c843800d1fbe01ec813811300423ea40b980ff00ee421201ac0c1211a00847d484871d223cd401a80f701ea41f49c49034818300847d484b7026e42142b684db001a3f7c03d9027022600847d4908b02e63a44a3187950f5a04f481a81cb09321f642078553035203040f181e50f22401c8418f3506e24b8a09ec00d1fbe01ec813811302e6518c3cc81bc826f008403b8fa880f700847d4807b211a12dc268908b037e40d424b85cb02e60fd42008407210a421c234845080f715bc1094021801a02a4010903500f6423409b90270ade13444688498826f008481a800d1fbe422c08981db037a1e642ac813d210a1eec8a687af26ad008684580a7001a3f7c0b981371e6a03bc0be908708e221e40e39027081a00840a29084838f04dc79a8173211605f4843847110f21dec4208777102e1dd440e848707c642340068fdf0ade453484283f72aba44742a88c21099a191c3ad417d890e04dc1f1908d1e6a422c0be8ad9204d05f6077800d1fbe103417e9084826f04dc240827122fd04de00681c7210e422c0be8339200e11a409b908e8673422c006817301aa062c0478055210a50b437a417da10e422c0068fdf02e6119c0be9085211e04dc803818b067242347d2881f104647c442095670aa2409c0008c1e8673062c42d8713285a00e455c4137a10e0fdc0068fdf00d60814021809902e603547478e9302220f8484681f50856557488e80c90aea3ecc09b933313221e843d4833920f6205c4218235184213742a8442b8086207c41188171082106c2a78581094e46d21f0c83d22ee3e9203dc48707c600347ef8043211605cc06a8e9101e207842e593410422127c0be87bd210a48c47d29087090201ea138ce9101aa01ec259840709b245e49fa851304e20f845c943e39e6a03bc01a43e1a11a003484590852b8213cc377951d13061ab4a08832b1a2235fc23b85cb1e6a062c81a42718aa600347ef81730a6615bc803902703c61e2203dc4d90bc6248c2804035a112422c0068fdf1e6a00f40b980d509a201ec01a850108ce01f43ba881d0962422c8428fa52d36421a01ac00d1fbe00f40b9849f096e12cc7d4908508ee00d203dc4f30b8a422c0068fdf1e6a00f40b9827100f61dec42084b128b24212138cf35001a0f848a6890504e10f862e2908b001a3f7c01e8173210a11dc6e0427189f209c421e860f11cd0e06023800d1fbe010c0b9803510f2227c24f87750eee20748f8838120fa01840068fdf02e61a74848842b07c2421c1f18013026910ae848860f09624224215908710024562215c3fd07c50e061648061059a49ec83d4335880240fc2f141b38a66067203bc00d1ec6035402d84b90802111405394a3066a01dc0d988db126a184a19ac4b9217d0bf6259969a85ab06fc7d44021801a3f7c08987750eee1eb43c181a901aa079c0f2908d2106136c45c870b00410a7680381cd801a3f7c088804302e639e43d091f10269072673c9006827b00347ef811302e6422c09e94631e6a071e0be9084837b00347ef87b1257505f620080550906410209ec00d1fbe04f407a8ba3081a42348428533229a421c2a984710a6d04f60ed800d1fbe044c803813d1e6a03d4402840d0f6242140d481458aa6453209ec205001a06748038fdf022605cc8a7908528c64cdc3ca40ff9f4a30aca3140c580820ae2006ce912bbe0032023d1571e69008683d86b720f900360b980d51d2203fc233800d210a0514010849f096e3ea402380351e6a1204046908f210e401c1fb80c5015a1e143c0923124461fcca259313211a42448138f4f0e6a12d2062c0ff02e6119c010849f028a12dc7d4800d210a011c01a8f350902421c84580d5011a401c06280f12aba40d441181bd22ea04f201ac87901de4db2010c145006a3ea400680ff02fa40d40de81c92536409c23381731e6a121443c85e30eea4fac299879f004105f6006908501fe051426880d5006a05f40b98485011a401c0ee90810a8214fc37b8f4f204e4c4c3d087af236e154c69e417d9f52119c0b984810bc6422c79a855310f211243ba908d0f5a551481381db236e0f9201ac145001a421407f8e91039a49540e381c3059240d4393934b204e076c847869920fa026c84880f905e62ef417e8034828b422c06a8145011a003407f848502fa3ea479a9085038e40d42248533211905f606a8145011a003479a90852112) (ReplayFast.packedGroup 6 0x12479a8047001a05cc299852b033e422c2928477153500d60248f35008e0354748908f00aa401c01a8fa9009e00347ef8111211e008c0248f3502e621e43ba879f247e4c4ca1081eb204e420c846862300ee012a01ac4bd00690156023915909a6423c01183ff001a3f7c0248f35007a002481a80212112027c0b980d503e214cc02792cd211a1c4417584c700aa420c0f6806b058e41f43ee80f70fed01ae841908d008e45e484888010e8a1cac2fa81271a6a0cac4294055808e134c84780230092002481a802101aa4b9c45c870b2a22012e3ee8b2e8093455c0068fdf21164214010908907f2012c0238481001240d40b980d50092062c11290072662044424f81350f3a206c84784750835012602384810129011e0049035004242240068fdf02e6421c26280470092062c8a79085211650b4aae881f211e1c448f88ab928c6000408792e28093421c79a8347001a3f7c0109089210e002481a81731d2205fc7bb8fa9104e1dfc5cd80f7271241f2023c047001a3f7c80381110042422484383fd098a01ac0049035013e01f43d0882b0f0622042468049211a157481381bf1f52010c05680f301621d7c83e82c904620ad4947907a8093401c023807d0f421e0c024807b00aa409a03dc009206a00347ef80a3037e23c47d4907d008603cc056405582e6514a024d087004242241fe84c5200e011c03d845500fa1e84415848d0bde22047bb846700aa00347ef811100d6027c06a8e8f1d26424431086612586412c024875f046e023c2ad9026811f01ac0109089013e00347ef811107fa01243af800d1fbe01248f88783001240d40b981bf02663ea412c80b080fb00848449087200e011c03d8f7708ce0ff42628055001a3f7c088806b013e05cc06a8e4b26265084846902721064b0c825804900ee12344168761046a0c9203bc0d50146189c010807680f700347ef8111004242241fe84c502e6035440f8823105645d42468e4b2626508484690272106028c3138077872e544202ad007210e0084844800d1fbe05cc79a803d06d601dc7bb4047a00e00848449087008e421425080551f5101de411882722ea1dfc0708fb280ab00347ef8111004242242628009206a05cc0df90272116078c234946303221e52023c49f210e002481a80d5008e3ea402a8f3509061504033c5dd17010156010908902e6061a023d0070042422484384c5001240d40068fdf02e63a440df902703c64e2483e91571e6a00f407b908b08e201f40c88774806b577c9984009808e4214006908b006a50b402a80092116172c2cb82051a12163c11e40358042422404f8047210a002426381e1006a01ec79a83f902e6119c240844f210d00d601a9007001a3f7c03b8113204e07dc0334077806a401c03b907d011e41ec17c869d2121023e01a900700ee41f41758047210a00240068fdf02e6029434e909105fe420c0fe888d210e03fc845407781aa0bc417682f3210641ec84880a525cd00d60239085001a3f7c0048e7900ee3cd40e68fa92a7e00347ef811100424224263817308ce120401a908680ef45d43bd80c3008e42140b98120808f011c8ab8f35009e423a033c0a301aa0bac07584d721220bfc17c83252105013e23d908a808f422c00481e1001a3f7c2e58047007a124a004c205004242240068fdf211a422c00484c5210e019c0278f35007a0ae43ba879f0a660722027c205211a00848448009098a421c0068481009e4214299800d1fbe0814010908902e6401c0ce81112aae03047d44067a11600340768f35009e421402ac475211d013e0d9914e8013422c00480ed1e6a013c8ab9084809f422c00480ed1e6a42342349087017e3ea4299829c8013002484880772106422c0068fdf009e3cd401e82b90ef61efc02a404f8012424403b9083211642341028021211200347ef80d5011e019c02782f1122a41f44c8820903f607fc8259027033a044c8a7908f210a180c1fc85591842206c3ce4067a11a01ac843806707c9023e07c84c8809f002484880772106077c0109089013e21743dc804e80ab077c027c173041e1322004c0772106077c84580212112027c0068fdf05fe0024842804f1f52010c0788055008e019409e4055801a3f7c0278fa901e201dc84182ff03be422c84680212112027c02a8f3500ca11c49199087100a0f9202ac467001a0024842908b211a081406a8055011e0674299846f210d013e0049085211a0354748813708ce135425e804e826f01dc84182ff03be422c0109089013e00347ef81371e6a019401e80f5027b479415c41378012421484680d51d22135425e8483009f4574280400980ee420c17f81df21160084844809f001a3f7c0b9841300f63cd4027800900d6421c0608fa9017e50b4240898481831284891404f8042422404f908b00ee420c0ef82ff00f63cd40068fdf009e02fc7d480f10942509c3c540bf88ce54fa027c0212112027c84580772106077c17f807b1e6a0034209908d009e03c407c8fa920fa423c05f8815103a1a94843848122be12fc82586170a521baa05fc02121120fe40068fdf0096308420d8603093e0b7c825404f8042422404f81df05fe01ec79a83f9001a3f7c025817324661e2c9de8799103248d43dc841b093e12847d4804f017e0b24107946320fa0044a45823320f501ee032847701ea))) (q (ReplayFast.packedGroup 6 0x17ac33880390f262a0437088f728fa0954012808714e500d653f8071006a29ea038c0fd0bd619c453f832b2d4e22444478873226a03bc540867f00e103be4eb8a7281db45248f082e081c3305430940bf8cf61da2058c0bf0eaa02c405a40c18aea2e3205fc0b1017e030206bcb7115ee2b7c1328b1281ab2e545b38be704ba3172067c9091ced00f62f6803c819b1c9c061c6c1073503060da843b0be502fe2c380bf0162030439386c12ee20b14b248c9f083103062b79648817f161c06040b1817e161c05880c18e4e1afc3b940b18e4202fc2c387490eaa312c05e80b0817f1684248856f014e161c0aa80bd153e07d43788a25075a4a12058c58703724d2c4c584e6815b06d42c495b30e721b042de89a511ca1012055c17707410256aab81d6811f10a407e40878826258a03ec27f001101ee41486f080ef4c743ee4035802e03f401a95b114f200e4380839120ce19c42f588c70f922a0492b889110e6223c89a80710cfa1b84a3e8a3d04ae1c5c36988c300ee0e94ad585972c9243bc84d8397205e0eac3b2850302361ae203bc33b118e1f2454086fd21ae4eccaaf83770e560a340fb90f70a66439c879846902c629ba038c72f0cd60e942ce403581fa231c12a803514f219c42f588f70f922a0201ac70100720e4476580170dfa231c2fa951d0f9201845409257111e44d401a867d0e5e0e949d9833b0482190a01ad51d00c217d431b86fd00e218ec31e826d07fe00d428b88da80d702e41724055856e16d2027c04f0e9e220c027c055009e35e202acd7f007235fc20582550096323c3158c36809f35fc195804b9afe1b4c08f80011afa1c5c0258d810df20f1cbd597a9034a0acc027865b2f6e228c35486ab0dc6213441f867d04421d14a658d6c809f35f44a086730db656b469c404b80960cec6be8d7f0002047c92b8767112e2504434804f1af619fc35787db04f20e9437f833d07220dd2027c6db0676053c5e089c32b6217d41348678809735fc0a78bc10eae012c1df8d80809735f4000811f0ece250433986db228e34e201eca6114f20974525403b91f2075c3b5808701ad005602583ef0092564c36d833f001200f401d8015000206ac1cf861f00ee01540358fbb009e00dc02e942f169501de025833f009200f400a81ab11b61bfc8c393b280d7012c0108015000200241a7860108ce01ac7a391e90f9a21bc32f406b802a000430084670709013e37f824508c2091a00ac03b009600241a7802108ce3d7c02a80151f82013c858403b8042012c024803d067e1bfc36d8059126a259c8ee826d11ae091c1bc852f1722121200ac05500423d7c02583ef009200f4004834f0c02119c121927d0b823f04870803b10ca0d5c88887750eee431c8779207102e0bbc1418015083a127c334405580aa05a40b0804b00421f7401e833f09ca05ac182816280ab012c01e86ff09ca0de201ec04b00120d3c01080a3014a025c05080a700463f047af90b121de40bc07782f5007a015480890f903c604644d6404fa63e219201ec1610042012c1f7804f0012029401190b105ea3d7c0508fc101de028c81780a721de01a4ac98055007a1eac84d853311ba43cc87b85490199015606e80db00960fbc4188696809f029c01180a5120e289c6ad87dc8097012401084670482012c30c845f05c60d3c3f3804f0146029405080a700463f047af90b121de439c81780ef23321314411923122ea486c808836f21ae0794711404f8db6012c2fa804904820b8c52b860a8097012497e949d01b609042e0861100920904365876c8093008430b86132b6210cc025806b0092239c2fd816704990126035804b0c2656c430b802100920da41b188ee80930154024804b2b26102cad8839f0c261b2401086db09ee013c06d80dd146a1a5c33f8284809f56c4309806b0c2e10cc027406b8096184c2fc86cb2b62008414988e706d201ac196891880d7008402586130bf256c414988e72b260e2202ac021085a185cad884330846012420595930096184c2fc8a391ad624d402a829311ce0da4275849700ee01ac1c686c30d92056c29e407786520e22035c2931bb20e7c34b847d1472425c2448db30b76058a02ac6172b62184c219840b2b26012451c804f926a059c47740498096184c2fc86172b6210b401095930e920eec473836922b223bc34e963921960c241ef835f0092188a025c40b2b26160c5a5403592725532010c0350c2e184c23f84332b06492c010893502b60474091938e804300d430b861308fe560c2059593014a00ac050802305ce0084496818f19c5012601180a70712005c87789f7146a12244da4035806a014c024893509061842024d1570c221b2c65e4047805600c44c6403da02606ba01ac483006a056c30884812b0500d602981072409008630b861308660a1c0678934801b0624a354009806a011c004847d2109002601a8467001a3f7c0248f35007a002481a81731d2200843bb887901023ea49c487dc804300347ef817300923cd4010908907f200d401e8467001240d440b91f1083612847d481bf0156518a01ac0491e6a00d484283dd006a011c0049035001a05cc06a942d1536012c24f82252661012e0b9800d006a3f7c842804900424224025908d07f23cd401e8009206a106c40a881b10261dfc201887905aa409a025c035210a) (q (ReplayFast.packedGroup 6 0x4fa0ded59303ca24ac0f181bd12fa0264b958a1d05ae24320f2d593006e27620f1d593141a025c0a7892b03c6047c2c0857d136627d405e860c83c7564c04b809b013e027451995ed143a05544d986730d4627d42c481dd8fb2096a0edd0d320720f5486041cd86025afa0e4c4b71405071e100848a837b1d4c55289d8828f00dc08f413f943a236451940d38072242a063c6dd13063b1a039c3b915d101c61ff973e806f3d8c285940901fe164c8d980370c7204fca6e89d7000e01cc552875d29da043406383ff0fea1b1c6238736806f3d8c0e181472366164c4eb80ff000e2a9401b832f064e034c691838706ca01cc3ae8017070e04b403888e705b209cc122870280e301c45918b6f16be2c2c4808b14806f3d8c0e182e9028e04fc051817d006e46b43a780ff0b2601cc18d419f814a008c3d340ff954a03fa0bed28305d103fea05842f29da001c21884210a16094c07f813f13ae234c161810d0e06070c079415b921e01f44b2410d806e234c97b40078b261b7437f810d0a16091c003924f04e504368d9800706761bfc28586dd02b6043445b86ce821b0434a05850b0c9a10847b1813f006e0cec37f86dd049e0e840e182e682b7043428586dd0f6603fc00394ec821b164c2858523028e534437f850b0dba056c08691d1165904360ad833b2a5a043400394dd0a161b7447d817d033e17fc9c88a110721067e086833b2a5a056c2fe89f282fb04343e7415b8676043437f86dd02f90436a68800706761bfc28586dd02ce502c02f92ed088200dc12791f6800f001c2c994dd00e5018e4188063033e043408080b50db60ba4134860f067619e2031c15b10625ea40cf8101021a1f241e693cd05d21854135833b00c618ba015c023130600aa0adc83108a5007639183ac802b1bfc36d845f02b60fbc2fa8855003a05fc00a88c106b20d741b180d918a215048eb9246837307a440741b3842e0fc20d7ce2f0e4d06ae975929b03ad016e221805b05d101a6034919c8353189c1f841a791765ad433b8d5482270c9c34a86a0815706d405540a7884e0c6a01fc1e1099e00fa015d0f3069e028c05280a7206242f40d4902306c60d7c85190ff047207940158ffb02260dec0d387d7063a1ec439487c70ad21864880402ba1e606a4811835b014a42f41b1835f0fca05840508fd3005600b41a781ab28d6164c285952d0a42183c9db41aba14641cc14c9243289d06a61a780a3135240c20cfc829040615ca0cec0010e09064636d87492ae10486b958120831719c43e1418780e25374522407194a2061c38e80711496062c52696f11e0a00f42098a45030e15ec6d78521148e143c2bf88071485062e52881870e3a00d40388a4b149e00e41958bed04aa00f40c58a530dc251f42098a45030e15ec45e86dd0a4214a41458510831701c401a8a4b14a200e45278a45071629140c38a470afa15fc5248a430e965e2a0c3ca4500e2292c0c38a430cee5374528806d149a191c3b389d714a5061e01a8071149658045288191030e04b40c595f8830f061c51f960114a201c4525832b00020644384889b102200d44858a3b133e0954a148a4e832358045288595032204b4a01885f02625d6a0c8d60114a201c4525803506560004284818b8ce2293a0c3c85700e2292c52785eb0e2e1c3c2ca8039239e2942038d593148a01c4bcd8a5280e31ca452288bd020d011e03896a8803b007402340c588ee0312033c10b00cd05fe2fe8b4e809b013408f417d8a2a10220bbc359123905ae233861c82b71304bd041518bea1b6c21c80e11276190c19d8398828b2bec0ad8255028a2c945978673166200e4071815102e5056e0a28b25165e2cc401c815b002e038c205809302662ccc370813728fa2244a5086dd06da577c594415182a204cc2c0972b1651056e598816b02661b6c0a28afb004a095459280e302b62ccc59780390ce645ec2bd81738da6240a0adc72902b605ae5988145004a0954592860103d2024c0008b330dc228a42f58b2e82bb5cac099414595f62cc40aa803901262ccc92b889110e621840a2813282b702dc09941458dc2242c5718b2f027b19c429d41378002495a099c133198a1d5c09b413382660f4c09e80171a5504f63a78137a35a342a099c33b10a604f469386e702661d3c50b81370af634a433f85ef028a0e941cd91ad05661a2c41f414590a6038c47491d8827b1bbc0994137ac0202ea099c8531a561b8400087050266224444783a5108e44d4aaf81a5027a1d5468f814510a61b84000870511261b4c09b87671a0615f40588d16828b34a4429871d017602c468b86630aca198493f413d827a02ecbc58d0a827b04cc1d288530dc2000438288930da604dc3b38d032f1613cc08f413783f23fc468b413390a60e3c0998d1f0eba342a099c5972802198a093c2d912ae1a82091c917195504860aa8a1109ae4a4c4c9904c8237047c3b44119823e4bba088c67310ed043e33994d6820f1e6c05b40ff8a160d2a079c327131503be21385c8811f0cb43b740879dc211b476e407181625c3201ac0ef2b262a040388a7f016e00d453c4071ab2629fc369803514f25cac03883bd2eb23d2c1248a7114f6023c53a4071ab2629fc01a8a7914e6142c9a28a9902ba0924538803914ea40cc07e8489224100d638080350e020cac0388a7b01fa) (ReplayFast.packedGroup 6 0x10e1648004807f186401c865c80270d8c44a4003800601a401f81e116121dec3df8ba31eba010c93b83d305921d1c17583170229000e0018b090eee1e0c0f080f10ef61efc10892a70b023d740098069007e171424f8ba323e2130c04e846710664342009cb090eee47c4021813903c203c4584877b0f7e08440348003007e1ddc3c192a70b022e8c93991f1102e1dd44018f5d008649dc1e9877900ca1b5c05f883b234620dc04e809f0252004c16782f71c465b2c2cd83ae802708b400941298b020b24a9783a305d60456b5f90d0802704d4009841e813b010c04e4069800607840788b090ef61efc10887770f064a9c2c091f11eba010c034809d85a204d409c81150dae541c05f40698086078493b8b090eee47c43c192a724e603c43bd87bf04221604001809f0d3a07840788b090ef61efc3bb8783254e127c5d1804324ee1de41028069013a132c26390c92d364332065cc1f06b6314204ec3a500ca388c3184069808e2c243bb8783254e127c3bd87bf17460784078877500ca032c17d80690746132c864809d2199032e584877b0f7e2e8c7ae82c91ee641fa001c03f03c22c243bd87bf17461dd4021927707a63d74065939b00061a7475b40038e2e1f541648ebd039a3ab416782f71d120afc00182391d41032e38c89e5007e2c243bd87bf17463d7416480cb05a20b347418ea927a6396c1cb8ed4819707840788b090ef61efc7ae804324ee0f5c40687ff10161f8401f87770f062e8c9398775109e481c1e9812914461ac435387190e2a0d548f482d326f6032c2d3412982523adc16483032d7d04a6746869d1d4100fe02381e101e22c243bd87bf04221ddc3c192a70b0249cc8f88775109e010c93b877900ca133c01f874705fe027c38a87190b4d027e1448138813b101c252409b8df655a204cc4d5127d025e27e896b09d606da01ac035006e2ae201ac09710ae1cc456b8a670cea2b0c38c8035016a5cac56987e30bd621ac3f481431571025e04b96b915b5025e04b8beb0162025c39488e10fb21ba204bc09914ce02c401a88e10b1206d43ec809727d6505c3ae85ab0876507c160821881332b4c38a803504ca02641a6812d120a2ae204cc0b1155a19dc01a86d70ff21c7c2c08ab90eba2b2a04bcab915a61b5456b867115962ab42c087170e3e1fe42f580370fc60d3439987e8808f02740238891012e2742023c129013a04fc02383d3038a005a04bc097037a02744d88677027e011c1e980170072027c04c8861106a026c2098f050c0a12bc25585e70afe1bf42c289f08137211c04d8a2b0251026e0de809d1362026c04f85030a1a27c42bf85668253027409f804707a6066c00b409d812e04fc01c88d910ea218c6e884130252502c04e4129827e00e404b88d910ea218c6e88413008e0f4c00b8893026e04a47fa89e0837b025c09f804707a6005c01c81bd11b221d44498863026e37442098963013a04a44f0409d813e027408f95ec837b04fc02383d3002e06f40cdc14f0336249a0e2c137025228da0dec58d282e1b744e8419b800e274204bc0970336026c0de8a37008e04fc1e98017026e22444238a19013e5cac0588a07280e27c204bc13f008e0f4c00b819b013606f451b813711220cec4238a190db600e404b809f08165cac503940713e206d47f887d90be640bc1b0827a833706f409f804707a6005c0cd8875112604dc0ce8a210dc612ac0f2975913c1066e09f804707a6005c0de81c509561bf404d809f013a078c0f28a21135604dc33988910cda211c2f386b3227627ac19d819b138d079609f804707a6005c37e8039013e026404e86db0bea56c431b833b03ca126c85d831f1fa107962fa80e12a3a56c436d813f008e0f4c00b86fd0072025c04f809d06764bb428d96a9048642ea0f1c13f008e0f4c00b81bd038a12ac0f18a2103ca224409b41e58136027c42380b113d6501c4e3875d13f9078e09f870107cd071604f809d0bde580c3368a210ce605544db41bd837a04fc02383d3002e0706b958062837b070425581bd112221cc09f804707a6005c04f809d143217bc1e3844b0cdd070604b87c8837b04fc02383d3002e067437185b7095504a604b88d4808f04fc0238129007206f40e2964d12bd06f609f80390382011c0de81e903c604dc0f28a36838304a409f81bd038207a44af86e5008e21620e0c047037a04fc09b81c5038225440f2c79303d5071609f8047026e000409481bd14421e4c0fb41c184aa0984132813f008e04dc0de8911038a238a094c047027e04a401c95b103ed04a6023813f012e04a40f28129008e04fcb958a63095617d40f38a13226226742b082630d2200549f24129808e06f409f812903822442094d72b027e1c04031812883cf04fc37081e683ef1c1437184aa83d75a9c25541e790b204fa0f2c7c914c612aa0e0c03924ad011e0de81e5112204fc0f38aa5008e07a44e340478eae027c04c943f2d760ec443f835706360fc40238e170381079e4398757027e079c46c80252f1627420f3c757235a271a0f2c1e517d61d5c09f832d0e02025c4ca83ed016e0ecc1da816283cb5cac36d96bb0762261a0dec1e503ce25cc0de893083cf0954205813e83cb04fc4bc803903c625cc09f8701012e26244b641e39ea228bc46c41bd84c223b209fd59303c606f43ef88092e56)))) (q (q (ReplayFast.packedGroup 6 0x1b6c01987b7067619e436485f70092236c0b3845a809310e436d803306761edc33c85f50bee58e40249386806710e4019945b05265dcc0a84033806656c402486130bee4e1cb1c403380ca5cac06994eb02a2019c07280770066029a03bd4eb04d6025c03288db036225a2033c065012e005c06994eb02a209ac12a964908725cac06c81270e9e0e241cf8009024603c446d806710e215f403b869901824e1c0b1816522cd01de04b8017073e0e2400480df0a0e184403b930900421f7458a80dd139901de1c48009002e0e7c9c39013018201dc53283530fb903c601986e881b353ac0a8826b00ca10e404b972b0db61c0c04f8343014f029c4b58bc7142e02da069c26b0872025c36d832705b21c0c36686c70d96184404f83ff0a71027e38186cb0d8e24cc39680d907a101de58a8b0b1646247c5b740678376060a032d72b0e9201940c880670d921b2c36185f70bea32f42df80f100ee1d041e5840502c61bc49c384e70632040417482e511b60e5c2a1811d039d01de65e86db2b66019421c972b193e44540b186f1097e0ba413588ea80cf064404b81c1002e01943a4972b0c22168c0ab88290e1a590c04f80f90d1a4454bb981630de2455c273807700ce034a07cc70d033e056204fc7490382025c2d1870d10521bdc0ab806508720a3c07086110db61d04a99839f02b6027c378893325da04041c982e481e31d24350873f0c461cf206fcc0104fe2c2a06ecb3f0ce62db2069cb23057a076a04bd275012e05440904097a4ea025a065c58902aa0772064d64f2af2133c1d3833710221fe43b883d707b25b2c8c780f903c2032203ed59300c7018c6358b1901ba335c0658cd907120ab403e406381be034c58c80dd00c6335a06fc0df173203fc66e8cdf0e2a034c08f8cdb0cea1f0a06fc0d319be013c08385970b32334c089825501e2335c13580de822703fc66e81130816335a089c0cb19be336c07f8cdd0da61c54069811f19b25a9caed8890820f03fc66e8cdf0196336458c864f127a22fa07fcb1901fe335c06ec0dd01e103fe66f80d3009e03fc2cc89df19a503fe0658cd919b6337c49e89490dce034c08f86890ce6055466340f181963364078864b163103c666d8f5110c619c438b86d50236034e58c972b19ae034c06ec261180d034e3a88cdd01a631ac00a889110c25cac66b80cb19b2191c06e40d38ea23374b958cd7019633644c08c0681971bbc66e80d32e56335c6038cdb002e00e400a889110c2032c7a840dd9ea2336a069c96f0f92336c66f8715023e034c5cc86752b261f0c66e40d399be301c06980dd19ae17acac980cb11ee337206ec96f02a1034e4b7867102a2335a065c2611631027e2df874901d61a4c35083050e7d024eb5f86a08113457c1b3861680af005444880010da621dc3b3871900ad01c62a2804e802b01c427c801480e3022400a80010e12495c038809300da141404f84ff09da1edc07585b10429027e19d83c3051a50e2038c089002a5cac000870924ae04cc2a58d8915aa50747fa929509e601c2049c19d0dc6000492b88c51216363c0038be881130054b9580010e12067437186df0d4e1aa42d982070ac613e469285af012613cc3ac854b2a76155c21b89fa802b032c00a800700021c240ce86e324ae027c2a280d30112053c5f440d3829e2eb204fc14f17c10226285878708be538c04f816902c60374a6d85c2802b0004384819d0dc61b7c92b870114164f9c6c78161002a117ca71817f2c76232435f851303b2491c2f880d912f602244f6848509e2167a065c9d7009e047c03180010e12067437192570a8a233c0658d8318762d1c3288d8a81971a348eb953308be5f140ec836f0e0d011e0238fc28193011c2ed40bf808e12ea04fc28d0d3501a61d283ec80cb1d24089405780ae47046d9405980ae564c6d94057989a015c6d3870113f2041c6bb405780ae034c5eb4057807201646d3815500b2369c205825500ae4fa46a788a51b6219cc0b9405780ae03fc68e4059849618ac6bb80071945015e02b8b572b2636cc32c8709112221840328da7189a098402c4065ab26119c05b40599ea236c202bc057236635da02bcac50a96151c6d987511b3d010e32b86508027004c16782d11d45004e73982cd1ce9001602c80650d3a01d426384cb008600148758ee5219a004c0348fcf0142040402b92e71fee43f48b49043031a07c40e581bf0bc21c9c1f5967880af0b240348fcf17224a0402b81c31406027c83682cb21720c34458409f831204744b1946a80d30b2416882cd20da4f4c85c401380263062006c1f11235001626584c7008603240348eeb1d6a0aac76386bd059245fc00284b11c320b4400693d31d0101a626584c70086027c034969a813f0b24002863301961b3404f80be819718b4319852f0d9d02fe3da8c9c80cb165c26784cb098e447c032911880b3131c26584cf00b2408480e8065a2fe02c4b4d4059898e407c265806500b21a7480640598592016204fc30d25f5027601c890880b3016480593d3000a40141688fa080b30b2416682cb1f42401402c81c8800705ec001400d8152327416690b51b5e4eac3ba87ad013a2d8408e800c813b154c75395512052032c0b6818d000640da034c4f127e9019620384a5016245fa021c2c9221e43240218fc905a20b3483593d3216d) (q (ReplayFast.packedGroup 6 0x4b9c3be91931d9d019e04380090e42024c75780671cca021427e8ec72e3a11f476086a11d96031401182ab0efa4b9c3f688ab1d7d02160038067010e1c9436d87210db21b7476385e508ee11c40638ec11d8600c40d14067810e024c0338ec7010a001c238847b00be3b0a042c1f1021613e411781850da1019e04280090e421c9436e94f300ce1a82042c7250e4202141a481ae81271aec35f853c81230b440b840878d761afc29e80871bf202360048ded0db21b740988ddf023a4f84a358ddd05d2379c16887c102d613e400340879bde06244c74085801206240c2808480ef01dc0c981891c7501de712818d1c4101d603a80771bce0a7c7384077854a034203ac0091bda39d414d8e8a80e311d423c8df8802700240098e0d1c120b2c705406f800e1b7403893fa80bf1c943908007007a01bc02f8131047501ce00482a3054237b2037c6db0dba11f497a406180c2002436d86dd04de0c6c9d68445097a05f2033c0090e4216b2014c0750052021a01ec47b08ee3b72015c9611db100a60148fab1be900a623584731be5007e97581d6801300f400f86c100521aec037837507d2019c0b4816100121c9435e87210db21b74131864108c614cc2f2802b0ba501be00f83b10079019e014801f007a002435d86c106f20f7c9914029803e09e41a7803d07a60c5436c806707be0fa41bf836300de3b4c7378e4f03be01cc01a818702a6005491188970f7a1f4401482b080e71c94390817502de37f49b4823a80df007c0338363007a0dfc1f486db0db2000401a80af04de242472e8e3d02ea05bc6f393691c4d019e00f8ecb000202bc36d86d904de033a00fc6db015e09bc36c801f1d96027473b401f807a0cc49b783290d7a002458080eb0db21b7435f838d28261e3c003801f007201c4775401f800e1b6c057826f0d7a1aec36c86dd1212007c34e863d24be176422e8de708f239ea01ec03d015e01bc36c83890db609bc73b890904be035c02485cd01aa0e9c75f403d8d761b0436c803d060a0c0c62a403d815e5afa016c6dd029e296a00fc6db0db22482004c6db015e002405280a1004652fc0338e851d56387402482cf0ad224a449789250cfe3bba004c009020a1c94390802d003e00f471588a9060a033201ec0e909aa22342ea401f80120414046802d0012007c35d86c10db21afc092853909aa188c2e98c5508b100ee4848e26805b039c0728009015e1c9436e8c09005a00f4039918125d600ea039c0e70436080409285d4807b002408280af005a039439286bb0d7e4da4a4d853d01320742016c6d902be05a41c68b168013007c01680090db202bc36d826f105e251c1c88909007a01cc0848e6503023b1a039c6bb0d82519c1ba801680131b6401686db015e09bc1948009006a24246f38e77293639740c08e80801302bc00f802d00121b6c13780011d0a02bc36e8073064212a2039c0af0db61b7444440098db21b6c13786dd071a37bc73b800912120a6c048402d803e02bc36d86d90dba00b4039826f00ee087c4ac8e85121202460f48b4480ef01cc9b786bb0d821afc27589db0ba501ce01687250e4201cc03b8091060a0c0406640918d761b0435f89db02c501de01686db0db2087c4894073802e019e05786db0db2008ca5f92191d0900c602f92f4805b02bc360801f28724dfc18289e906fe49e439086bf012615aca08401f815e00c418186bb0d7e3c1c082801f005a02448c08295066605848ea8c0500e500c618180af052a0a4400f803102ee1b0436e86d1029241c49bf9418800f564c003405b90ee1c7c45980c880671b5438f87f910ee22cc3fe86e70bd23674b2794e7074e2eec977895d022e1a14341816f017d001e02d80070066057436980e30c020cac00a889110ee13cc05d403380b6001c01c803302660cac03380fd182e23fc00a406780b600cc03b813280675cac003c0070266019c02d8133006602da003c05b0da6038c19580151126026c3b484250ce2001c687409b816a047c02d8007800e0caa044c037016901de94e814480b701dc02d80b480ef1d746884067838202da02dc0371a210126024803280a31bc402d404980a2012202dc87b129901461e391d706790126010870107221192019c017004300cc04b802080672fac010c021016a008424e874d076e00e43e28205044600cc37b87410b2e00dc08f804f23221742019c0370371008613e85d7006600849674033a9be1d341e08251036500863a6822b0042537c106402fae46016a010c3070af1006e21c80970db6019400d8021005e1b3436386cb06760d0c30880e101de25ac1e7932d0fe900be0198c9f0db65cac04b843900ca006c0a884d50b861bc41d480b10a262ff444e8577142e06ec12d402180ca00cc02480210db6025c21c801b005e1b2c2fa876c805f10e4309815129560a44b3092fc8037029400d802f01b61edc04f4049812e2714ac980cb22a9008601980972b260124010806700ee0e24299805080ef026c03280332b26025c010953f0112019c174801707124b0c1cf8a650181012602495930066019404b806707121f7409d81a1064e07fc1e897730dd1019e21c86db00cd012604b80652b2600cc2cb84390db601241c480678f6e0cec44594390cf20f0c0b081630a99012669081a1002e2c540a58b0b16464e845b740338872) (ReplayFast.packedGroup 6 0xb9201dc0110112361a019c7150afa166453e88a10d56211427d40318dae2282017d0df21b6157481540038006082a016c0030a3500a600193f88047000c2f0402180061c9a00cc1b50011004e001852680171c5436b800a8013564c004802100b1002600c8013002e000c0f7800f0046004c00d80290e3a19c4004802b817a03cc19d87b709ce06b41e2839c8053000c19d8013002a223c89a889110e6008ca4495df10c2000437087290052368409e812b00ad00a601b80032bbe35bc01180130e2a01b408f818a8047000c2f980371ae5008602480128033000c3ab91470032008c2f4801303d2000401080590dc2009414b92a28047004c00c81e9002a22444308001003e009412a8f511b5201b46b9401f80065c8200cc019012e2faa00cc00300260064b9085d68033000c1648013004201649fc97210af600246d14013801e00dc6ba40118006577a007c0030be500360019146801700cc02d400980721d9c3398bb10036351a002c003110a02d2001c011000641bc00286db04de014c9d686bf001205f492286bb0a7a000c83780050db609bc02993ad048622640ca800902fa491407d94bf257a003c00586bb0d82189c1be800c800b004c0988eeb000a002436c86dd00323ad474082a716950066098801380061c9436e80130356002400c82e9000a1b6c36c803a8033004c97580028027002c002906f0006002439286db0d761c8436c86bf031e06547138e2d04760a9c5b28603156a38ca005c0032a7e000c837800b032a004c883400b8016004e83786f300050016009906f000600140cb830f00061aec35f91ee802741bc0018005257a065c081867d0012165c0fa899105c2004c31285dd0059004e004906f0006001495e810303ea264417086dd00324b04009401980922f2a006c003011641bc0c780090e421b6452c936f0351001601c88f520de000c3928721000a002c0ca80390475002e00187250dba0252002c00509c641bc00180090e4a1aec36087210db224dc1f8800b031e06540458a5903a25b041be81fb062203aa005c0030e4a1b7400f4005a0de1b740018725003e000c35d86bf031e14f2001c00b000a000c00487250e421a8426a84f909fa00f2005c6c1073a002c05180050006002439086a109fa0c3404c400b8016001427889e7001a002436d86dd00c2006403a8b9100262b9a005c00500161212008c0090e421a82006c0090e421a8400284f909fa000c26a87250d820c4401e800d014a02641ce400d8e4a000c26a800509f213f401e80c280170024005800309be001439286bb0d821c8436e86a11bfa13e427e800d007a37846f8802f1bd20df403983511621002e00184df000a119c00487250e42003427e84f908fa1a84014803d00163b347598e49284603dc018817900463f1c0418e970efa0c443f68629115639a2005c0090e421a840158ebb00160aa41518e75068a3a2a005c00d000a11f401480090056390c0bc87250006137c27e84f90e421a8401e8eb10082119c04087750f3e481c01f8e8b27320044005403f800a002475d80230e421a84188814d02c500ae392800309be001427e84f900121c84350802b007b1cec18981c680630aac01f402b805600be0048721000a1a84188847d20a613f400184df029a54da015c00509f200ac74e8e9505e2053c5de402b80820014233855f05922094002402980121c84350800509fa000c76c8eb51c9a3bac9d580f700460aac3be86270fda3b3c17888ab064639ac1e9862910b60c440b68fc71d3500362998002800b0014015802909e60032002c005000e00bc014402b8d76001435f8003000e00a4238802b0a7e00be23d805e805704c436e86d9130614cc71a81891d8500a600280291bc202340988ddf031237ba014c007029600a46f980711bf900a600286db0d761b7435f81310a7e00c46ef40059bf2000c00486db0dba00140148eb51db210f447983ff0a66127c70c84ef2e46393471b804701223a02014c961000d003600386db0dba10f401440059dbe001c2398eea80071aec35f8539000a021c00184f3000e1b6c36e843d0019000e0438005000e000c006c03d0055000e033800d000a021c00487250db61b7421e84bd07fe127c1c184ef2e4600bc023826700de386471b804500060bac3cb8e6a80cf0014003808700123ad423d8eba808f0aac1528e84807f0a7c1528e9d068a3a12006cee9000a001c043847b1dd9001635d86bf0a721aec35f853d00121c84350847d09f213f40338087001a001475c8edb1dda3b4407b82ab05e24eac3be87ed064622ac1e98e6d031a45b2006d36f25cd0016043806709fa13e400487210d42021423e84eb0d761d040028ecd1d62399c76980f705564eac0c681f100461df411782270fda0f4c1758322800b021c03384fd09f2002439086a1010a052c23381ed012601040068eb51dd603dc15582f120d20014023400d80121c8435084f909fa019c360803f001a39ba01fc08700121c8435084f909fa119c03386c1007e0034731403f808207b40a580f705560bc49d580470efa21b401f809b026201da04dc6db0db21b7445a82290b3635fa049c47d0d8239a4006c18d03e20034aa4822e810b11f4233800901ea0214a118eb31db2008c155818125ce020c76691930ef9021600484491d6a3bac15580232756))) (q (ReplayFast.packedGroup 5 0x44009801705d202cc0108037023e00541e28162802b000c0768389213e005400f401785ba09cc02e803c802b005400b800b005100861e580208027000c0f9802300561734193832f003653b4009402b802200ac1e38003040a0e9400d80011b5a00fc007805f006e19c408c402b80460f1c18a83a50022006c0008003001e017c01b8671023e0a2403140238056000c1c8802b00460b941cb94eb0326075403f8bfc804700d41e180230056000ca75801b03e602cc35a80bd045e00dc0cb816309a6001c21e82ae806b000c1c4802b804607cc001810b29d600ac428803502c6139c4ad8bf6806b006c01a402b803600ac01ac30b01e60b8403581bf26f900ae0f98023003653ac0b184e7006e042c9988007087a04ba010d4eb0792004e37b894c8007004c015832d012e1d5c001800d07e6088c1f6808f17160404621817d276e33c2001c757006e00ac4c18055004200d40038097001a173c0338f6900f2000a015ca11005649d4196875709d613f41b9904d004206cc0e5891b05c900ae93a832d0eae284427e84eb0d2203ac0d9821725ce105422f8540804b010c012400f801e00dc0154001800200ea01ac001006901b6000839e80d300047ed40678002199a030c00109d1017e000850680b700046a64059800226d202bc001129d014e000897e809700046a040498002322a023c001186101160008cd0808300046ab403f8002304a01cc001187d00ae0008d90805300045b7402780023652012c001167d007e0008b0a802f0004591401580022c52001cb4b0003000c000801b0169000eb9580018022012400080b50006005400b80290eae00dc19685890012362400b80390e0201a4b0c4015809202d4001801f002a0cec4479135004e00940048ff10b1206d41d2894527d5009e0008147002a224457886d31b9e04446af40259126000442480371b0a122469d4003816a000c00fc01f0056005a001c049016a069c01c80011b76495c4488af10da6051c43b4001800200dc020400186560044024811f0002000c3b3802524de2d32012c0491881000e02280490006009401386710cee2cf466780fd002a226c4088867025a0f6a013c6710cee35a2012c045002a224c30086d3001200fc01386711a7d000e02280250eae005444888610002011430082551ea2011c33b804b000600fa025c0151122095400088611ea2011c13b870106da012a023cd3f008b0104015832a808301043ab8601001a175a020c0b50c021b4c2aa80090072005c42b80150676511c448889310c2162c0fc8d3f175e4c4459a403f8092002400a88930da607e402b851919c24a7459a403d99e2) (q (ReplayFast.packedGroup 4 0x540088749002e058c2738007000a019400e8b8b0d42040433e82e505d20acc12a957500da003c0008649109500763a485df0d3a1bb40098742802f004405a806529d900563a4868d0d42564c18a84e123ae0e9400887c9009a015c02c800f0dae1c5c33983b72296014a009c0370006005400982e105ce0c9c19794d1002e00441d2801b00d2007401080092e2a02e401183c5003e4d92011c0090e061b142e683890d960e5410e865511a60ffc22b8067005d008601087030b9a0e5410089548043066450780aa803b005400982e129a20f2c03d4013802a004c1e583c9003653b437b882900a1004e00d8015002606d4251918b003a09ca009c3a50022005c00d80690012004c00fc1a517be013c01980268027005400983a1003e02e40a0401f80360d041394017802a545c34f800c802b004c1cb8a9f002a0b6c18a800f0e2e0e5c00983a50006006c03481d30af6164c01c828900f9005600b8009004600541cb80130b1200840e940178046006c0088015000e0b0c009855300b6000400782b3002e0ba4054801f004a011a011c39700262a7a010c01b07260b0c1cb830b014a00442e380ad0b121f6405980b9006e4fac086802d087a080424584db09be104200fc5eb0ce212240878417088d0056007801b000219c4161830b014a) (ReplayFast.packedGroup 3 0x1593002202d40028011001a006c000800f0bd6000c00a80190daa0184009839d006e1b3408f8009090e5d4a001c00d002e007c00e801b0002003c03080030026557c0038021091201140058048804317ac36a9752803f0694006801f006e012a00fc01d001e006c0008677001a005c38a801f108a00c4003401f8912501c01b804e803b00dc013400d801a00143ab89c5006e02f4079801d2c923d3c3148a9e803b00140068757138a02f4079859502aa139c14080e7035a13c40ea8a9f11be123a00bc57d0afe0102004c577001100562c48008800f00dc01c400582ae001437b8274800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40275 : (runProg 6 (evenMask 217) (s40275,get4 s40275 0) p40275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h64 h78 h84 h90 h93 h104 h107 h108 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40275 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R Z7192 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z751 71),Z4654,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R Z5325 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6030,Z2560,Z2560⟩⟩,⟨⟨Z165,Z3824,(R Z7586 u116 116),Z165⟩,⟨Z928,(R Z4798 u90 90),Z928,Z928⟩,⟨(R u104 Z1851 104),(R Z5454 u42 42),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2839,(R Z6386 u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4168 u84 84),Z7797,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1158 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2078 104),Z5656,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3071,Z6735,Z3071,Z3071⟩⟩,⟨⟨Z564,Z4466,Z564,Z564⟩,⟨Z1427,(R (R Z5204 u90 90) u117 117),Z1427,Z1427⟩,⟨(R u62 Z2362 62),(R Z5773 u42 42),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3372,Z6884,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3645,Z7282,(R u65 Z23 65)⟩,⟨(R u78 Z795 78),Z4691,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1740,(R (R Z5359 u90 90) u117 117),Z1740,Z1740⟩,⟨Z2630,Z6102,Z2630,Z2630⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3873,Z7622,(R u71 (R u65 Z221 65) 71)⟩,⟨Z977,Z4844,Z977,Z977⟩,⟨Z1931,Z5486,Z1931,Z1931⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6447,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4228,(R (R Z7838 u108 108) u116 116),(R u65 Z421 65)⟩,⟨(R Z1206 u56 56),(R (R Z5123 u84 84) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2183 u108 108),Z5688,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3200 126),(R Z6789 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4516 u42 42),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5243 u117 117),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2423 u43 43),Z5823,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3424,Z6910,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3729,(R Z7472 u116 116),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),(R Z4756 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,(R (R Z5381 u42 42) u90 90),Z1761,Z1761⟩,⟨(R Z2663 u116 116),Z6186,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3984,(R Z7691 u28 28),(R u7 Z304 7)⟩,⟨(R u93 Z1051 93),(R Z4879 u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1975 u118 118),(R Z5588 u42 42),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2953 121),(R Z6538 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4290 u90 90),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5149 u42 42) u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z5715 u42 42),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R Z3260 u125 125),(R Z6816 u116 116),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4563 u42 42),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1589,(R Z5270 u42 42),Z1589,Z1589⟩,⟨(R u107 Z2446 107),Z5846,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3489,(R (R Z6999 u28 28) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,(R Z7520 u116 116),(R u65 Z71 65)⟩,⟨Z879,Z4778,Z879,Z879⟩,⟨(R u107 Z1805 107),(R Z5410 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2722,Z6302,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z328 71),Z4044,(R (R Z7746 u28 28) u116 116),(R u71 Z328 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5060 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2022 71),Z5625,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),(R Z6646 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u107 Z529 107),Z4352,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1374,(R Z5178 u84 84),Z1374,Z1374⟩,⟨Z2316,(R Z5743 u117 117),Z2316,Z2316⟩,⟨Z3321,(R Z6847 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z714 7),(R Z4587 u42 42),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1638,Z5297,Z1638,Z1638⟩,⟨(R u104 Z2495 104),Z5962,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3528,Z7100,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z7220,(R u1 Z9 1)⟩,⟨Z775,(R Z4660 u117 117),Z775,Z775⟩,⟨(R u65 Z1700 65),(R Z5344 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2584,Z6046,Z2584,Z2584⟩⟩,⟨⟨Z182,Z3835,(R Z7591 u28 28),Z182⟩,⟨Z943,Z4805,Z943,Z943⟩,⟨Z1879,(R Z5460 u117 117),Z1879,Z1879⟩,⟨(R Z2849 u56 56),Z6399,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4176 u84 84) u117 117),(R Z7812 u108 108),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2105 u42 42) u43 43),(R Z5665 u42 42),(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6746 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z575,Z4486,Z575,Z575⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5212 u42 42),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z5778 u42 42),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3382,Z6888,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,(R Z7339 u108 108),(R u65 Z27 65)⟩,⟨(R u78 Z799 78),Z4702,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1746,(R Z5365 u90 90),Z1746,Z1746⟩,⟨Z2635,Z6118,Z2635,Z2635⟩⟩,⟨⟨Z247,Z3877,(R Z7641 u116 116),Z247⟩,⟨Z986,Z4851,Z986,Z986⟩,⟨(R Z1945 u40 40),(R Z5490 u117 117),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2939 57),(R Z6479 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4240 u117 117),(R (R Z7851 u108 108) u116 116),(R u65 Z431 65)⟩,⟨(R u120 Z1217 120),(R Z5131 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2188 u108 108),(R Z5694 u117 117),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3211,(R Z6796 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z625 u29 29),Z4528,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1563,Z5251,Z1563,Z1563⟩,⟨(R u107 Z2428 107),(R Z5828 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3430,(R Z6961 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,Z7490,(R u1 Z43 1)⟩,⟨(R u65 Z849 65),(R Z4761 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R (R Z5393 u90 90) u117 117),Z1765,Z1765⟩,⟨Z2669,Z6202,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z315 7),Z3998,(R Z7714 u108 108),(R u7 Z315 7)⟩,⟨Z1076,(R Z4885 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z5600,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z6558 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4298 u90 90) u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5153 u42 42) u84 84) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2261,Z5727,Z2261,Z2261⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6822,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4568 u42 42),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u93 Z1594 93),(R Z5275 u42 42),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2458,Z5855,Z2458,Z2458⟩,⟨Z3503,(R Z7018 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3789,(R Z7535 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z4783,Z897,Z897⟩,⟨Z1820,(R Z5417 u90 90),Z1820,Z1820⟩,⟨Z2740,Z6318,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z332 71),(R Z4132 u84 84),(R Z7753 u28 28),(R u71 Z332 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5065 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u104 Z2061 104),Z5633,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z3031 57),(R Z6690 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4426,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1378,(R Z5185 u84 84),Z1378,Z1378⟩,⟨Z2322,(R Z5749 u117 117),Z2322,Z2322⟩,⟨Z3327,(R Z6859 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z722 7),Z4626,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,Z5306,Z1649,Z1649⟩,⟨(R u57 Z2509 57),Z5978,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,(R (R Z7133 u28 28) u108 108),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R (R Z7255 u28 28) u116 116),(R u1 Z15 1)⟩,⟨(R Z780 u14 14),Z4670,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1706,(R (R Z5348 u90 90) u117 117),Z1706,Z1706⟩,⟨(R (R Z2607 u116 116) u118 118),Z6066,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R Z190 u84 84),Z3859,(R Z7596 u28 28),(R Z190 u84 84)⟩,⟨(R Z966 u84 84),Z4826,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1899,(R Z5467 u42 42),Z1899,Z1899⟩,⟨(R u120 Z2858 120),(R Z6410 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4187 u84 84),(R Z7821 u116 116),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R (R Z5092 u42 42) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),(R Z5670 u42 42),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6757,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z583,Z4494,Z583,Z583⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5218 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 Z2391 126),(R (R Z5784 u42 42) u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3388,Z6892,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R (R Z7393 u108 108) u116 116),(R u65 Z31 65)⟩,⟨Z811,(R Z4714 u117 117),Z811,Z811⟩,⟨Z1753,(R Z5371 u90 90),Z1753,Z1753⟩,⟨Z2655,Z6134,Z2655,Z2655⟩⟩,⟨⟨(R Z272 u14 14),Z3881,(R (R Z7650 u28 28) u116 116),(R Z272 u14 14)⟩,⟨(R Z995 u28 28),(R Z4861 u42 42),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1950 u40 40),Z5497,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z2944 57),Z6498,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z454,(R Z4263 u90 90),Z454,Z454⟩,⟨(R u120 Z1228 120),(R Z5136 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2232 107),(R Z5703 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3234 u64 64),Z6806,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z4539 u117 117),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u93 Z1580 93),Z5260,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u107 Z2434 107),(R Z5834 u117 117),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3445,(R Z6980 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,Z7500,(R u65 Z63 65)⟩,⟨(R u65 Z856 65),(R Z4766 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1789 u43 43),(R Z5398 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2676,Z6234,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z319 71),Z4022,(R Z7729 u108 108),(R u71 Z319 71)⟩,⟨Z1088,(R Z4890 u117 117),Z1088,Z1088⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5606,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2965,Z6590,Z2965,Z2965⟩⟩,⟨⟨(R Z517 u43 43),(R Z4311 u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1358,(R Z5166 u84 84),Z1358,Z1358⟩,⟨(R (R Z2266 u42 42) u43 43),Z5732,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨(R u126 Z3302 126),(R Z6837 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4575 u42 42) u117 117),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1604,Z5287,Z1604,Z1604⟩,⟨(R Z2477 u64 64),Z5862,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3512,(R Z7025 u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3801,(R Z7561 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z913 u84 84),(R Z4788 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,(R Z5439 u117 117),Z1827,Z1827⟩,⟨(R u62 Z2777 62),Z6350,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4142 u84 84),(R (R Z7763 u28 28) u108 108),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R (R Z5069 u84 84) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5639 u117 117),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6713,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z548,Z4442,Z548,Z548⟩,⟨Z1386,(R Z5193 u90 90),Z1386,Z1386⟩,⟨(R Z2342 u125 125),(R Z5763 u42 42),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3339,Z6866,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z736 71),(R Z4635 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1656 u94 94),(R Z5314 u90 90),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u57 Z2524 57),Z5994,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3564,(R Z7154 u108 108),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,Z7275,(R u65 Z19 65)⟩,⟨(R u78 Z788 78),(R Z4679 u117 117),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1725,(R Z5355 u90 90),Z1725,Z1725⟩,⟨Z2613,(R Z6086 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3863,(R Z7614 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,Z4838,Z971,Z971⟩,⟨(R Z1921 u117 117),(R Z5472 u42 42),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6422,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4222,(R Z7829 u108 108),(R u1 Z398 1)⟩,⟨Z1193,(R (R Z5117 u42 42) u84 84),Z1193,Z1193⟩,⟨(R u121 Z2126 121),(R Z5683 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6766,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z593,Z4508,Z593,Z593⟩,⟨(R u93 Z1490 93),(R Z5237 u42 42),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2404,Z5818,Z2404,Z2404⟩,⟨Z3415,(R Z6897 u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3677,(R Z7447 u28 28),Z35⟩,⟨(R u1 Z823 1),Z4732,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,(R (R Z5376 u42 42) u90 90),Z1757,Z1757⟩,⟨Z2659,(R Z6162 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u78 Z290 78),Z3885,(R Z7674 u108 108),(R u78 Z290 78)⟩,⟨Z1046,(R Z4866 u42 42),Z1046,Z1046⟩,⟨Z1957,Z5502,Z1957,Z1957⟩,⟨(R u57 Z2948 57),Z6522,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4282 u90 90),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u57 Z1244 57),(R Z5141 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z5710 u42 42),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3256,Z6811,Z3256,Z3256⟩⟩,⟨⟨(R u93 Z641 93),(R Z4558 u42 42),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1584,(R Z5264 u117 117),Z1584,Z1584⟩,⟨(R u107 Z2439 107),Z5841,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3469,(R Z6992 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R Z7512 u28 28),(R u65 Z67 65)⟩,⟨Z869,Z4773,Z869,Z869⟩,⟨Z1794,(R (R Z5404 u90 90) u117 117),Z1794,Z1794⟩,⟨Z2686,Z6258,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z324 71),Z4031,(R Z7741 u28 28),(R u71 Z324 71)⟩,⟨Z1103,(R Z4900 u117 117),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R Z5612 u42 42),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6614 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z522,(R Z4330 u42 42),Z522,Z522⟩,⟨Z1369,(R Z5172 u84 84),Z1369,Z1369⟩,⟨Z2300,Z5737,Z2300,Z2300⟩,⟨(R u126 Z3306 126),(R Z6842 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z705,(R Z4583 u42 42),Z705,Z705⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5292,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2482 104),(R Z5871 u117 117),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3521,(R Z7051 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z161,Z3808,(R Z7566 u116 116),Z161⟩,⟨Z917,(R Z4793 u90 90),Z917,Z917⟩,⟨Z1834,Z5447,Z1834,Z1834⟩,⟨(R u62 Z2790 62),(R Z6363 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4152 u42 42) u84 84),(R (R Z7768 u28 28) u116 116),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R (R Z5075 u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5645,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z3057 121),Z6720,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z555,(R Z4455 u117 117),Z555,Z555⟩,⟨Z1391,(R (R Z5198 u42 42) u90 90),Z1391,Z1391⟩,⟨(R Z2347 u125 125),(R Z5768 u42 42),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3353,(R Z6878 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z745 71),Z4648,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R Z5320 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),(R Z6014 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,(R Z7161 u116 116),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3606,Z7196,(R u1 Z5 1)⟩,⟨Z754,Z4655,Z754,Z754⟩,⟨(R u65 Z1694 65),(R Z5326 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z6034,Z2576,Z2576⟩⟩,⟨⟨Z166,Z3825,(R Z7588 u28 28),Z166⟩,⟨Z938,Z4801,Z938,Z938⟩,⟨(R u104 Z1857 104),Z5456,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2842,(R Z6387 u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z365 71),(R Z4170 u84 84),(R Z7799 u108 108),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z5657,Z2083,Z2083⟩,⟨(R Z3092 u64 64),(R Z6738 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z572 u28 28),Z4472,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1430,(R Z5206 u90 90),Z1430,Z1430⟩,⟨(R u126 Z2377 126),(R Z5774 u42 42),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3373,Z6885,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3647,(R (R Z7288 u108 108) u116 116),(R u65 Z24 65)⟩,⟨(R u78 Z796 78),(R Z4694 u117 117),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1741,(R Z5361 u90 90),Z1741,Z1741⟩,⟨Z2632,Z6106,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3874,(R (R Z7628 u108 108) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z980,(R Z4845 u117 117),Z980,Z980⟩,⟨Z1933,Z5487,Z1933,Z1933⟩,⟨(R u57 Z2935 57),Z6450,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4232,(R Z7839 u108 108),(R u65 Z424 65)⟩,⟨(R Z1207 u56 56),(R Z5125 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2185 u108 108),(R Z5689 u117 117),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3202 126),Z6793,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z598 u108 108),Z4524,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5245,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2424 u43 43),(R Z5824 u117 117),(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3425,Z6953,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3732,(R Z7475 u108 108),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),(R Z4757 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1762,(R Z5390 u90 90),Z1762,Z1762⟩,⟨(R Z2664 u116 116),Z6190,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3985 u90 90),(R (R Z7693 u28 28) u108 108),(R u7 Z305 7)⟩,⟨(R u93 Z1054 93),Z4881,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1977,Z5591,Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z6542 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4292 u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5150 u42 42) u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2241 107),(R Z5716 u42 42),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3261 u125 125),Z6817,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4564 u42 42),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u93 Z1590 93),(R Z5271 u42 42),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2451,(R Z5848 u117 117),Z2451,Z2451⟩,⟨Z3498,Z7009,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3778,(R Z7522 u28 28),Z88⟩,⟨Z881,Z4779,Z881,Z881⟩,⟨(R u107 Z1808 107),(R Z5411 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2731,Z6306,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z329 71),(R Z4123 u84 84),(R Z7747 u28 28),(R u71 Z329 71)⟩,⟨(R Z1125 u118 118),(R Z5061 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2023 71),Z5626,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),Z6650,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z531,Z4362,Z531,Z531⟩,⟨Z1375,(R (R Z5179 u84 84) u117 117),Z1375,Z1375⟩,⟨Z2318,Z5745,Z2318,Z2318⟩,⟨Z3322,Z6849,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z716 7),Z4622,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1639,(R Z5299 u117 117),Z1639,Z1639⟩,⟨(R u104 Z2500 104),Z5966,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3531,(R Z7105 u116 116),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,Z7231,(R u1 Z12 1)⟩,⟨Z777,Z4666,Z777,Z777⟩,⟨(R u65 Z1701 65),(R Z5345 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2585,Z6054,Z2585,Z2585⟩⟩,⟨⟨Z185,Z3837,(R (R Z7593 u28 28) u108 108),Z185⟩,⟨Z958,Z4806,Z958,Z958⟩,⟨Z1893,Z5462,Z1893,Z1893⟩,⟨(R Z2850 u56 56),Z6406,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4182 u84 84),(R (R Z7813 u108 108) u116 116),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1169 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5666 u42 42),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6751,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z577,Z4488,Z577,Z577⟩,⟨(R Z1443 u90 90),Z5214,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u126 Z2386 126),(R (R Z5779 u42 42) u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3384,Z6889,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R Z7354 u28 28),(R u65 Z28 65)⟩,⟨(R u78 Z800 78),Z4703,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1749,(R Z5366 u90 90),Z1749,Z1749⟩,⟨Z2637,Z6122,Z2637,Z2637⟩⟩,⟨⟨(R Z268 u14 14),Z3878,(R Z7644 u28 28),(R Z268 u14 14)⟩,⟨Z989,Z4853,Z989,Z989⟩,⟨(R Z1946 u40 40),Z5492,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u57 Z2940 57),(R Z6486 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z436,Z4247,Z436,Z436⟩,⟨Z1222,(R Z5132 u84 84),Z1222,Z1222⟩,⟨(R u107 Z2226 107),Z5696,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3231,Z6799,Z3231,Z3231⟩⟩,⟨⟨(R u78 Z626 78),Z4531,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1574 u29 29),(R Z5254 u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2429,Z5830,Z2429,Z2429⟩,⟨Z3437,Z6964,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,(R Z7491 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),(R Z4762 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1771,(R Z5395 u90 90),Z1771,Z1771⟩,⟨Z2670,Z6206,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z316 7),Z4002,(R Z7716 u116 116),(R u7 Z316 7)⟩,⟨Z1077,Z4887,Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z5601,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z493,(R (R Z4300 u90 90) u117 117),Z493,Z493⟩,⟨(R Z1312 u28 28),(R (R Z5155 u42 42) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2262,(R Z5728 u117 117),Z2262,Z2262⟩,⟨(R u126 Z3293 126),(R Z6829 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4570 u42 42),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u93 Z1595 93),(R Z5276 u42 42),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2461,Z5856,Z2461,Z2461⟩,⟨Z3505,(R Z7020 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3792,(R Z7548 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,(R Z4784 u90 90),Z909,Z909⟩,⟨Z1821,(R Z5433 u42 42),Z1821,Z1821⟩,⟨Z2741,(R Z6334 u108 108),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z333 71),(R Z4138 u84 84),(R (R Z7755 u28 28) u108 108),(R u71 Z333 71)⟩,⟨Z1129,(R Z5066 u84 84),Z1129,Z1129⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5634 u117 117),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z3033 57),(R (R Z6694 u108 108) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z540,(R Z4430 u42 42),Z540,Z540⟩,⟨Z1379,(R Z5186 u84 84),Z1379,Z1379⟩,⟨Z2325,Z5752,Z2325,Z2325⟩,⟨Z3328,(R Z6861 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),Z4627,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1651,(R Z5308 u117 117),Z1651,Z1651⟩,⟨(R u57 Z2512 57),Z5982,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,(R Z7143 u116 116),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,Z7265,(R u1 Z16 1)⟩,⟨Z783,Z4671,Z783,Z783⟩,⟨Z1712,(R Z5350 u90 90),Z1712,Z1712⟩,⟨(R (R Z2608 u116 116) u118 118),Z6070,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R Z191 u84 84),Z3860,(R Z7601 u108 108),(R Z191 u84 84)⟩,⟨(R Z967 u84 84),(R Z4828 u42 42),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1902,(R Z5468 u42 42),Z1902,Z1902⟩,⟨(R u120 Z2859 120),(R Z6411 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4188 u84 84),Z7822,(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R Z5096 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5671 u42 42),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6758,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z584,Z4495,Z584,Z584⟩,⟨(R u93 Z1484 93),Z5220,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z5785 u42 42) u117 117),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3390,Z6893,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R Z7401 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R Z4715 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1754,(R Z5372 u90 90),Z1754,Z1754⟩,⟨Z2656,Z6138,Z2656,Z2656⟩⟩,⟨⟨(R u78 Z287 78),Z3882,(R Z7656 u108 108),(R u78 Z287 78)⟩,⟨Z1023,(R Z4862 u42 42),Z1023,Z1023⟩,⟨(R u104 Z1951 104),Z5498,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2945 57),Z6502,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4266 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1229 u84 84),(R Z5137 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2233 107),(R Z5704 u117 117),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3235 u64 64),Z6807,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4547,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u93 Z1581 93),Z5261,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z5837,Z2435,Z2435⟩,⟨Z3446,Z6985,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,Z7506,(R u65 Z64 65)⟩,⟨Z859,(R Z4767 u84 84),Z859,Z859⟩,⟨(R Z1790 u43 43),(R (R Z5399 u90 90) u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2680,Z6242,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z320 71),Z4026,(R Z7735 u28 28),(R u71 Z320 71)⟩,⟨(R Z1098 u30 30),Z4892,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5609 u42 42),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6594 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z518 u43 43),Z4318,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1363 u28 28),(R Z5167 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z5733,Z2295,Z2295⟩,⟨(R u126 Z3303 126),(R Z6839 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4576 u42 42) u117 117),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1606,(R Z5288 u117 117),Z1606,Z1606⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z5864 u117 117),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3515,(R (R Z7032 u108 108) u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3803,(R (R Z7562 u108 108) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4789 u42 42) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1828,Z5443,Z1828,Z1828⟩,⟨(R u62 Z2780 62),Z6354,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4144 u84 84),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R Z5071 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5641,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z3048 121),Z6714,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z550,Z4447,Z550,Z550⟩,⟨Z1388,(R Z5195 u90 90),Z1388,Z1388⟩,⟨(R Z2344 u125 125),(R (R Z5764 u42 42) u117 117),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3341,(R Z6867 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z739 71),Z4642,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1658 u94 94),(R Z5316 u90 90),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2525 57),Z5998,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3566,(R Z7156 u116 116),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z7276 u116 116),(R u65 Z20 65)⟩,⟨Z790,Z4686,Z790,Z790⟩,⟨(R Z1734 u42 42),(R Z5356 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2619,Z6090,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3864,(R Z7616 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z973,(R Z4839 u42 42),Z973,Z973⟩,⟨(R Z1922 u117 117),Z5481,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u120 Z2913 120),(R Z6434 u108 108),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u1 Z404 1),Z4224,(R Z7830 u116 116),(R u1 Z404 1)⟩,⟨Z1196,(R Z5120 u84 84),Z1196,Z1196⟩,⟨(R u121 Z2128 121),Z5685,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3181 62),Z6772,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z594 u108 108),Z4510,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5239,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2409,(R Z5819 u117 117),Z2409,Z2409⟩,⟨Z3417,Z6898,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3706,(R (R Z7449 u28 28) u108 108),(R u1 Z36 1)⟩,⟨(R u1 Z825 1),(R Z4751 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1758,(R (R Z5377 u42 42) u90 90),Z1758,Z1758⟩,⟨(R Z2660 u116 116),Z6174,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u78 Z291 78),Z3886,(R Z7676 u116 116),(R u78 Z291 78)⟩,⟨(R Z1047 u29 29),(R Z4867 u42 42),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u104 Z1961 104),(R Z5504 u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2949 121),(R Z6526 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4284 u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5142 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z5711 u42 42),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3257,Z6812,Z3257,Z3257⟩⟩,⟨⟨(R u93 Z644 93),(R Z4560 u42 42),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1585,Z5266,Z1585,Z1585⟩,⟨(R u107 Z2440 107),Z5842,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3470,(R Z6994 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,Z7516,(R u65 Z68 65)⟩,⟨Z873,(R Z4774 u42 42),Z873,Z873⟩,⟨(R u107 Z1796 107),(R Z5406 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2689 u56 56),Z6291,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4034 u117 117),(R Z7742 u28 28),(R u71 Z325 71)⟩,⟨Z1105,Z4903,Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R (R Z5613 u42 42) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6618,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4331 u42 42),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1370,(R Z5173 u84 84),Z1370,Z1370⟩,⟨Z2304,(R Z5739 u117 117),Z2304,Z2304⟩,⟨Z3317,(R (R Z6844 u28 28) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z707 7),(R Z4584 u42 42),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5293,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u104 Z2488 104),(R Z5947 u116 116),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3522,(R Z7072 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z162,Z3818,(R Z7568 u28 28),Z162⟩,⟨Z919,(R Z4794 u90 90),Z919,Z919⟩,⟨Z1838,Z5448,Z1838,Z1838⟩,⟨(R u62 Z2792 62),Z6370,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4162 u84 84),(R Z7772 u108 108),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),(R (R Z5076 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2074 104),(R Z5648 u117 117),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6721 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z557,Z4462,Z557,Z557⟩,⟨Z1392,(R Z5200 u90 90),Z1392,Z1392⟩,⟨Z2348,(R Z5769 u42 42),Z2348,Z2348⟩,⟨Z3355,(R (R Z6879 u108 108) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z746 71),Z4650,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1668 1),(R Z5321 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2547 121),Z6018,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,(R (R Z7168 u108 108) u116 116),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3610,Z7208,(R u1 Z6 1)⟩,⟨Z758,(R Z4658 u117 117),Z758,Z758⟩,⟨(R u65 Z1695 65),(R Z5341 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2581,Z6038,Z2581,Z2581⟩⟩,⟨⟨Z178,Z3830,(R Z7589 u28 28),Z178⟩,⟨Z940,Z4802,Z940,Z940⟩,⟨(R (R Z1868 u108 108) u116 116),Z5457,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2843,(R Z6394 u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z366 71),(R Z4171 u84 84),(R Z7801 u116 116),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),(R (R Z5082 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),(R Z5659 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6741,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z573,(R Z4473 u42 42),Z573,Z573⟩,⟨Z1439,(R Z5207 u90 90),Z1439,Z1439⟩,⟨(R u126 Z2380 126),(R (R Z5775 u42 42) u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3375,Z6886,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,(R Z7290 u116 116),(R u65 Z25 65)⟩,⟨(R u78 Z797 78),(R Z4695 u117 117),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1743,(R Z5362 u90 90),Z1743,Z1743⟩,⟨Z2633,Z6110,Z2633,Z2633⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3875,(R Z7632 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z982,Z4848,Z982,Z982⟩,⟨Z1942,Z5488,Z1942,Z1942⟩,⟨(R u57 Z2936 57),(R Z6454 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4236,(R Z7842 u116 116),(R u65 Z427 65)⟩,⟨Z1210,(R Z5127 u84 84),Z1210,Z1210⟩,⟨(R Z2186 u108 108),Z5692,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3205 126),Z6794,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z599,Z4526,Z599,Z599⟩,⟨Z1553,(R Z5248 u42 42),Z1553,Z1553⟩,⟨(R Z2426 u43 43),Z5826,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3427,(R Z6955 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R (R Z7484 u108 108) u116 116),(R u1 Z41 1)⟩,⟨(R u65 Z845 65),(R (R Z4758 u42 42) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,(R Z5391 u90 90),Z1763,Z1763⟩,⟨Z2665,(R Z6194 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z306 7),(R Z3986 u90 90),(R Z7694 u28 28),(R u7 Z306 7)⟩,⟨(R u93 Z1060 93),Z4882,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1990 7),Z5592,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R Z6546 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z481,(R Z4295 u90 90),Z481,Z481⟩,⟨Z1296,(R (R Z5151 u42 42) u84 84),Z1296,Z1296⟩,⟨Z2259,Z5725,Z2259,Z2259⟩,⟨(R Z3263 u125 125),Z6818,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4566 u42 42),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u93 Z1591 93),(R Z5272 u42 42),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2454,(R Z5849 u117 117),Z2454,Z2454⟩,⟨Z3500,(R Z7014 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R (R Z7527 u28 28) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,(R Z4780 u117 117),Z882,Z882⟩,⟨Z1814,(R (R Z5413 u90 90) u117 117),Z1814,Z1814⟩,⟨Z2735,(R Z6310 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),(R Z4124 u84 84),(R (R Z7750 u28 28) u108 108),(R u71 Z330 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5062 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u104 Z2058 104),Z5630,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z3022 57),(R Z6658 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 Z532 107),Z4364,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1376,(R Z5181 u84 84),Z1376,Z1376⟩,⟨Z2319,Z5746,Z2319,Z2319⟩,⟨Z3323,(R Z6852 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z719 7),Z4623,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1640,Z5301,Z1640,Z1640⟩,⟨(R Z2503 u108 108),Z5970,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3534,(R Z7114 u108 108),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3616,Z7241,(R u1 Z13 1)⟩,⟨Z778,Z4667,Z778,Z778⟩,⟨(R u65 Z1703 65),(R Z5346 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2586,Z6058,Z2586,Z2586⟩⟩,⟨⟨(R Z188 u84 84),Z3854,(R Z7594 u28 28),(R Z188 u84 84)⟩,⟨Z961,Z4807,Z961,Z961⟩,⟨Z1894,(R Z5465 u42 42),Z1894,Z1894⟩,⟨(R u120 Z2856 120),Z6407,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4183 u84 84),(R Z7814 u108 108),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1171 71),(R (R Z5087 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),(R Z5667 u42 42),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3119 u116 116),(R Z6754 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z578,Z4490,Z578,Z578⟩,⟨(R (R Z1444 u84 84) u90 90),Z5215,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u126 Z2388 126),(R Z5781 u42 42),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,Z6890,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R Z7359 u28 28),(R u65 Z29 65)⟩,⟨Z801,Z4704,Z801,Z801⟩,⟨Z1750,(R Z5367 u90 90),Z1750,Z1750⟩,⟨Z2651,Z6126,Z2651,Z2651⟩⟩,⟨⟨(R Z269 u14 14),Z3879,(R (R Z7648 u28 28) u108 108),(R Z269 u14 14)⟩,⟨(R Z991 u28 28),Z4857,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R Z1948 u40 40),Z5493,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z2941 57),Z6491,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z440,Z4248,Z440,Z440⟩,⟨(R u120 Z1223 120),(R Z5133 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2228 107),Z5697,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3232 u64 64),(R Z6804 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z4532,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1578,Z5257,Z1578,Z1578⟩,⟨Z2430,Z5831,Z2430,Z2430⟩,⟨Z3441,Z6965,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,Z7498,(R u1 Z45 1)⟩,⟨(R u65 Z853 65),(R Z4763 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u43 43),(R Z5396 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2674,(R Z6218 u108 108),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z317 7),Z4006,(R Z7719 u108 108),(R u7 Z317 7)⟩,⟨Z1079,Z4888,Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z5602,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),Z6570,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z514,(R Z4306 u90 90),Z514,Z514⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5156 u42 42) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2263 u42 42) u43 43),Z5730,(R (R Z2263 u42 42) u43 43),(R (R Z2263 u42 42) u43 43)⟩,⟨(R u126 Z3294 126),Z6832,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4571 u42 42),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1597,Z5285,Z1597,Z1597⟩,⟨Z2467,(R Z5858 u117 117),Z2467,Z2467⟩,⟨Z3506,Z7021,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3799,(R Z7553 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4786 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1822,Z5436,Z1822,Z1822⟩,⟨Z2744,Z6338,Z2744,Z2744⟩⟩,⟨⟨Z334,(R Z4139 u84 84),(R Z7756 u28 28),Z334⟩,⟨(R u7 Z1132 7),(R Z5067 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5636,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z3045 121),(R Z6702 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z546,(R Z4431 u42 42),Z546,Z546⟩,⟨Z1381,(R (R Z5188 u84 84) u117 117),Z1381,Z1381⟩,⟨Z2332,(R Z5761 u42 42),Z2332,Z2332⟩,⟨Z3333,Z6863,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z725 7),Z4628,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1654 u94 94),(R Z5309 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2515 57),Z5986,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3550,Z7145,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3632,(R Z7270 u116 116),(R u1 Z17 1)⟩,⟨(R u78 Z785 78),Z4674,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1713,(R Z5351 u90 90),Z1713,Z1713⟩,⟨(R Z2611 u118 118),Z6074,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z192 u84 84),Z3861,Z7605,(R Z192 u84 84)⟩,⟨(R Z968 u84 84),Z4831,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1919,(R (R Z5469 u42 42) u117 117),Z1919,Z1919⟩,⟨(R u120 Z2860 120),Z6414,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4213 u42 42),(R Z7827 u108 108),(R u1 Z395 1)⟩,⟨Z1182,(R Z5100 u84 84),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5680,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6760 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z586,(R Z4498 u117 117),Z586,Z586⟩,⟨(R u93 Z1485 93),Z5221,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z5788 u42 42),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3412,Z6894,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3672,(R Z7413 u28 28),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),(R Z4716 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,(R (R Z5374 u42 42) u90 90),Z1755,Z1755⟩,⟨Z2657,Z6142,Z2657,Z2657⟩⟩,⟨⟨(R u78 Z288 78),Z3883,(R Z7663 u108 108),(R u78 Z288 78)⟩,⟨Z1030,(R Z4863 u42 42),Z1030,Z1030⟩,⟨(R u104 Z1952 104),(R Z5499 u117 117),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2946 57),(R Z6518 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4274 u42 42) u90 90),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1235,(R (R Z5138 u42 42) u84 84),Z1235,Z1235⟩,⟨(R u107 Z2234 107),Z5707,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3245,(R Z6808 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4548,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u93 Z1582 93),Z5262,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2437,Z5838,Z2437,Z2437⟩,⟨Z3447,(R Z6988 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R Z7508 u108 108),(R u65 Z65 65)⟩,⟨Z864,(R Z4768 u90 90),Z864,Z864⟩,⟨(R Z1791 u43 43),(R Z5401 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2681,Z6246,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z321 71),Z4028,(R (R Z7737 u28 28) u108 108),(R u71 Z321 71)⟩,⟨(R Z1101 u30 30),Z4893,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5610 u42 42),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6599,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),Z4322,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1364 u28 28),(R Z5170 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2296,(R Z5734 u117 117),Z2296,Z2296⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6840 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4581 u42 42),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1614,Z5290,Z1614,Z1614⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z5865 u117 117),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3517,(R Z7034 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3805,(R Z7563 u108 108),Z141⟩,⟨(R Z915 u90 90),(R Z4791 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1832,(R Z5444 u42 42),Z1832,Z1832⟩,⟨(R u62 Z2781 62),Z6358,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4148 u84 84),(R (R Z7765 u28 28) u108 108),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5072 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2071 104),Z5642,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z3055 121),Z6717,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z551,Z4450,Z551,Z551⟩,⟨Z1389,(R Z5196 u90 90),Z1389,Z1389⟩,⟨(R Z2345 u125 125),(R Z5766 u42 42),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3351,Z6868,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z740 71),Z4643,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,(R (R Z5317 u42 42) u90 90),Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z6002,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,Z7157,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z7277,(R u65 Z21 65)⟩,⟨Z791,Z4687,Z791,Z791⟩,⟨Z1735,(R Z5357 u90 90),Z1735,Z1735⟩,⟨Z2620,(R Z6094 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,(R Z7619 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z974,Z4841,Z974,Z974⟩,⟨(R Z1923 u117 117),Z5482,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6442 u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4226,(R Z7832 u116 116),(R u65 Z415 65)⟩,⟨Z1203,(R Z5121 u84 84),Z1203,Z1203⟩,⟨Z2171,Z5686,Z2171,Z2171⟩,⟨(R u62 Z3191 62),(R Z6783 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z595 u108 108),Z4511,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5240,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2415,Z5821,Z2415,Z2415⟩,⟨Z3420,(R Z6899 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3725,(R Z7466 u116 116),(R u1 Z37 1)⟩,⟨(R u1 Z827 1),(R (R Z4752 u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1759,(R (R (R Z5378 u42 42) u90 90) u117 117),Z1759,Z1759⟩,⟨(R Z2661 u116 116),Z6178,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u78 Z293 78),(R Z3980 u84 84),(R (R Z7683 u108 108) u116 116),(R u78 Z293 78)⟩,⟨(R Z1048 u29 29),Z4876,(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R u104 Z1963 104),(R Z5505 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2951 121),Z6531,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z470,(R Z4286 u90 90),Z470,Z470⟩,⟨(R u121 Z1276 121),(R (R Z5144 u84 84) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z5712 u42 42),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R Z3258 u125 125),(R Z6814 u108 108),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4561 u42 42),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1586,Z5267,Z1586,Z1586⟩,⟨Z2441,(R Z5843 u117 117),Z2441,Z2441⟩,⟨Z3471,(R (R Z6997 u28 28) u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z7518 u108 108),(R u65 Z69 65)⟩,⟨Z875,Z4776,Z875,Z875⟩,⟨Z1797,(R Z5407 u90 90),Z1797,Z1797⟩,⟨(R Z2691 u56 56),Z6294,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4036 u117 117),(R (R Z7744 u28 28) u108 108),(R u71 Z326 71)⟩,⟨Z1108,(R (R Z5057 u84 84) u90 90),Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z5615 u42 42),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6622 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z525,Z4342,Z525,Z525⟩,⟨Z1372,(R (R Z5174 u84 84) u117 117),Z1372,Z1372⟩,⟨Z2310,Z5741,Z2310,Z2310⟩,⟨Z3318,(R Z6845 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z710 7),(R Z4585 u42 42),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5294 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2489 104),Z5954,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3524,(R Z7080 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z163,Z3821,(R Z7578 u28 28),Z163⟩,⟨Z922,(R (R Z4795 u90 90) u117 117),Z922,Z922⟩,⟨(R u104 Z1845 104),(R Z5450 u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2825,Z6374,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),(R Z4166 u84 84),(R Z7783 u108 108),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),(R (R Z5077 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5652,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z3059 121),Z6724,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z559,Z4463,Z559,Z559⟩,⟨Z1393,(R Z5201 u90 90),Z1393,Z1393⟩,⟨(R u62 Z2351 62),(R (R Z5770 u42 42) u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3357,(R Z6880 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z748 71),Z4651,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z5322 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z6022 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,(R Z7170 u116 116),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3611,(R Z7217 u28 28),(R u1 Z7 1)⟩,⟨Z768,(R Z4659 u117 117),Z768,Z768⟩,⟨(R u65 Z1698 65),(R (R Z5342 u42 42) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,Z6042,Z2582,Z2582⟩⟩,⟨⟨Z180,Z3833,(R Z7590 u28 28),Z180⟩,⟨Z942,(R Z4803 u42 42),Z942,Z942⟩,⟨Z1871,Z5458,Z1871,Z1871⟩,⟨(R Z2848 u56 56),Z6398,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4172 u84 84),Z7802,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1165 71),(R (R Z5083 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),(R Z5664 u42 42),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6744 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z574,(R Z4474 u42 42),Z574,Z574⟩,⟨(R (R Z1441 u84 84) u90 90),Z5211,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),(R Z5777 u42 42),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3378,Z6887,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,(R Z7322 u28 28),(R u65 Z26 65)⟩,⟨(R u78 Z798 78),(R Z4696 u117 117),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1744,(R (R Z5363 u42 42) u90 90),Z1744,Z1744⟩,⟨Z2634,Z6114,Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3876,(R Z7639 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z983,(R Z4849 u42 42),Z983,Z983⟩,⟨Z1943,Z5489,Z1943,Z1943⟩,⟨(R u57 Z2938 57),(R Z6478 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4239 u117 117),(R (R Z7849 u108 108) u116 116),(R u65 Z428 65)⟩,⟨(R u120 Z1212 120),(R (R Z5128 u42 42) u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2187,Z5693,Z2187,Z2187⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),Z6795,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4527,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1560,Z5250,Z1560,Z1560⟩,⟨(R Z2427 u43 43),Z5827,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3428,(R Z6957 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R Z7486 u116 116),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),(R Z4760 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1764,(R Z5392 u90 90),Z1764,Z1764⟩,⟨Z2668,Z6198,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z314 7),(R Z3988 u90 90),(R (R Z7695 u28 28) u116 116),(R u7 Z314 7)⟩,⟨(R Z1072 u117 117),Z4883,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5598 u42 42),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4296 u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5152 u42 42) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2260,Z5726,Z2260,Z2260⟩,⟨(R u126 Z3291 126),(R Z6819 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4567 u42 42),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u93 Z1592 93),(R (R Z5273 u42 42) u117 117),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2455,Z5852,Z2455,Z2455⟩,⟨Z3501,Z7016,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3783,(R (R Z7529 u28 28) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z885,Z4782,Z885,Z885⟩,⟨Z1818,(R (R Z5414 u90 90) u117 117),Z1818,Z1818⟩,⟨Z2738,Z6314,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4128 u84 84) u90 90),(R (R Z7752 u28 28) u116 116),(R u71 Z331 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5063 u42 42) u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5632,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u57 Z3029 57),(R Z6666 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4422,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1377,(R Z5182 u84 84),Z1377,Z1377⟩,⟨Z2320,(R Z5748 u117 117),Z2320,Z2320⟩,⟨Z3326,Z6856,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z720 7),Z4624,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1642,Z5302,Z1642,Z1642⟩,⟨Z2507,Z5974,Z2507,Z2507⟩,⟨Z3545,(R Z7124 u108 108),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3618,(R (R Z7253 u28 28) u108 108),(R u1 Z14 1)⟩,⟨(R Z779 u14 14),Z4668,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1704 65),(R Z5347 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,(R Z6062 u28 28),Z2596,Z2596⟩⟩,⟨⟨Z189,Z3858,(R (R Z7595 u28 28) u116 116),Z189⟩,⟨(R Z964 u84 84),(R Z4809 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,(R Z5466 u42 42),Z1897,Z1897⟩,⟨(R u120 Z2857 120),(R Z6409 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z387,(R Z4184 u84 84),(R Z7819 u108 108),Z387⟩,⟨(R u71 Z1172 71),(R Z5090 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R (R Z5668 u42 42) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3120 u108 108),Z6756,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z580,Z4492,Z580,Z580⟩,⟨(R Z1445 u84 84),Z5216,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5782 u42 42),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3386,(R Z6891 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,(R (R Z7360 u28 28) u116 116),(R u65 Z30 65)⟩,⟨Z809,Z4707,Z809,Z809⟩,⟨Z1752,(R (R Z5369 u90 90) u117 117),Z1752,Z1752⟩,⟨Z2652,(R Z6130 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z270,Z3880,(R Z7649 u28 28),Z270⟩,⟨(R Z994 u28 28),(R Z4860 u42 42),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1949,(R Z5495 u117 117),Z1949,Z1949⟩,⟨(R u57 Z2942 57),(R Z6494 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z443,Z4252,Z443,Z443⟩,⟨(R u120 Z1224 120),(R (R Z5134 u84 84) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2230 107),Z5700,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3233 u64 64),Z6805,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z629 78),Z4535,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1579 u29 29),(R Z5258 u42 42),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u107 Z2433 107),(R Z5833 u117 117),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3443,(R Z6978 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3750,(R Z7499 u116 116),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),(R (R Z4764 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R Z5397 u90 90),Z1788,Z1788⟩,⟨Z2675,(R Z6226 u116 116),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z318 71),(R Z4010 u42 42),(R (R Z7728 u108 108) u116 116),(R u71 Z318 71)⟩,⟨Z1082,Z4889,Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z5604 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6586 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4308 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1341,(R Z5165 u84 84),Z1341,Z1341⟩,⟨(R (R Z2264 u42 42) u43 43),Z5731,(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6835 u108 108),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4574 u42 42) u117 117),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1598,Z5286,Z1598,Z1598⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z5859 u117 117),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3509,(R Z7023 u108 108),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3800,Z7554,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4787 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1826,Z5437,Z1826,Z1826⟩,⟨Z2745,(R Z6342 u116 116),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z335 7),(R Z4140 u84 84),(R (R Z7757 u28 28) u116 116),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z5068 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2067 104),Z5638,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z3046 121),(R Z6710 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z547,(R Z4432 u42 42),Z547,Z547⟩,⟨Z1384,(R Z5192 u84 84),Z1384,Z1384⟩,⟨Z2336,(R Z5762 u42 42),Z2336,Z2336⟩,⟨Z3337,(R Z6865 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z733 71),Z4631,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1655 u94 94),Z5312,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2518 57),(R Z5990 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,(R Z7150 u116 116),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R Z7274 u108 108),(R u1 Z18 1)⟩,⟨(R u78 Z787 78),Z4675,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1724,(R (R Z5353 u42 42) u90 90),Z1724,Z1724⟩,⟨(R (R Z2612 u116 116) u118 118),Z6078,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z194,Z3862,Z7612,Z194⟩,⟨Z969,Z4832,Z969,Z969⟩,⟨(R Z1920 u117 117),(R Z5471 u42 42),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2877 u117 117),Z6418,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4215 u42 42),(R (R Z7828 u108 108) u116 116),(R u1 Z396 1)⟩,⟨Z1184,(R Z5115 u84 84),Z1184,Z1184⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5681,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6762 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z589,Z4506,Z589,Z589⟩,⟨(R u93 Z1487 93),Z5236,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2401,Z5817,Z2401,Z2401⟩,⟨Z3413,Z6895,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R Z7430 u108 108),(R u65 Z34 65)⟩,⟨(R u1 Z819 1),(R Z4719 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1756,(R (R Z5375 u42 42) u90 90),Z1756,Z1756⟩,⟨Z2658,(R Z6154 u108 108),Z2658,Z2658⟩⟩,⟨⟨Z289,Z3884,(R Z7669 u108 108),Z289⟩,⟨(R Z1044 u29 29),(R (R Z4864 u42 42) u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u104 Z1954 104),Z5501,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2947 57),(R Z6519 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4276 u42 42) u90 90),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u57 Z1239 57),(R Z5140 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2235 107),(R Z5709 u42 42),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3246,Z6810,Z3246,Z3246⟩⟩,⟨⟨(R u93 Z637 93),Z4551,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1583 93),Z5263,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u107 Z2438 107),(R Z5839 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3449,(R Z6990 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7510 u116 116),(R u65 Z66 65)⟩,⟨Z868,Z4772,Z868,Z868⟩,⟨(R u107 Z1793 107),(R Z5402 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2682,(R Z6254 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u71 Z322 71),Z4030,(R (R Z7739 u28 28) u116 116),(R u71 Z322 71)⟩,⟨(R Z1102 u30 30),(R Z4899 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5611 u42 42),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6602,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z520,(R Z4329 u42 42),Z520,Z520⟩,⟨(R Z1365 u28 28),(R Z5171 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2297,Z5736,Z2297,Z2297⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6841 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4582 u42 42),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5291,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u40 40) u64 64),Z5868,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3519,(R Z7043 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z153,Z3806,(R Z7564 u116 116),Z153⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4792 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1833,Z5446,Z1833,Z1833⟩,⟨(R u62 Z2789 62),(R Z6362 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4150 u42 42) u84 84),(R (R Z7766 u28 28) u116 116),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R (R Z5073 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5643 u117 117),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6719,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z553,Z4452,Z553,Z553⟩,⟨Z1390,(R Z5197 u90 90),Z1390,Z1390⟩,⟨(R Z2346 u125 125),(R Z5767 u42 42),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3352,(R Z6870 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z742 71),Z4644,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R Z5319 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6006,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,(R Z7159 u108 108),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7279 u108 108),(R u65 Z22 65)⟩,⟨Z794,Z4688,Z794,Z794⟩,⟨(R Z1736 u42 42),(R Z5358 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2623,Z6098,Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,(R Z7621 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z976,Z4843,Z976,Z976⟩,⟨Z1924,(R Z5484 u117 117),Z1924,Z1924⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6446,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4227,(R Z7837 u108 108),(R u65 Z418 65)⟩,⟨(R Z1205 u56 56),(R Z5122 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2180,Z5687,Z2180,Z2180⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6786,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4514 u42 42),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5241,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2417,Z5822,Z2417,Z2417⟩,⟨Z3422,Z6900,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3727,(R Z7470 u108 108),(R u1 Z38 1)⟩,⟨(R u1 Z830 1),(R Z4755 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1760,(R (R Z5380 u42 42) u90 90),Z1760,Z1760⟩,⟨(R Z2662 u116 116),Z6182,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z296,Z3982,(R Z7688 u28 28),Z296⟩,⟨(R Z1049 u29 29),Z4877,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u104 Z1965 104),Z5508,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2952 121),(R Z6534 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4288 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u121 Z1277 121),(R Z5146 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z5713 u42 42) u117 117),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R Z3259 u125 125),Z6815,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4562 u42 42),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1588,(R Z5269 u42 42),Z1588,Z1588⟩,⟨(R u107 Z2444 107),Z5845,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3472,(R Z6998 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3775,Z7519,(R u65 Z70 65)⟩,⟨Z877,Z4777,Z877,Z877⟩,⟨(R u107 Z1799 107),(R (R Z5408 u90 90) u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2692 u56 56),Z6298,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),Z4042,(R Z7745 u28 28),(R u71 Z327 71)⟩,⟨Z1114,(R Z5058 u84 84),Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R Z5616 u42 42),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R Z6638 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u107 Z526 107),Z4347,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1373,(R Z5176 u84 84),Z1373,Z1373⟩,⟨Z2313,Z5742,Z2313,Z2313⟩,⟨Z3319,(R (R Z6846 u28 28) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z713 7),(R Z4586 u42 42),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1637,Z5296,Z1637,Z1637⟩,⟨Z2490,Z5958,Z2490,Z2490⟩,⟨Z3527,(R Z7097 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z164,Z3823,(R Z7584 u108 108),Z164⟩,⟨Z926,(R Z4797 u90 90),Z926,Z926⟩,⟨Z1848,Z5453,Z1848,Z1848⟩,⟨Z2836,Z6378,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z363 71),(R Z4167 u84 84),(R (R Z7792 u108 108) u116 116),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5078 u42 42) u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5653 u42 42),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6727 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z561,Z4464,Z561,Z561⟩,⟨Z1426,(R Z5202 u90 90),Z1426,Z1426⟩,⟨(R u62 Z2356 62),(R Z5772 u42 42),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3359,(R Z6883 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z749 71),Z4652,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),(R (R Z5323 u90 90) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u117 117),Z6026,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3575,(R Z7172 u116 116),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40275 ok40275)
