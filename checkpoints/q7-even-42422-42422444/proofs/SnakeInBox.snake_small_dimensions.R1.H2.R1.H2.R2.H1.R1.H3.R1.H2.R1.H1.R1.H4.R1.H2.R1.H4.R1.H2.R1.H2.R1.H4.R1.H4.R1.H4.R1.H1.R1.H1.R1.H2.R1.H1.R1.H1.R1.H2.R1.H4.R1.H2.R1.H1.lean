import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s36131 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 765696604417376282) (lf 57349)) (node (lf 15235080355) (lf 954868679756480536) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 7896107278036934131756) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 126458065109076) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 900799099506311300) (lf 112159514787864) (lf 107764488273988) (lf 900799099506311300)) (node (lf 7449485359) (lf 6862963500321660567580) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 8265060179407863906358) (lf 1695823) (lf 1695823)) (node (lf 17248952497) (lf 630578719991365640) (lf 17248952497) (lf 17248952497))) (node (node (lf 1812111379) (lf 102263910383674) (lf 1812111379) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 9150593952646429409308) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631495) (lf 1026922976736215098) (lf 122609976631495) (lf 122609976631495)) (node (lf 17248952545) (lf 909801897425715208) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537361555) (lf 15435874315) (lf 10537361555) (lf 10537361555)) (node (lf 864796144030826654) (lf 112157300195368) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826911) (lf 8265105225299742343240) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 828744804740546580) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335429) (lf 3359083) (lf 882806693175001126) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 13422362648) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 40136939708425) (lf 7896161321232462676012) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549855944) (lf 131955757547606) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 81000834017446539126980612) (lf 1116978478555529244) (lf 1071961172301512766) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 7896026204447548293148) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 9150548930943806783542) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 7231799291609604079624) (lf 2023603) (lf 2023603))) (node (node (lf 10182728842672787832836) (lf 1008916276754251848) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651925142) (lf 918828887084204072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603545) (lf 8412634137495366893632) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260681) (lf 8191020978444014092300) (lf 3260681) (lf 3260681))) (node (node (lf 14832345243) (lf 918820090991050776) (lf 14832345243) (lf 14832345243)) (node (lf 1153027620231119024) (lf 1035951066443415592) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1585320401457348696) (lf 7896161338824648720460) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277119) (lf 792714904183635988) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 3359091) (lf 91265371340838) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 1117010363385823256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175202411205714526218) (lf 8486529189186280128556) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7315693613) (lf 126459138850916) (lf 7315693613) (lf 7315693613))) (node (node (lf 647199) (lf 900814492534374444) (lf 647199) (lf 647199)) (node (lf 132504104607919) (lf 8412580074508629049372) (lf 132504104607919) (lf 132504104607919)) (node (lf 1745107) (lf 131953610063926) (lf 1745107) (lf 1745107)) (node (lf 16712130775) (lf 828755799051681800) (lf 16712130775) (lf 16712130775))) (node (node (lf 47832447000599) (lf 1035944471588290644) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276715) (lf 1080963973643681832) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426767385) (lf 8486511185782886891584) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326229) (lf 828753600296828940) (lf 3326229) (lf 3326229))) (node (node (lf 1302679) (lf 131948911853592) (lf 1302679) (lf 1302679)) (node (lf 1613893) (lf 16643981352) (lf 1613893) (lf 1613893)) (node (lf 1035953273856082082) (lf 8486529206778466173004) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227975) (lf 828753600967917590) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 3441021) (lf 882802289357127728) (lf 319495)) (node (lf 90673421238059478307651596) (lf 1117024657037197336) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947140) (lf 8264979114614571089974) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192058031) (lf 666609718919331852) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7600842271574581133446) (lf 954863185889493046) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550856883) (lf 8486421093999130017820) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400518164) (lf 112162668904506) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007675) (lf 7231979435594699227144) (lf 1007675) (lf 1007675))) (node (node (lf 13745439023113) (lf 14362402902) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211759) (lf 1008911876090232872) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321749) (lf 7896125307828606435400) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 909828289194442764) (lf 3490077) (lf 3490077))) (node (node (lf 105563720745104) (lf 954863182198259736) (lf 105563720745104) (lf 105563720745104)) (node (lf 125908377215173) (lf 837764095804915756) (lf 125908377215173) (lf 125908377215173)) (node (lf 65427854647335) (lf 8855401042256591503444) (lf 65427854647335) (lf 65427854647335)) (node (lf 3260753) (lf 7305793441184017317910) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548869) (lf 3490145) (lf 855785094605422618) (lf 548869)) (node (lf 1876131) (lf 1035933474257109016) (lf 1876131) (lf 1876131)) (node (lf 118211393167559) (lf 8855337969871575646252) (lf 118211393167559) (lf 118211393167559)) (node (lf 16711999717) (lf 131955623329876) (lf 16711999717) (lf 16711999717))) (node (node (lf 106507) (lf 123154631229464) (lf 111063023091786) (lf 106507)) (node (lf 4228243495) (lf 7822194192156302082076) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 112162400469046) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 6493920521460625080328) (lf 1007735) (lf 1007735))) (node (node (lf 10403094675) (lf 12483387450) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 125354795368476) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976533143) (lf 12483117114) (lf 122609976533143) (lf 122609976533143)) (node (lf 3187075) (lf 5534689831825006821388) (lf 3187075) (lf 3187075))) (node (node (lf 12550660251) (lf 1117024658043895920) (lf 12550660251) (lf 12550660251)) (node (lf 175926223028284) (lf 1008922871206674472) (lf 175926223028284) (lf 175926223028284)) (node (lf 12913153249393488019486) (lf 117661166649416) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178801) (lf 8781325800401094754324) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335431) (lf 3506539) (lf 101166210547750) (lf 1335431)) (node (lf 1035923583015338118) (lf 1080976068271767576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852101) (lf 8855392013067104190508) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176133265261609034) (lf 8855464099248444571744) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112711552835717) (lf 102258474024971) (lf 909834882774548548) (lf 112711552835717)) (node (lf 35737416622121) (lf 100066027552796) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192781) (lf 1008906379203444790) (lf 62128917192781) (lf 62128917192781)) (node (lf 135255098540210) (lf 8191029983444245594120) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10537312403) (lf 13422362635) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 94565113888808) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882121) (lf 7896161332227578953792) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 828744804203675660) (lf 3195149) (lf 3195149))) (node (node (lf 10537312397) (lf 1026906483658555416) (lf 10537312397) (lf 10537312397)) (node (lf 5033746499) (lf 15033172008) (lf 5033746499) (lf 5033746499)) (node (lf 17248821471) (lf 8855392030659290234956) (lf 17248821471) (lf 17248821471)) (node (lf 3408193) (lf 855765298966937620) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 101166478983210) (lf 10000343173)) (node (lf 102816082649251) (lf 123152416636952) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893214411) (lf 125355869110316) (lf 13893214411) (lf 13893214411)) (node (lf 16175177901) (lf 9150666049822886068324) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302673) (lf 963864887317676076) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 9150449837458353291292) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134467) (lf 8486367067296275890234) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 7010555456314998652936) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517438318590189256710) (lf 1117009264881107028) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104466155454634) (lf 900822184887795752) (lf 104466155454634) (lf 104466155454634)) (node (lf 14967087307) (lf 8486529200181396406336) (lf 14967087307) (lf 14967087307)) (node (lf 3277079) (lf 6494019602851450667020) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 900814488306286616) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 7527091331768779194412) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603345245797105732) (lf 125358016593996) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3408201) (lf 828755799991205910) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1368199) (lf 3383707) (lf 909823887658270768) (lf 1368199)) (node (lf 130304007577771) (lf 819740897712603164) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 8265006136212335362102) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957436039342) (lf 101166881873968) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 5435957261) (lf 1026920779927552054) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 8265096193911231774748) (lf 12550824083) (lf 12550824083)) (node (lf 120960574963860) (lf 954865382698156090) (lf 120960574963860) (lf 120960574963860)) (node (lf 958557) (lf 8191210127429340741640) (lf 958557) (lf 958557))) (node (node (lf 1261056275853262868) (lf 1117015861950873696) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11732412989545260630046) (lf 1116998268757737512) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241820701) (lf 918844282260521032) (lf 6241820701) (lf 6241820701)) (node (lf 3227943) (lf 7453340366678639755276) (lf 3227943) (lf 3227943))) (node (node (lf 123158188507280) (lf 1116992771199516696) (lf 123158188507280) (lf 123158188507280)) (node (lf 125907840311429) (lf 7379562415175108132908) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911075) (lf 8486511196778003169364) (lf 16040911075) (lf 16040911075)) (node (lf 3473749) (lf 891795194960723990) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 7453340374375221149722) (lf 548875)) (node (lf 125355869618308) (lf 954873077803057176) (lf 125355869618308) (lf 125355869618308)) (node (lf 7896134315035445444742) (lf 7896125292435443646508) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711999689) (lf 123159664394326) (lf 16711999689) (lf 16711999689))) (node (node (lf 1155211) (lf 136348502523928) (lf 122058139484248) (lf 1155211)) (node (lf 11879702695) (lf 8486276978811053899804) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 8486457137089800208438) (lf 6375989319) (lf 6375989319)) (node (lf 1007715) (lf 7305577260705321746440) (lf 1007715) (lf 1007715))) (node (node (lf 12013723795) (lf 1026926277485690944) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 1116978477548781596) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917328870719638) (lf 7896107289032050409536) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3449251) (lf 6493920523659648335884) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 16643981319) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575609) (lf 1080980466318344232) (lf 12953575609) (lf 12953575609)) (node (lf 123710025162959) (lf 125357748158536) (lf 123710025162959) (lf 123710025162959)) (node (lf 3408183) (lf 828753600833699860) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597579) (lf 3285391) (lf 855775194571587622) (lf 1597579)) (node (lf 26940786663433) (lf 1026937269984591896) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101460473106039095364) (lf 8412679162496524402732) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7584194667) (lf 9150621011627589025888) (lf 7584194667) (lf 7584194667))) (node (node (lf 7527046280383705464964) (lf 131950455947304) (lf 8781560015069509140550) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 837755299711893532) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901283135817486237712) (lf 8486529194683838267446) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023543) (lf 6494001586253917896712) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 1026932874555457612) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261814) (lf 900819985864507432) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769429) (lf 8855392024062220468288) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 675616915825278988) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 10469212184) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 15301640232) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 8486466156383682871372) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 891794095985967124) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1155205) (lf 3473785) (lf 855785096081817648) (lf 1155205)) (node (lf 837764100167843978) (lf 125351439925272) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1679437) (lf 1080958476085968940) (lf 1679437) (lf 1679437)) (node (lf 1080994217999302828) (lf 15435907174) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1433739) (lf 1080958477629521964) (lf 1433739) (lf 1433739)) (node (lf 1080969475564880016) (lf 7896107269240841109532) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1744981) (lf 105565599039546) (lf 1744981) (lf 1744981)) (node (lf 206716307161204) (lf 855785093397463048) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 100615985488019) (lf 1008923973335646294) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575931) (lf 1035930175722176552) (lf 4362575931) (lf 4362575931)) (node (lf 14966939803) (lf 125357211287616) (lf 14966939803) (lf 14966939803)) (node (lf 3522841) (lf 7305676342096147333132) (lf 3522841) (lf 3522841))) (node (node (lf 14966841503) (lf 1008900880973791256) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342723) (lf 819749697295401004) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789637) (lf 1117004865827848268) (lf 15369789637) (lf 15369789637)) (node (lf 3293515) (lf 855785094336987158) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40133852209157) (lf 9060024344) (lf 909831590682116158) (lf 40133852209157)) (node (lf 11879686285) (lf 918820090991149084) (lf 11879686285) (lf 11879686285)) (node (lf 121509793800333) (lf 7822320307239519846454) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856716849) (lf 104465953628222) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731940489) (lf 1080963975187660854) (lf 9731940489) (lf 9731940489)) (node (lf 1515669) (lf 9150539909450900865052) (lf 1515669) (lf 1515669)) (node (lf 1761367) (lf 8855401027962940342330) (lf 1761367) (lf 1761367)) (node (lf 14020074998952721350716) (lf 882780299124572168) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1269787) (lf 125351439925259) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 963880277192015912) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810637) (lf 7896161336625625464904) (lf 1810637) (lf 1810637)) (node (lf 3375401) (lf 891789697939456012) (lf 3375401) (lf 3375401))) (node (node (lf 3422871587) (lf 954865381221548056) (lf 3422871587) (lf 3422871587)) (node (lf 8412634141899923931268) (lf 8265006130714777223212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 123159530176596) (lf 16040911047) (lf 16040911047)) (node (lf 3178841) (lf 82469278318614) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 8781415882289246978086) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 1035937872303685656) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 918828889097732140) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081609) (lf 8855473100950141190230) (lf 16712081609) (lf 16712081609))) (node (node (lf 1155085) (lf 819740903148535836) (lf 882809985938522174) (lf 1155085)) (node (lf 12819226795) (lf 94568469331996) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 116560447045686) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 6124994647185017716744) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 12886040640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 136349911810076) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798001593970114710) (lf 9150485886046581620800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3383707) (lf 7305577262904345001996) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663780156267462668) (lf 774704900767711256) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526449) (lf 1080981565829988392) (lf 12953526449) (lf 12953526449)) (node (lf 1008928926440472734) (lf 13422641224) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391803) (lf 765693306419363860) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 891803991053746214) (lf 7158066364012550996100)) (node (lf 162730942472200) (lf 14227767320) (lf 162730942472200) (lf 162730942472200)) (node (lf 13490512009) (lf 1008900881645305900) (lf 13490512009) (lf 13490512009)) (node (lf 7584194661) (lf 15033253984) (lf 7584194661) (lf 7584194661))) (node (node (lf 647185) (lf 819749699241558060) (lf 122052099637328) (lf 647185)) (node (lf 91882494649641645491191824) (lf 7527136358968959959068) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839167571) (lf 8855473083357955145782) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 7305658325498614562824) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 963886877550231636) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 1008906378532012072) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865689) (lf 8486466149786613104704) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326223) (lf 7231817308207136849932) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 109955994943512) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 136347495776296) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 8486511192379956658252) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 1071938082557329428) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1613957) (lf 3219847) (lf 101166881636400) (lf 1613957)) (node (lf 26941055131661) (lf 15435874328) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140421) (lf 131952938975276) (lf 51132727140421) (lf 51132727140421)) (node (lf 110620845065368920025317422) (lf 16643981418) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695879) (lf 837769595577647158) (lf 1695879) (lf 1695879)) (node (lf 1499315) (lf 8855337961075482624028) (lf 1499315) (lf 1499315)) (node (lf 102762974726248130400632900) (lf 7822338323837052616762) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130745) (lf 101164197216264) (lf 16712130745) (lf 16712130745))) (node (node (lf 963857191810515078) (lf 117656804737110) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575901) (lf 12482723880) (lf 4362575901) (lf 4362575901)) (node (lf 122060556288154) (lf 9150666030031676768320) (lf 122060556288154) (lf 122060556288154)) (node (lf 3293467) (lf 7231916387398939181068) (lf 3293467) (lf 3293467))) (node (node (lf 12953297041) (lf 1116987273641295896) (lf 12953297041) (lf 12953297041)) (node (lf 125908377182403) (lf 7084387488397454164012) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676933) (lf 136353133035596) (lf 15906676933) (lf 15906676933)) (node (lf 3490125) (lf 999900282413105174) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79791760533807327459983364) (lf 100059182202891) (lf 1071961177267748926) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 85769020833820) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 9150485880549023481910) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194349) (lf 6493884492663606050824) (lf 16175194349) (lf 16175194349))) (node (node (lf 11879456905) (lf 12214951990) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 9150548916650155622428) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470535) (lf 1008908578226700346) (lf 52232641470535) (lf 52232641470535)) (node (lf 17181802716) (lf 891787498379329544) (lf 17181802716) (lf 17181802716))) (node (node (lf 87421711769747) (lf 15301640203) (lf 87421711769747) (lf 87421711769747)) (node (lf 7084410014100092207262) (lf 13422362664) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101304989) (lf 954873079279550536) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 1071933684510818316) (lf 3195179) (lf 3195179))) (node (node (lf 1466531) (lf 102261695397912) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 8855301941074556616748) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 9150611997831264501844) (lf 15503777959) (lf 15503777959)) (node (lf 3162463) (lf 7305658335394219212826) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 90117) (lf 3342687) (lf 765696604954247194) (lf 90117)) (node (lf 12013887651) (lf 963875879145439256) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 8265042159511796252716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805189808295) (lf 1080980466318524500) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 900799099506311300) (lf 116557561364504) (lf 108863999836230) (lf 900799099506311300)) (node (lf 3154468903) (lf 7084324429206577840156) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 8412634131997808754742) (lf 5436465227) (lf 5436465227)) (node (lf 1153054011731837104) (lf 630578720528236552) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1812127763) (lf 1080966172666970123) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503480342) (lf 123155772080156) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122609976631447) (lf 8855464078357723643962) (lf 122609976631447) (lf 122609976631447)) (node (lf 17248952513) (lf 74772696924168) (lf 17248952513) (lf 17248952513))) (node (node (lf 12550643867) (lf 131950724382826) (lf 12550643867) (lf 12550643867)) (node (lf 860289795624386718) (lf 1117004865827602472) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690001951) (lf 963880278534307912) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391789) (lf 7010438369321756573716) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597573) (lf 3391851) (lf 891813892429758502) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 954875276826345496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 8265096202707324796972) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355549839560) (lf 136353804124246) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 112710479126669) (lf 10470088732) (lf 891820483728162884) (lf 112710479126669)) (node (lf 8781505959783715651750) (lf 8264961085922410414108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434573) (lf 117659958689846) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859795) (lf 7305586267904576503816) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 109960491778120) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076626847213796245654) (lf 954857684640038952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 918839884214009920) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293449) (lf 8781316788803793485836) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 954848888546885656) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 123152416636968) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 8412670172889455689804) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309887) (lf 855785094202769428) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 999890383050309670) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 14362001432) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291179273090748661770) (lf 1026915280154820652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315497005) (lf 1080989262411546724) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723245044590002182) (lf 900814488306286603) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 8486367050803601473564) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 136351656640566) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 7231889363602151653384) (lf 16712130743) (lf 16712130743))) (node (node (lf 30238650327059) (lf 116555346771979) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015911276699) (lf 1116992771199516712) (lf 105015911276699) (lf 105015911276699)) (node (lf 103971162662587912732344344) (lf 8855446067257749012544) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3162391) (lf 7231871351402665394188) (lf 3162391) (lf 3162391))) (node (node (lf 1564831) (lf 327704) (lf 1564831) (lf 1564831)) (node (lf 46734412161093) (lf 6863008545114027376684) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1026932872340865100) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 7010510428015306260502) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 3473789) (lf 882802289893998640) (lf 581639)) (node (lf 11068532865973856059404) (lf 16107044888) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114947084) (lf 9150422830154240180278) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957436235982) (lf 792714906532446228) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1187857) (lf 963870384875814966) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 918820093004709916) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 8265096210403906191418) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007725) (lf 7305766411889671651336) (lf 1007725) (lf 1007725))) (node (node (lf 48929945346069) (lf 14362001419) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356211743) (lf 1026926274868150312) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321741) (lf 8265060189303468556360) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 101164465651724) (lf 3522845) (lf 3522845))) (node (node (lf 123155906789520) (lf 963870381587218456) (lf 123155906789520) (lf 123155906789520)) (node (lf 117111478853765) (lf 8855274919476792344620) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400242012121219142) (lf 9150548947436481200212) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342673) (lf 7453367393773962166294) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 909828290133966874) (lf 155655)) (node (lf 1417349) (lf 1080969471201902616) (lf 1417349) (lf 1417349)) (node (lf 127008023060679) (lf 9150485875051465343020) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504023753) (lf 136353669906516) (lf 15504023753) (lf 15504023753))) (node (node (lf 221195) (lf 125353386082328) (lf 111063023157322) (lf 221195)) (node (lf 7449468967) (lf 7895981168451274506268) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 7896161326730020814902) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 828743704423596040) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 900825483422728203) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 8855473069064303984668) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068439) (lf 131953878499386) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195139) (lf 5682263784414951669772) (lf 3195139) (lf 3195139))) (node (node (lf 12550627475) (lf 16107233392) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028272) (lf 1026937269984591912) (lf 175926223028272) (lf 175926223028272)) (node (lf 1576312102153994270) (lf 9150593976835685220424) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3244337) (lf 6272586620770541846548) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597575) (lf 3162479) (lf 999900283486847014) (lf 1597575)) (node (lf 1035927981061849222) (lf 13690830872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 9150539918246993887276) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261609002) (lf 125359358771296) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 112711552966797) (lf 105562444922920) (lf 107758045757508) (lf 112711552966797)) (node (lf 62125695688745) (lf 7084387479601361141788) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843418129) (lf 8855446061760190873654) (lf 62127843418129) (lf 62127843418129)) (node (lf 991349) (lf 6272586614173472079880) (lf 991349) (lf 991349))) (node (node (lf 117108525670547) (lf 13422911560) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622839) (lf 1080958476085461032) (lf 16711622839) (lf 16711622839)) (node (lf 48934106505241) (lf 8265096213702441074752) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244301) (lf 7231799293808627335180) (lf 3244301) (lf 3244301))) (node (node (lf 14832345237) (lf 1035913683047514136) (lf 14832345237) (lf 14832345237)) (node (lf 6644359235) (lf 1035953265466703912) (lf 6644359235) (lf 6644359235)) (node (lf 140752589668572) (lf 116561923440716) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440961) (lf 7453367392674450538516) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122437) (lf 3408249) (lf 1071957877793341482) (lf 1122437)) (node (lf 6862972516324592599178) (lf 1117015860944044056) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980291) (lf 1035922479409578028) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 131956697071716) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433745) (lf 94565113888775) (lf 1433745) (lf 1433745)) (node (lf 1080969475564880044) (lf 105563585773596) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430134419) (lf 864793390150582330) (lf 14430134419) (lf 14430134419)) (node (lf 1117028512710705334) (lf 7231916385199915925512) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 84023517546404981246148614) (lf 14228185172) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 104466155454618) (lf 954865381221548072) (lf 104466155454618) (lf 104466155454618)) (node (lf 14967087259) (lf 1026926275271098432) (lf 14967087259) (lf 14967087259)) (node (lf 3293463) (lf 828755799320117260) (lf 3293463) (lf 3293463))) (node (node (lf 14966579355) (lf 918828887084204056) (lf 14966579355) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 7822239236948668891180) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603345246266892356) (lf 8855473095452583051340) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3162443) (lf 765694405930991638) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1630343) (lf 9059893259) (lf 96762929479728) (lf 1630343)) (node (lf 11611234445) (lf 837755296490520604) (lf 11611234445) (lf 11611234445)) (node (lf 112713566560397) (lf 8855301946572114755638) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317645164718) (lf 101166881923120) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288473609) (lf 1035927978913873974) (lf 3288473609) (lf 3288473609)) (node (lf 1515699) (lf 8486457122796149047324) (lf 1515699) (lf 1515699)) (node (lf 117112082825364) (lf 8855392020763685584954) (lf 117112082825364) (lf 117112082825364)) (node (lf 893021) (lf 8781505937789120135176) (lf 893021) (lf 893021))) (node (node (lf 10330573011789929414664) (lf 15033491552) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691405495) (lf 12885426216) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241755165) (lf 8855355999663247949896) (lf 6241755165) (lf 6241755165)) (node (lf 3260711) (lf 855760900920426508) (lf 3260711) (lf 3260711))) (node (node (lf 123158188490896) (lf 12214255640) (lf 123158188490896) (lf 123158188490896)) (node (lf 125908377182341) (lf 7527136367765052981292) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007367) (lf 1008922871877861460) (lf 15504007367) (lf 15504007367)) (node (lf 3490133) (lf 891795195497594902) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 7453367395972985421850) (lf 286739)) (node (lf 1368103) (lf 963880277192015896) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 8265060173910305767468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712081637) (lf 1026938369899003990) (lf 16712081637) (lf 16712081637))) (node (node (lf 1269899) (lf 1105944) (lf 130854232637528) (lf 1269899)) (node (lf 12819243183) (lf 774704904928591900) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 954863183674900534) (lf 7449731143) (lf 7449731143)) (node (lf 1007699) (lf 666607517010395144) (lf 1007699) (lf 1007699))) (node (node (lf 14161207443) (lf 1080969471201902603) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841255) (lf 10469851164) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568553951382) (lf 8265042170506912530496) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3482023) (lf 828743704692031500) (lf 3482023) (lf 3482023))) (node (node (lf 33537050976269) (lf 16644104312) (lf 33537050976269) (lf 33537050976269)) (node (lf 141300197744825) (lf 1117009263874179112) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025162911) (lf 126457259802696) (lf 123710025162911) (lf 123710025162911)) (node (lf 3424567) (lf 747678907372978196) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3309935) (lf 8781505954281794551846) (lf 1335443)) (node (lf 162730942472230) (lf 1035944469373550616) (lf 162730942472230) (lf 162730942472230)) (node (lf 12101460473106039078920) (lf 8855401020266358947884) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7315742821) (lf 126458870415456) (lf 7315742821) (lf 7315742821))) (node (node (lf 7527046286980775231620) (lf 1105960) (lf 108857557385286) (lf 7527046286980775231620)) (node (lf 35737416572945) (lf 9150422815860589019164) (lf 35737416572945) (lf 35737416572945)) (node (lf 101553901350691461298487312) (lf 1026920777712959542) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147495) (lf 828753600028393480) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295474325) (lf 112157300195339) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 918834384642424872) (lf 1531963) (lf 1531963)) (node (lf 53332287332377) (lf 116561118134336) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244303) (lf 6125012663782550487052) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 94560953106456) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 126450951569448) (lf 15235326147) (lf 15235326147)) (node (lf 6778806339) (lf 9150548943038434689100) (lf 6778806339) (lf 6778806339)) (node (lf 3547567) (lf 909808493958610964) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 882806693846089776) (lf 13221601413)) (node (lf 837765199679471754) (lf 1080989262411497496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388921925) (lf 1116987273641803820) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 131956831289446) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 1080958477897957420) (lf 1695883) (lf 1695883)) (node (lf 1080969475564863632) (lf 8265042150715703230492) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 51132995625029) (lf 8265042167208377647162) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693419988264583256) (lf 882806691161735176) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 118209782145171) (lf 1026938371845161046) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124077) (lf 102261695397928) (lf 4094124077) (lf 4094124077)) (node (lf 14161633435) (lf 126456722931776) (lf 14161633435) (lf 14161633435)) (node (lf 3162395) (lf 7453250294686092181516) (lf 3162395) (lf 3162395))) (node (node (lf 12953313437) (lf 1026915279751708696) (lf 12953313437) (lf 12953313437)) (node (lf 117111478853827) (lf 8855256905078282829868) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906676933) (lf 13691076684) (lf 15906676933) (lf 15906676933)) (node (lf 3342667) (lf 891813891356016662) (lf 3342667) (lf 3342667)))) (node (node (node (lf 22541666230281) (lf 2684551179) (lf 104465953325118) (lf 22541666230281)) (node (lf 15906250925) (lf 954848888546983964) (lf 15906250925) (lf 15906250925)) (node (lf 130305886822541) (lf 7896107283534492270646) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662171728) (lf 5460866824533992112136) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1187981) (lf 1116992772206690358) (lf 1187981) (lf 1187981)) (node (lf 12349489300) (lf 116558702215196) (lf 12349489300) (lf 12349489300)) (node (lf 52232775721031) (lf 117660227125306) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105581) (lf 882780299661443080) (lf 2105581) (lf 2105581))) (node (node (lf 85231410240267290920763402) (lf 125353654567012) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691372703) (lf 1026930672914726952) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810589) (lf 8265096218100487585864) (lf 1810589) (lf 1810589)) (node (lf 3408169) (lf 909804095912099852) (lf 3408169) (lf 3408169))) (node (node (lf 6644097059) (lf 1008908577555300376) (lf 6644097059) (lf 6644097059)) (node (lf 8412670170696942895236) (lf 8412580083304722071596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 8486529211176512684116) (lf 16040911015) (lf 16040911015)) (node (lf 3227993) (lf 999881586957221910) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 828759099599880230) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 109958276907032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 8855355984270085161004) (lf 1646665) (lf 1646665)) (node (lf 136355549855972) (lf 126458199326806) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 42334217805837) (lf 819740903416971292) (lf 882809986475393086) (lf 42334217805837)) (node (lf 16040452267) (lf 6863008536317934354460) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 8265105215404137693238) (lf 16040714443) (lf 16040714443)) (node (lf 111830139851395718072385586) (lf 6493929528659879837704) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 918844280247222283) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 819749693805658152) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 109964048269376) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178761) (lf 7453151215494289850380) (lf 3178761) (lf 3178761))) (node (node (lf 10478164998020038557708) (lf 819740897712504856) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 141300197695665) (lf 1117010363385823272) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 9150666034429723279432) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 828759098391920660) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 3441009) (lf 891803991590617126) (lf 872488965)) (node (lf 1400875) (lf 1008923970718318616) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 8855446056262632734764) (lf 13490495625) (lf 13490495625)) (node (lf 7584194637) (lf 131956428636256) (lf 7584194637) (lf 7584194637))) (node (node (lf 253963) (lf 819749699509993516) (lf 253963) (lf 253963)) (node (lf 91882494649641645491159056) (lf 7822284264148849655836) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5704933443) (lf 126456051843126) (lf 5704933443) (lf 5704933443)) (node (lf 7986798647) (lf 747672310303211528) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238247673875) (lf 1008922873824018516) (lf 30238247673875) (lf 30238247673875)) (node (lf 94905178124558541550665770) (lf 1026920777309929512) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769417) (lf 8855401031261475225664) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178773) (lf 7305604284502109274124) (lf 3178773) (lf 3178773))) (node (node (lf 6375596055) (lf 112155286634520) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 868392) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 1008918473831350348) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 6125012669280108625942) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 3375485) (lf 1071957878195994672) (lf 1105927)) (node (lf 33538124898317) (lf 131948912394264) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928820162629) (lf 136350985551916) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503521126143666798638) (lf 136355548954736) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1433759) (lf 918834388602028086) (lf 1433759) (lf 1433759)) (node (lf 1532083) (lf 9150485866255372320796) (lf 1532083) (lf 1532083)) (node (lf 102762974726248130400632852) (lf 8265060181606887161914) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249018041) (lf 101164197281800) (lf 17249018041) (lf 17249018041))) (node (node (lf 963870385950048390) (lf 117657073172566) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094009373) (lf 900825483422728232) (lf 4094009373) (lf 4094009373)) (node (lf 120960373571738) (lf 131954281152576) (lf 120960373571738) (lf 120960373571738)) (node (lf 3375389) (lf 7305703363693911605260) (lf 3375389) (lf 3375389))) (node (node (lf 15100780689) (lf 11543085080) (lf 15100780689) (lf 15100780689)) (node (lf 117111747322053) (lf 7379535393577343860780) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 8265105231896812109908) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 1071957876451164182) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760605864921497911300) (lf 105557411430411) (lf 891820490707484740) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 1116978477548240924) (lf 3288719403) (lf 3288719403)) (node (lf 1062970472097464460) (lf 109963377180726) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17248952559) (lf 7231754255613330292744) (lf 17248952559) (lf 17248952559))) (node (node (lf 1450129) (lf 900822189384204346) (lf 1450129) (lf 1450129)) (node (lf 11437260579116744491030) (lf 117658213859356) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232641372183) (lf 8855446063959214129210) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018097) (lf 891787498916200456) (lf 17249018097) (lf 17249018097))) (node (node (lf 102815008792731) (lf 15301959780) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299327662) (lf 954875276826345512) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832804045) (lf 8855392028460266979400) (lf 14832804045) (lf 14832804045)) (node (lf 3260715) (lf 6124994653782087483412) (lf 3260715) (lf 3260715))) (node (node (lf 1859747) (lf 12482723864) (lf 1859747) (lf 1859747)) (node (lf 56630687899719) (lf 9150449846254446313516) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 125358553464916) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211615) (lf 828755800259641370) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 8191120065332397817882) (lf 155653)) (node (lf 15235113123) (lf 1008911876090232856) (lf 15235113123) (lf 15235113123)) (node (lf 118210990497987) (lf 8412616112101741101100) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870067985174806694) (lf 14227947604) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 109960827576452) (lf 117656804573208) (lf 108863999901766) (lf 109960827576452)) (node (lf 4228243499) (lf 7379472334386467536924) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 8486421108292781178934) (lf 5436465223) (lf 5436465223)) (node (lf 974965) (lf 5534689829625983565832) (lf 974965) (lf 974965))) (node (node (lf 5570224147) (lf 12483354682) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957927) (lf 8486529180390187106332) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 125356808634426) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248821441) (lf 999873890375893000) (lf 17248821441) (lf 17248821441))) (node (node (lf 102815008776339) (lf 868363) (lf 102815008776339) (lf 102815008776339)) (node (lf 1581121) (lf 13690830888) (lf 1581121) (lf 1581121)) (node (lf 1576312652513853518) (lf 8855401035659521736776) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3457325) (lf 7453160227091591118868) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1138823) (lf 3441003) (lf 909828290939273254) (lf 1138823)) (node (lf 127005875298467) (lf 963882476215304216) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453641) (lf 8412670155297269645356) (lf 44535120453641) (lf 44535120453641)) (node (lf 59930564976683) (lf 8486529217773582450784) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 112711552868493) (lf 10469212171) (lf 891820484265033796) (lf 112711552868493)) (node (lf 1450033) (lf 8412535038512355262492) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 8412724203990356328502) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 675614716265152520) (lf 1859763) (lf 1859763))) (node (node (lf 10182981044251920580612) (lf 1117002667811340360) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651826838) (lf 963864884028997672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 9150503900445091135552) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326217) (lf 5682272791614206427148) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230805) (lf 963856087935844376) (lf 121506572230805) (lf 121506572230805)) (node (lf 4765294659) (lf 1080987063388209192) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401323098192) (lf 8486457149184428113996) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3350935) (lf 101165002588180) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3473779) (lf 828759099868315690) (lf 4630683653)) (node (lf 102816082665643) (lf 1026943867054456856) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175328513094859710474) (lf 8855464070661142249516) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16175177957) (lf 1117018059967381604) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187979) (lf 900814492802809900) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 864776897476165660) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916691) (lf 7379562422871689527354) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 765686709349597192) (lf 16577781975) (lf 16577781975))) (node (node (lf 47832447049751) (lf 116557561544788) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911211163) (lf 12214255656) (lf 105015911211163) (lf 105015911211163)) (node (lf 103972048137830297584074776) (lf 9150593972437638709312) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3211543) (lf 7453232280287582666764) (lf 3211543) (lf 3211543))) (node (node (lf 1826975) (lf 819749693805658136) (lf 1826975) (lf 1826975)) (node (lf 55530505183301) (lf 7084369473998944649260) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134604257418382426180) (lf 8855464088253328293964) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3293511) (lf 747680007421476886) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 3506557) (lf 891809488611885104) (lf 1122439)) (node (lf 11068532865974057410572) (lf 16643981336) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 100344827939107644646129676) (lf 7379562420672666271798) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131957436235950) (lf 792716006044074006) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1140957193) (lf 1008906381149601846) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 8855355975473992138780) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 8412670162993851039802) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007709) (lf 855758701360300040) (lf 1007709) (lf 1007709))) (node (node (lf 48929945346057) (lf 14362435670) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576148527) (lf 1035933474257109032) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321693) (lf 8412634141893413404744) (lf 6510321693) (lf 6510321693)) (node (lf 3162407) (lf 101164465717260) (lf 3162407) (lf 3162407))) (node (node (lf 123158188507292) (lf 1026920777309929496) (lf 123158188507292) (lf 123158188507292)) (node (lf 125908377247941) (lf 9150422824656682041388) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012121219110) (lf 117661971955796) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391829) (lf 882787995705966614) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155659) (lf 3539297) (lf 101165405175834) (lf 155659)) (node (lf 1876141) (lf 12885426200) (lf 1876141) (lf 1876141)) (node (lf 127008023044291) (lf 109962706092076) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712081639) (lf 8412724221582542372950) (lf 16712081639) (lf 16712081639))) (node (node (lf 352267) (lf 126452897726488) (lf 12348751952) (lf 352267)) (node (lf 7449600047) (lf 8264916049926136627228) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 8265096208204882935862) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 7010429355525432049672) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 900825487919087680) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 126454307012636) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 136351925076026) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 6124985642184786214924) (lf 3318163) (lf 3318163))) (node (node (lf 6862900449933387776138) (lf 16107044875) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223011888) (lf 1035944469373550632) (lf 175926223011888) (lf 175926223011888)) (node (lf 15101321431) (lf 123158724870216) (lf 15101321431) (lf 15101321431)) (node (lf 3309873) (lf 7453178241490100633620) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3244399) (lf 1071957877524906022) (lf 1204363)) (node (lf 1035927981531652230) (lf 963886874261880856) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166948361) (lf 116559775957036) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288167125515646877738) (lf 1035951066711900256) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 6346382602072256233604) (lf 117656804573224) (lf 1071964470836330564) (lf 6346382602072256233604)) (node (lf 35737416605737) (lf 7379535384781250838556) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192777) (lf 9150593966940080570422) (lf 62128917192777) (lf 62128917192777)) (node (lf 958565) (lf 7010456377123196321800) (lf 958565) (lf 958565))) (node (node (lf 14295408787) (lf 954875280517398604) (lf 14295408787) (lf 14295408787)) (node (lf 136902151184567) (lf 1116987273641295912) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882073) (lf 8412670166292385923136) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326221) (lf 7453160222693544607756) (lf 3326221) (lf 3326221))) (node (node (lf 14832345229) (lf 1080949679992307736) (lf 14832345229) (lf 14832345229)) (node (lf 13356277955) (lf 125351439925288) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 8265105227498765598796) (lf 1859683) (lf 1859683)) (node (lf 3473729) (lf 882786896194338836) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 882798990822244394) (lf 13221568645)) (node (lf 783720904639398026) (lf 15033171992) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198019) (lf 8855473077860397006892) (lf 13893198019) (lf 13893198019)) (node (lf 15906676909) (lf 136354743648356) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695889) (lf 94565113888779) (lf 1695889) (lf 1695889)) (node (lf 1080961229026328720) (lf 7527172387765978988572) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728707) (lf 8855301948771138011194) (lf 1728707) (lf 1728707)) (node (lf 2039929) (lf 792708306576998408) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279848181766) (lf 14227767307) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 104466155389082) (lf 1008908577555300392) (lf 104466155389082) (lf 104466155389082)) (node (lf 14967005387) (lf 8855464081656258527296) (lf 14967005387) (lf 14967005387)) (node (lf 3326231) (lf 7010528436916257636364) (lf 3326231) (lf 3326231))) (node (node (lf 12819095703) (lf 954857684640038936) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 8412535047308448284716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789637) (lf 126457528238156) (lf 15369789637) (lf 15369789637)) (node (lf 3195211) (lf 828759098526138390) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 9060024331) (lf 882809992917844030) (lf 1122313)) (node (lf 15906218155) (lf 864776894657396764) (lf 15906218155) (lf 15906218155)) (node (lf 121509793849485) (lf 105565330604086) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407076245678) (lf 855780694075883568) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957257) (lf 1035927979182309430) (lf 5435957257) (lf 5435957257)) (node (lf 12416606357) (lf 954848890023739420) (lf 12416606357) (lf 12416606357)) (node (lf 990909030104334484) (lf 9150539925943575281722) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 892989) (lf 7305793433487435923464) (lf 892989) (lf 892989))) (node (node (lf 1261056275853262856) (lf 15033171979) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 106115691405487) (lf 918844280247222312) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843421) (lf 9150503904843137646664) (lf 1843421) (lf 1843421)) (node (lf 3309863) (lf 7453367388276404027404) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 900822184887795736) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 7822284272944942678060) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007335) (lf 8855446078252865290324) (lf 15504007335) (lf 15504007335)) (node (lf 3539285) (lf 909809593470238742) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 909811793030365210) (lf 548883)) (node (lf 30239321546787) (lf 1008916274136809496) (lf 30239321546787) (lf 30239321546787)) (node (lf 8486466154191170060422) (lf 8412634126500250615852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175112393) (lf 8855464093750886432854) (lf 16175112393) (lf 16175112393))) (node (node (lf 1400971) (lf 196619) (lf 1071978769453793374) (lf 1400971)) (node (lf 16040468655) (lf 8855211860285916020764) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 8855392018564662329398) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 666607517547266056) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 12886007872) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 9150666010240467468316) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108003719927611542) (lf 8412616123096857378880) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3514795) (lf 7010429357724455305228) (lf 3514795) (lf 3514795))) (node (node (lf 10478164998020038606868) (lf 16643981323) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575601) (lf 14227767336) (lf 12953575601) (lf 12953575601)) (node (lf 14967038159) (lf 1080973869248757832) (lf 14967038159) (lf 14967038159)) (node (lf 3522871) (lf 747678907909849108) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3342703) (lf 882796791798988838) (lf 1597587)) (node (lf 162730472685576) (lf 116555346771992) (lf 162730472685576) (lf 162730472685576)) (node (lf 13490512069) (lf 117659287601196) (lf 13490512069) (lf 13490512069)) (node (lf 7315742797) (lf 1080987063388291168) (lf 7315742797) (lf 7315742797))) (node (node (lf 139275) (lf 327691) (lf 999907975236288582) (lf 139275)) (node (lf 62126769446953) (lf 102265050841116) (lf 62126769446953) (lf 62126769446953)) (node (lf 101553901350691461298454544) (lf 125356540198966) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147479) (lf 7010510420318724866056) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408773) (lf 112159515033676) (lf 14295408773) (lf 14295408773)) (node (lf 33539064422427) (lf 954863182198259752) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426865737) (lf 8265105220901695832128) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 6272586616372495335436) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 102258474024984) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 15435874344) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 117661435084876) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 909808494495481876) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1220741) (lf 3539321) (lf 891813893100847152) (lf 1220741)) (node (lf 1417261) (lf 15301640216) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 11543593004) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 136354877866086) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302663) (lf 11543085067) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 8486403079600620503068) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 9150485882748046737466) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307144792) (lf 891813890416492552) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 118209782210711) (lf 1035945571099918422) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124061) (lf 1080966172666970152) (lf 4094124061) (lf 4094124061)) (node (lf 122060556353738) (lf 1116998268758081600) (lf 122060556353738) (lf 122060556353738)) (node (lf 3195163) (lf 765688908372852748) (lf 3195163) (lf 3195163))) (node (node (lf 15100797085) (lf 94565113888792) (lf 15100797085) (lf 15100797085)) (node (lf 117111747289283) (lf 9150404810258172526636) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941733) (lf 9150666036628746534988) (lf 1941733) (lf 1941733)) (node (lf 3375437) (lf 101165136740374) (lf 3375437) (lf 3375437)))) (node (node (node (lf 40134926082057) (lf 94560952975371) (lf 104465953390654) (lf 40134926082057)) (node (lf 15906218125) (lf 1008892084880736284) (lf 15906218125) (lf 15906218125)) (node (lf 1062970472097464516) (lf 8265042165009354391606) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657386792662171696) (lf 5682227753418909384712) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 11879456909) (lf 12214919222) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 8412679153700431380508) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 8412724206189379584058) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105565) (lf 8191237149027105013768) (lf 2105565) (lf 2105565))) (node (node (lf 10404098780955983101962) (lf 1080989263955099748) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015911309487) (lf 109958276907048) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305045) (lf 8412670170690432434248) (lf 15101305045) (lf 15101305045)) (node (lf 3457321) (lf 909804096448970764) (lf 3457321) (lf 3457321))) (node (node (lf 1368227) (lf 1026922976333217816) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 8486367059599694495788) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 1026937270387376212) (lf 16577781959) (lf 16577781959)) (node (lf 3277145) (lf 1071939182068957206) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 792724799788285990) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 1080973869248479256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 9150503889449974857772) (lf 44535120453701) (lf 44535120453701)) (node (lf 131956832239816) (lf 14362165334) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 80999653353768227677749252) (lf 1026906486276390940) (lf 891817185730150462) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 7379517370382741323804) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 8412679167994082541622) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 828744803935240200) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 954873077803057163) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 837764092583575592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 7896125303430559924288) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211529) (lf 666609716033650700) (lf 3211529) (lf 3211529))) (node (node (lf 10537361557) (lf 864776894657298456) (lf 10537361557) (lf 10537361557)) (node (lf 17248559289) (lf 14362001448) (lf 17248559289) (lf 17248559289)) (node (lf 53332690018385) (lf 131954818023496) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473723) (lf 7010555462912068419604) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 8191246172719034187814) (lf 1409359877)) (node (lf 58827831877675) (lf 117654858416152) (lf 58827831877675) (lf 58827831877675)) (node (lf 110514207752328) (lf 9150593961442522431532) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584194605) (lf 136354475212896) (lf 7584194605) (lf 7584194605))) (node (node (lf 647179) (lf 837764098019508268) (lf 647179) (lf 647179)) (node (lf 106114751783085) (lf 7896071240443822080028) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933395) (lf 12214681654) (lf 5704933395) (lf 5704933395)) (node (lf 7986667575) (lf 747672310840082440) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238650343447) (lf 1008922874092453972) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178124558541550665754) (lf 1035927976698888232) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287234073) (lf 117660629778496) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195157) (lf 7453178237092054122508) (lf 3195157) (lf 3195157))) (node (node (lf 6375858207) (lf 116553870016536) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 1117024657037197352) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 8855446073854818779212) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 828747003898052630) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 3391869) (lf 855780692129726512) (lf 73735)) (node (lf 11068532865974057410602) (lf 136347495776280) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 44535388872717) (lf 7084387493895012302902) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503521126143398363182) (lf 747672313188892680) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695903) (lf 918834388870463542) (lf 1695903) (lf 1695903)) (node (lf 1466531) (lf 109961632350236) (lf 1466531) (lf 1466531)) (node (lf 102762974708232082422267924) (lf 8412634134196832010298) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140754200477880) (lf 999900281473581064) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 963870386419851398) (lf 1080981567373705302) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564735) (lf 918839882200645672) (lf 1564735) (lf 1564735)) (node (lf 122059885199514) (lf 136352327729216) (lf 122059885199514) (lf 122059885199514)) (node (lf 3391773) (lf 7453277316283856453644) (lf 3391773) (lf 3391773))) (node (node (lf 15101075613) (lf 900819985864507416) (lf 15101075613) (lf 15101075613)) (node (lf 125907840344261) (lf 8412553061706957799468) (lf 125907840344261) (lf 125907840344261)) (node (lf 56631493189671) (lf 8412679184486756958292) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211601) (lf 855766397941694486) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605869320014209030) (lf 109960223064088) (lf 909834889216999492) (lf 79791760605869320014209030)) (node (lf 3288719399) (lf 10469310492) (lf 3288719399) (lf 3288719399)) (node (lf 8707854107422429315212) (lf 7822338321638029361206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194289) (lf 7305541231908302716936) (lf 16175194289) (lf 16175194289))) (node (node (lf 1204243) (lf 918836587893719098) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 8412724189696705167388) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 65426780905495) (lf 9150593969139103825978) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018081) (lf 8191246156226359771144) (lf 17249018081) (lf 17249018081))) (node (node (lf 10671595675) (lf 1080990363466727526) (lf 10671595675) (lf 10671595675)) (node (lf 864796144299327646) (lf 1008918473160097832) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14832803997) (lf 9150539933640156676168) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 6272568606372032331796) (lf 3309867) (lf 3309867))) (node (node (lf 11476983971) (lf 900825483422728216) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 105564659515436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 127008828350631) (lf 1035944469642133588) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244383) (lf 7010528444612839030810) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 828759098794573850) (lf 286725)) (node (lf 1417379) (lf 1026926274868150296) (lf 1417379) (lf 1417379)) (node (lf 127007083520195) (lf 900814490588217388) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175128805) (lf 9150666041026793046100) (lf 16175128805) (lf 16175128805))) (node (node (lf 1138699) (lf 123154362794008) (lf 999907981276201030) (lf 1138699)) (node (lf 7449468971) (lf 7527046286976412385308) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 9150503894947532996662) (lf 6376005711) (lf 6376005711)) (node (lf 958515) (lf 6124985639985762959368) (lf 958515) (lf 958515))) (node (node (lf 10134659219) (lf 12482723851) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 1026906484061798428) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068487) (lf 126456320278586) (lf 135804653068487) (lf 135804653068487)) (node (lf 1157561459784024256) (lf 1071931485487562760) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10671579283) (lf 1138794) (lf 10671579283) (lf 10671579283)) (node (lf 1441187619047702576) (lf 963886874261880872) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12913153249393488019486) (lf 9150548940839411433544) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522861) (lf 675621313871790100) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204359) (lf 3457387) (lf 101166210482214) (lf 1204359)) (node (lf 819750800901554310) (lf 1026932871938015256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 954857686116761644) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 1026943867457142880) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479093893) (lf 10470121500) (lf 909834882237677636) (lf 112710479093893)) (node (lf 26941189365801) (lf 9150404801462079504412) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843418185) (lf 8486511180285328752694) (lf 62127843418185) (lf 62127843418185)) (node (lf 1728691) (lf 675614716802023432) (lf 1728691) (lf 1728691))) (node (node (lf 10182981046451145187332) (lf 13422878792) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9076653868811560468630) (lf 1035922479140667432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348761) (lf 112163071557696) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178765) (lf 6272568601973985820684) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 1008892084880637976) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033730115) (lf 1117015860944044072) (lf 5033730115) (lf 5033730115)) (node (lf 15101321437) (lf 954875278302806092) (lf 15101321437) (lf 15101321437)) (node (lf 3375425) (lf 855765298430066708) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 891813892698193962) (lf 9463472261)) (node (lf 102815948431523) (lf 1035951066443415576) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175328513094792527882) (lf 9150611975841031946284) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177933) (lf 15301689444) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187975) (lf 954857688062918700) (lf 1187975) (lf 1187975)) (node (lf 132504104607889) (lf 8855301932278463594524) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761491) (lf 8412580091001303466042) (lf 1761491) (lf 1761491)) (node (lf 16577781943) (lf 828759097586614280) (lf 16577781943) (lf 16577781943))) (node (node (lf 84022336846697872777953286) (lf 1080980467862077524) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 102816351084699) (lf 864793387331960872) (lf 102816351084699) (lf 102816351084699)) (node (lf 103972048137830297449857048) (lf 123158187999296) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3227927) (lf 747674509863337996) (lf 3227927) (lf 3227927))) (node (node (lf 10671579287) (lf 864785690750451736) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 7379517379178834346028) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603345246266892386) (lf 9150611993433217990732) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3342663) (lf 8191102048734865047574) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 3539325) (lf 891809489148756016) (lf 1237127)) (node (lf 11879686315) (lf 774704900767809564) (lf 11879686315) (lf 11879686315)) (node (lf 100344827939109294114897932) (lf 7896071254737473241142) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080995317645164718) (lf 765696606900404250) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288473613) (lf 1008906381418037302) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 112160655638556) (lf 12550824099) (lf 12550824099)) (node (lf 120960574963908) (lf 8486457139288823463994) (lf 120960574963908) (lf 120960574963908)) (node (lf 1007677) (lf 855758701897170952) (lf 1007677) (lf 1007677))) (node (node (lf 48929945329673) (lf 1035951068658057312) (lf 48929945329673) (lf 48929945329673)) (node (lf 11732417495893667069982) (lf 1080969471201902632) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241820749) (lf 8486421118188385828936) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 1071957875780075532) (lf 3211559) (lf 3211559))) (node (node (lf 1008911880251736208) (lf 100062672109592) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 117111747289221) (lf 102266124582956) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400238163494748198) (lf 8412724220483030745172) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424597) (lf 882787996242837526) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 101165405241370) (lf 286731)) (node (lf 1876101) (lf 918844280247222296) (lf 1876101) (lf 1876101)) (node (lf 127008023109831) (lf 7822338316140471222316) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175128777) (lf 9150593984532266614870) (lf 16175128777) (lf 16175128777))) (node (node (lf 614411) (lf 126453166161944) (lf 122058139484240) (lf 614411)) (node (lf 11879702699) (lf 8412490002516081475612) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 8412670160794827784246) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 7231790284410349322248) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 963875882433953856) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 1080949679992946716) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951430) (lf 7822320312737077985344) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3350935) (lf 6272559594774731063308) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 16107266160) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 116555346772008) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321423) (lf 1026930673317609544) (lf 15101321423) (lf 15101321423)) (node (lf 3359031) (lf 6494001592850987663380) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3260783) (lf 7305766428382346068006) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1008922871206674456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 8265105209906579554348) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 8855473106447699329120) (lf 1941613) (lf 1941613))) (node (node (lf 7526974222789667537028) (lf 123154362794024) (lf 1071964470836396100) (lf 7526974222789667537028)) (node (lf 62125695672361) (lf 8412553052910864777244) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553310987325458780586000) (lf 123157516910646) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958549) (lf 7453178234893030866952) (lf 958549) (lf 958549))) (node (node (lf 10537312389) (lf 1008918476045942860) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 11543085096) (lf 16711688377) (lf 16711688377)) (node (lf 53332287332425) (lf 954868681233039424) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162383) (lf 675616915288408076) (lf 3162383) (lf 3162383))) (node (node (lf 990878240020267148) (lf 1116978477548142616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624713411) (lf 1080989262411497512) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 8412679180088710447180) (lf 6913040483) (lf 6913040483)) (node (lf 3506497) (lf 891794095449096212) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 882798991359115306) (lf 10000375941)) (node (lf 837765199746654346) (lf 1035953265466703896) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 927853687049044106) (lf 126455380754476) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906480301) (lf 1080990361923174502) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302667) (lf 94567328989228) (lf 1302667) (lf 1302667)) (node (lf 8855301943827497320592) (lf 7822320292945868685340) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728659) (lf 9150449853951027707962) (lf 1728659) (lf 1728659)) (node (lf 1693419988264583256) (lf 792708307113869320) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 84023517546408279781031942) (lf 14228217940) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102816283967642) (lf 1026922976333217832) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967005339) (lf 9150611986836148224064) (lf 14967005339) (lf 14967005339)) (node (lf 3490073) (lf 7231889365801174908940) (lf 3490073) (lf 3490073))) (node (node (lf 14966579351) (lf 963864884028997656) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115943860034904068) (lf 8486322023603420708908) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1876195) (lf 1080976068272013388) (lf 1876195) (lf 1876195)) (node (lf 3244363) (lf 792716003695263766) (lf 3244363) (lf 3244363)))) (node (node (node (lf 22541666164741) (lf 1105931) (lf 891817192172601406) (lf 22541666164741)) (node (lf 130303739125901) (lf 900805692213231644) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 7527172402059630149686) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 1071953476190060592) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 100064887128118) (lf 5436219409) (lf 5436219409)) (node (lf 1466517) (lf 8855392004271011168284) (lf 1466517) (lf 1466517)) (node (lf 120960574849172) (lf 116560715481146) (lf 120960574849172) (lf 120960574849172)) (node (lf 761917) (lf 7453367386077380771848) (lf 761917) (lf 761917))) (node (node (lf 1261056275853246472) (lf 125351439925255) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 106115691405471) (lf 954873077803057192) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810645) (lf 112163608428616) (lf 1810645) (lf 1810645)) (node (lf 3326247) (lf 882782498684698636) (lf 3326247) (lf 3326247))) (node (node (lf 2886000675) (lf 918836583665713176) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 7896071249239915102252) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 9150593983432754987092) (lf 16577847527) (lf 16577847527)) (node (lf 3359063) (lf 909809594007109654) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548899) (lf 3506533) (lf 828755801064947750) (lf 548899)) (node (lf 30239724216359) (lf 1026930672914726936) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489772093574) (lf 8486421102795223040044) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16711983305) (lf 125358687682646) (lf 16711983305) (lf 16711983305))) (node (node (lf 1663115) (lf 85764591550475) (lf 7305793463174249873470) (lf 1663115)) (node (lf 11745452199) (lf 9150359765465805717532) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 9150539923744552026166) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 8191020976244990836744) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 12885426187) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 131951865233436) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553853078) (lf 8855337980866691924032) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3547567) (lf 7231790286609372577804) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020038606860) (lf 16644137080) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17248559295) (lf 1008923970718318632) (lf 17248559295) (lf 17248559295)) (node (lf 14967038111) (lf 1117002666804592712) (lf 14967038111) (lf 14967038111)) (node (lf 3359035) (lf 828755799856988180) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3375473) (lf 882796792335859750) (lf 1597603)) (node (lf 1333091880732508168) (lf 1117009263874179096) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 110514274869385) (lf 8412724198492798189612) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742765) (lf 1117015860944126048) (lf 7315742765) (lf 7315742765))) (node (node (lf 253969) (lf 1138728) (lf 999907975236354118) (lf 253969)) (node (lf 91882494582086001678942224) (lf 7379562406379015110684) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728595) (lf 1035927976967716918) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 7231871349203642138632) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848892909928580) (lf 13690830859) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 963870381587218472) (lf 34638576050203) (lf 34638576050203)) (node (lf 48933972287513) (lf 8412679173491640680512) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293455) (lf 6493947545257412608012) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 105557411561496) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 131948912394280) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 8412724216084984234060) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 81369766690836) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 909828291610361904) (lf 13221666949)) (node (lf 33538393350187) (lf 1080990361923141656) (lf 33538393350187) (lf 33538393350187)) (node (lf 42336231399437) (lf 9150666019036560490540) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521126143666995246) (lf 16107044970) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1433735) (lf 11543863340) (lf 1433735) (lf 1433735)) (node (lf 3691405331) (lf 900805694495195164) (lf 3691405331) (lf 3691405331)) (node (lf 48933972254741) (lf 109963645616186) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018103) (lf 909828288926007304) (lf 17249018103) (lf 17249018103))) (node (node (lf 819742003734659206) (lf 1035945571368353878) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575917) (lf 1116994970222805032) (lf 4362575917) (lf 4362575917)) (node (lf 122060556353690) (lf 12885770304) (lf 122060556353690) (lf 122060556353690)) (node (lf 3277083) (lf 8191120057635816423436) (lf 3277083) (lf 3277083))) (node (node (lf 15101075615) (lf 1080958476085461016) (lf 15101075615) (lf 15101075615)) (node (lf 125907840311491) (lf 100067101294636) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876165) (lf 131955086458956) (lf 1876165) (lf 1876165)) (node (lf 3457357) (lf 101165136805910) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79790579942186610048679940) (lf 100064618266648) (lf 999903583229689918) (lf 79790579942186610048679940)) (node (lf 1062946280693907596) (lf 1026906483658653724) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 990904631520952460) (lf 900819988146356278) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657386792527724592) (lf 6272523563778688778248) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1187977) (lf 12214255627) (lf 1187977) (lf 1187977)) (node (lf 30239992635415) (lf 8855401011470265925660) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 8486511182484352008250) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941725) (lf 8781532959386884407304) (lf 1941725) (lf 1941725))) (node (node (lf 10404224882845061103626) (lf 1080989264223535204) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015911309471) (lf 1117002666804314152) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305037) (lf 8486457146985404858440) (lf 15101305037) (lf 15101305037)) (node (lf 3522857) (lf 8781559983183671934988) (lf 3522857) (lf 3522857))) (node (node (lf 1400995) (lf 1035930175722176536) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167501956) (lf 864785693569187884) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16577781927) (lf 8855464092651374805076) (lf 16577781927) (lf 16577781927)) (node (lf 3342681) (lf 828753601236353050) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 855785095410728998) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 1117002666804314136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964805) (lf 112161729380396) (lf 48933166964805) (lf 48933166964805)) (node (lf 136354878750920) (lf 9150666042126304673878) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 81000833945388945089052676) (lf 85771235967004) (lf 104459510874174) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 7527091322972686172188) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 8855401025763917086774) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 7010438362724686807048) (lf 2023635) (lf 2023635))) (node (node (lf 46731190509573) (lf 963880280480464968) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651925158) (lf 864785690750451752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 8265060184905422045248) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227913) (lf 666609716570521612) (lf 3227913) (lf 3227913))) (node (node (lf 10537361549) (lf 900805692213133336) (lf 10537361549) (lf 10537361549)) (node (lf 17248559281) (lf 1026943867054456872) (lf 17248559281) (lf 17248559281)) (node (lf 12986944728738600517712) (lf 136352864600136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244351) (lf 792714903646765076) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 909818390100131878) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 1080981565829988376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 123156845821996) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 8855473108646722584676) (lf 7315693645) (lf 7315693645))) (node (node (lf 385055) (lf 864785695783780396) (lf 385055) (lf 385055)) (node (lf 132503030849709) (lf 8265006121918684200988) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 9150666024534118629430) (lf 14430150867) (lf 14430150867)) (node (lf 16712130791) (lf 8191102041038283653128) (lf 16712130791) (lf 16712130791))) (node (node (lf 47830836387863) (lf 1026937272333533268) (lf 47830836387863) (lf 47830836387863)) (node (lf 94905178115550791936065562) (lf 100062672109608) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769369) (lf 8412724209487914467392) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227925) (lf 693631314334793740) (lf 3227925) (lf 3227925))) (node (node (lf 1302683) (lf 117653515862040) (lf 1302683) (lf 1302683)) (node (lf 8338874188302428700867) (lf 16107044904) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 123158993305676) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 6494001593950499291158) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 3416479) (lf 8781505959779352690736) (lf 188423)) (node (lf 11068532859376786292748) (lf 868376) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 51132727140365) (lf 7822257256844736544822) (lf 51132727140365) (lf 51132727140365)) (node (lf 13503516619794991923246) (lf 666609718516678668) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695919) (lf 954863185621057590) (lf 1695919) (lf 1695919)) (node (lf 1466515) (lf 8412634117704157593628) (lf 1466515) (lf 1466515)) (node (lf 102762974726246480931749908) (lf 918836585679126586) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007723) (lf 1071957875511640072) (lf 1007723) (lf 1007723))) (node (node (lf 7896026205551422750854) (lf 1117010364392734806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35738356244535) (lf 954868679756480552) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810525) (lf 7822338331533634011208) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 882806691430170636) (lf 3440925) (lf 3440925))) (node (node (lf 15101075601) (lf 918834384642424856) (lf 15101075601) (lf 15101075601)) (node (lf 112713432342661) (lf 8486340038001930223660) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808136231) (lf 963886875604074580) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 855766398478565398) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79174032212100) (lf 112159246352408) (lf 107764488208452) (lf 79174032212100)) (node (lf 4228259887) (lf 6715389547731715719196) (lf 4228259887) (lf 4228259887)) (node (lf 1062970472097415308) (lf 7896125297933001785398) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175177905) (lf 7453115184498247565320) (lf 16175177905) (lf 16175177905))) (node (node (lf 1543675923) (lf 1026922978950807610) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 1008892085552283676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511405016791359471638) (lf 123157785346106) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17249018049) (lf 909801896888844296) (lf 17249018049) (lf 17249018049))) (node (node (lf 102814874558611) (lf 15436144742) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299262110) (lf 1026932871938015272) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832738461) (lf 116561655005256) (lf 14832738461) (lf 14832738461)) (node (lf 3326251) (lf 6493929535256949604372) (lf 3326251) (lf 3326251))) (node (node (lf 12013854883) (lf 918839882200645656) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 7822320301741961707564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941383) (lf 8855473099850629562452) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277151) (lf 7231889373497756303386) (lf 3277151) (lf 3277151)))))))
set_option maxRecDepth 524288 in
private def p36131 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10e404147658eca02828e1c06723860562042c04d010947a614a91e8a44719c425852218be608a290fc655177d487604691baa4371ef438d470f80ba023c38791fea4330ea48fb5199a332030a8b5c28322d543662b590d8a42f1efc3e6c8590f99485604a828f01c11cbe02e80c30e5e215c38d807b000e1da28cdc0fb03c51f06061919b02911cce061872f0e66215c423871b0f8201e400483fca42701a414880e0a42310ac257520f8b3612d2906c0fb01c1482e17c876ca413033416852078b3607a2902c03b0141480e32a8b0ca3ff120c02e83a923fd480602e91ff884a0ffa8fcd1f9018547f63ed84b0a3f703cc07051f98e661c7c03d47398e72030a8fbc627088d47d638f87dea2e30abc1588b6a8f3f1cbc0614769a2e208721b3c769108e1e7c1b3484390be210c34d51f38e3e1e2a8d1c35f13f545f606e80db0be619b23b6c05d234620043b6821b0026001c8be51a380ba1c8c3a591a2a333466411047a190621e828f8c2550591460e00c80c323061c2a8f7c10705e51df6400877ca30f02548c351ed852a19b23dcc8470f7147ae19b83688f8f1e943e351e98cfa0b423b2c76501851cc639880c282431cf409051e7a39e0e328f2c05d01ca027403c91e38e3e1caa11fc337047d4576034915ca3c307248efc29306fd4776046823ea3b708cc3ba8850a3b30d5c156838c8f33217c3cc51d790621dea1bec06500920df28eac3290641474e3f187a50e59474607a8271059146c604880f504e246c287bc04b21ed473e42687aa8e1b1c343f151cd8da2472e378884b10be21723bac83f0ee9472606480d5233d1c5638a87eaa2bb0a448ae47a7856a0e1a3cbc79710d21e9a426c84f10991cde39b80c2a38f046c17947e590be1f9238cc3870e321e5a8e2c1c90705459607991648e7b1cf442c871ca2e7019c0e69172a387007c1be51c183de177c11151bf908e1da238fc8470e3d46ce0308231236546f6338865a80ff03c403f51bb80be030c8cd814ea37321a43cb51b781ba0e0a8dac049010146ce01e80768e5321643945169a2d20ada86cc69b0de2436442051b180a202b28d7c7670ef321643bc5199a3321da28d3c061234d464e061809f0ecb1cbc42b87268e1f1f1c386c0c30e1e1ce2384c7650eda1c24386871b0f8a464a8d6c7330185464e8c9807aa357030c1ff87332353211c3e051a783de08728d2c1a903c1468e03b8005028d46568ca80c2a3430674179519f809201fa8cec29d00d20c248ae5197a32e030a3a3c8470e8d466e3a39199908e1cca8cbc7352222051a8cac73705721e36386878ca32700241ff5165812206a48b2474390ae1d0a8c8c07722cf030c8b3871aa31f20c43ab517ba2f61d928c6c1b3028d462e14e8322a313215c3b2475590b21d528c3c1f704a51ef642b87bca30b030c3aa918390b21cc28c0c39506fd45fe06482c88ed7041c0ab47498e9220c43b5517d828e01dc3a1917b90ae1c6a8bcc1c306fd45de42c873ca2df02548b751758e1a1db2411c85f104545ce1858156a2e31db4061870d0e6d45be14c824ea2db007c0198210a2d707bc10d516981861e248b3c8570e5d459602780aca2c703248b0c0cb0705457e034829d22bb07d4113515b80d20a740fa8228907b19d4389c71310790df607b807e86f70df406d837a8f2b03741bf471787b615ec27342018e2e1e520ffc1ff04021aa238ac71510a545662b285a08f4f1e9c1c45157814611fa8aac6b30d9d44ce8998796a2a70b64179513f8de2168c89f885ca2a31b0c19586dca29f1b0c37f832d0db9453688180388e331c643d3514b83ee01441085147897e451a8a4c4bf0afa451e09984e8a28b0e2417f91438f4e1e3e434878ea28307441c0513f90be201289ec5710df144ee0a082fea2731d7c3f3c84f0fcd1d3e38a874ea26f01d42958ea6a26b0154108513390d221223f7c8690fdd44c616382c101c144be01980350b811c4637888610e22204c2e3512d852e0932895c84d109e201a894c6af0a3a12e426c512783f207dc1a7512586960d3c04a81f705320932891c5090a020462890c06501f201fa88fc6f50aee07940f181c3074144762f586a8a2371bf43808622a233033488bc0dd03c5445603584130d8a1042040c06501ee0202000c009000a0004242842309ee0ff40a491138f8644464188748a21f01ac24b910d8826442e2f585f50d51442606980d90071441e35685cb220b1bc4409884f10c1440e0fc81fb0d511446362851100d6125c209510180d6125c20850ff81ee07040f050fd8942038287dc69d0d46144a87cc0f70382078a87bc0f721eb019403f47f990ae1fe2879c107026d43c62bb847e83d7031c06a81e683cb07ac06481e4a1df193c37c50ed8c46187435f86a8a1d7019421d8082a1d303ec1cc82d0a1cf0a5433545178a2e1a7c28850e5838a07840f187050b4e1be2871c4c90996437a870c6f1070e217442f87a8a1bf083c10480388da71adc29f86d2a1bb193c86dc57f0df14366434885aa1af07f412550d58d561b442e390d39096204642f8810a1a30974867c6f10f0a20fc43150cd8c9e432e2bb86f8a1931aac35a852d0da5431e35586b70da543161ac835b17f1430e56383571529430626184c5007142fe37082d506be0d4419d50bd856218f412e50bb843208ca367c6ab0d9d) (ReplayFast.packedGroup 6 0x1b3a984c7e709b54c1e14c837ea60b1edc3ee53038e061be2403c805100e1f94980c84d09b61a343674463895218ec23152ff826213b297ec5bb0b7200e2973c56525cd4bee29884d9078211fa8e7d1cf07114be60ed81d501c14bde42690c6a5eb0ac413052f38abe1be2978d1cb0d9d4bbe16d8348a5db07dc12652e9811e022497452e3811e023497152eb909a2092974c4a908c54b9e045808925cb0d640cb52e38b6218b2970c7050df1471614c834523894b7e03087c5235245d48d6800f043947ee04891faa5bb15c42ad52db903e1a6a96cc053015d4b5e39487bea5ab0ffc90d807aa5a7039c22b80430ec94b4690d8078a59f011c05752cd8b2a131c2aa52cb838e043c0c652c98c9e11f2963c11505b60632962c1c702ad4b0e263856d0b1a1552960c109037e06740c652bf84220b7417952bd875a142493d52bb81d2010c22e80a0a573070c0f452b783a2166295ac0350216043420c8fef8bf617fc3544fb58b821aa27c2cf8502c2059c7f74f859f0a05947da52b3812206ba958c57d0df14abe1dc83b70d514ab63e383fca2f745ec10e439b87361be2955c33307054aa621a8412a54f019c0e680e0a54b00ec215845d00f24a8e8f1809ea5431a0437c529f839e055a94ec5d707e94a6e8a18386a5330734149838f06160de294bc2950cfa0b32918c06724614a5606d81e0a5270a1c8d652918c8e1be2947c2f507014a361bf838125170b841a7436f86de0382944c64721b543f60e890fca50f12fc38b5285874a0ff2941c4f102b14a068cf83f2a4ff159c378525f8942497a93ec319062a1aa287ec2a121f949ee24e8410a4f3173c35452778cde187293ac45d013d49ce2bd84e8a4e3032c064837ea4df09d437c485ba372216a936c03707e149963cf87390e361f1c932526b8b9e0842934c42f00f9499e8818210a4cb01ec00483fca4c713ec0a751fd8f3e47f2930c4d70245497e150866aa4bb0eb420c525b85b60d3a92cc50510cd495e27885db0831495638f807aa4a7127c928c3ad0825493e9028156a49b012c87a524b874a0ffa924c1cd0ed549063d886f0a44b18e44055219875a10d41f95211a20a1712902c11105e548062eb83f2a3ef0eb41f951e58de21ec41c451c18aee079a8cfc3b307621aa28ccc1b70f3d447e1508380a21f012487a510d887248a2862c32502b1430e3ec8860a17b013c0d49240864b1b2418f431d863a1a84192476581121d923b4c0610ed121a6030919890cf01ac886470f89161c3a384c0630e111446288851290cb0ed4887423f811a08fa431c0ed2421217e04791f690bb023c90c485980c6470242bc08923c9213e2bf911e8e6b019439a484780d6489241fc485240120d6044920480f7017403d407780ba01da03cc05d00f101f602e807c8c5b1b7c316462b8dbe18aa314c6df0c51172635685c882e7022c0b9421b80c2086a050c08901410906046824082eb022c0ba4177811605da1ffc06307fd0276044809c8887023c22143fd80c60ff2201c063080510060318400843f018410f422380c2088a10ec061043908860308220829f017c0a7414980be05220a5c05f0295053602f814c828f017c0a34441811e1102222c08f0889027e044809e89bb1abc26e44e18d5e138226fc6af09bd136e35784da848702341214447811e111a368c6ab0da10cee370833a867f1b8419f433d8dc20cf236ac6ab0da9136635784d890674314861483186ae42f22e5c6ad0b95171635685c48b8f1ab42e3482b80ce467a3c9c84f0f25204e42788129017217c42e478390be1e0a3aec85f0eb91fce42387f28e7f211c39f479f90ae1e7a3e5c85710551ece42b87ca8f631ecc3d847878f661e1a3bbc7b30eed1d8e3d987628ea31ecc3a84809901620223f5c80b0fd51f6640587d88ec3202c3b04827907e209a40fc83f103d1f5e41f87d6902b20fc40a470b90d21c2a410c8691041206e434881a8f4b1e9441a48038f4a200a3fbc7a50fed1f8e3d287e28f771e943dd4801900220ca3ffc8310ffd1fd641887f48033216400c47b790b21eda378c8670de1218643286f090bb2174378485b90b61bc2422c8630de1210643086f08d37211434d470b90821a6a00cc70b003145ae030916aa31b040c02f918ca48f1b0436e512d812a44b2875c05921d502ce04880b281630244058422780d2089a227c097089d08be034822e845701a4115422980d208a2116c0690459094e04a825284970254125424d812a0932127c095049d435e04a90d684a30254128441380d6104a0abc06702ad0576033815c82bf019c0af40af812202ba056c0910159056e033815a82b3019c0ac408380ca020a0c6c093031910560358414882f01ac20b441180d61042880c3b5220149160e0876b80ce1daa3c2c83f0f0946ce07591b2a4870e7437c864b042149060798091015e02b40f1923b03c148fe38290caa47b019c0e0815680ff011c033807ea4771c1486647a38bae0fc23abc08b0ead0da63d18368883301ac20c475782ee1d5c12152398b32475e263855a8eaf475c3ab47a390021e8a91bc1b90ed91f4e3d287d2a46b1c9c3a9c8570ea548ce01a83f4a44301a4910523183820382917c1f5042148b62058514a4570a6c336522980ca012c04147358c1e020a061c7350185489e023806500fd44860259120a44b)) (q (ReplayFast.packedGroup 6 0x40ce8e786d4a05f21144138628a03301a4114802f01c13fe642588110b893f2625f8fc38d921aa27dec4c307e13eee1e39372931f070c9b244d58d2a13542e2495b86b6256a4b2c7d9102d256e321809b108a1f5c23349578d92143a484c6550b6a18a2477c64f015609da476c01f246523a63208357055a0992447c8b710b6263c44788ed121223a49c0885b279e263c447890911d218e447688ef0dfe204441c888101a2033c1c183a1054a19d2484c20d10b5223e9e786ff1102491c9e0888112b6223c0688909019e0254049895702823f247de833707063f424adc21911024f3c9ed885b1202034c0688667110224249e7898f005e089c9e080cf0062025436084190706256c4c389650caa40624adcfc3206640bc818865509ee256a4b2c093066e40a44b28fbb09ee3fe29edc6ff0db9263e480898ea79f216c4809301841a186a97bd017204a189c816517b902620ea477c65511dd3f968bd807a9f2f3f3480d82f920a1216e42d89089e5f15a408e93d4929f08f48264935926a3cbc2298f2a926b115422b8fe491bb025c048864b08f5235e35382f2914f4d9c2d0485b91f24f6446b888111ba229c4c3894f047a18dc16a8353012200b400e80950ad2216c7a58191026e3e5a46ec57311b924c63f584d891bb077447048bd8c8a1be244fc57f08f522762b9889b812e024c2ac4881865e265c44088bd11ae0e64048809504ee18bc37b864f0c9a1b8435593cf113a1a2c35b88dd11d2226c2e383550ad6441244ec6e10da2212c408889f130624c497b889c913f1b8444f893525ef0d54473522d8b621adc86a48bd865e265c46c86b7117a23fe42586d0917b220445e8091012a204447f839904ed24060488095058a4f2a47fc62f0c9a24044c188fea39b1bdc13b4881910224228e5c091012615f409981ae927b1b14916492f8aea4c4a496c65d10021cda440c92d065e265c44080cf018a15b40f1492d873a1be400e802f04aa175410848e78ad6220a470c0d3019e025c04991d70b321562444c097012211ea441c6ab239922060ee8883110215fc9e748838ae624b432183530dc21aac0488093035e046c099888311c22224473853925ee2102470c6ab0a62218442087eb2601220e355888311c224f48e586d2925b0244049855f0ace158c0d78133127922061a986e10d560244049888111ba24bc369884d27b621042af8561035e04cc49653db8c6e24d29ecc097012615bc9e853d7a7ae059417c8f94a7af3a340b28fa8a2771af489d53d58972148426d53d3805a007409b53d18982156a9e7c09101260bc40d753cd8bd21aa2733c8450e2619ca42dc6e1012a024c19f8e6710b54f2e3248276a79318dc11e833f0c564f1e413879c907b20f442253c5904e18aa17fc2ff11f14f0e13b88d381a2234a4c1c5b10b8d234e06282d0919f234c4c1863d119d234e318863711a5080635b820085ff0d7c48c420185fe1b3c1008854a3af025c04991d6a3c700ec03c91e3106945161a886b705aa0d7c8a253c1805a033c0ab53bf81a2031416653bd8e262112984d30910814eee99884d8a7731aac367884b276f204440586910b8d4ed642a86d0a7673e9480781911ec94ec614b81fd04514ebe07d93ad03ea0a44108860705994eb614893a2a757014c05853a997162dec1e28b6e840b127443342038406081435453a78d5208141a753a5811a09ec39b53a383ea08a2954c3ad25514e862ef8400a73f040c3e0539d889e4e6e2b89344a733023c246879ea72f0a240de91aca72b05940a653938b3a16229c8c1c9068a06329c7c0fb271b070c070538b8aee11a437c538981f607140705387a10210ac8465385893e105a9c1c28f0499413e827828f20c54e0631c934ea6ff172c9bed0d30da14dee1ab8388a6f3132428383b90d514dde20280388d1f019c3475375898e4c328a3c579228d4dce2d885c4a67f016494052d188aa114c78b4ff586ae0ac48704fb98cea3e6638988509f130dec16d933f06f6070c0f08183069d3e1696883fc9efb3e147be816102ce3fd43138fca9efb3e640b28f7d0c4e3e227cccf990c4e3ee29b8cf1f02ca3c22347c06b0a2d0c0e0798f1c85f70bec3478302a6df10bc2158fe6a6db1e943bf41738366040c0b9536b85260b229b4c29307014d9e4048860a4c301149305365812a0a64070473d885a135c39e8078a6c703fc0818f0a8e7b1cf409147c180be1f029b0c05900714d7e2de935d8d8e1aa21b3c28503de0be41b38222a6b70b0c32780a504ed4d6633882baa6af071c087815ea66f125c99b535583920d1414c837885a703d405842cb85a6032c165535383561be29a8c36b05c20d229a7c5af0b8d4d3625c851b09b54d2e37f86f8a69315d437c53478aea139a9a2c4c70aad4d0e084818ca683130438b533f83864cf614c8380a67713042735339894219aa99bc3b508254cd6409882487ef1bec37c43ed87da008c1fb533380a611ac1d783eea6631fac430532f8dfa1be2996c56f098213a2971c63325c54cae0c1925aa6531f9440885c50d2a1362993c4c109d94c962b880ab2647060c0d7532187ca13b298fc6c90a314c763648320a6370f8498cc4bf09d54c5e38285aaa62b2114413862ca62712fc274530ba616136a988c57326194c3e3b088608b3f20142cf530d8306155a985c7eb10a6) (q (ReplayFast.packedGroup 6 0xe0209fce91282e07ac748811b00ca04fc211841f1de22214a15841b0056006c4358fe8910b07ac09f841f084601947788e9102c613dc08d841b110a24bc900486b80d6019c28b941b0b020cb4a20852f0a6a25a209fc41b00ca07ac781841d1de604fca148e910236510c75c413fa84e07ac0328f031d2203fc09f8485281201a40328ebd00b60e641c88ecf1dce09f407782f9037221ac8cb413f80ca07ac09f8ef3083a3c0a446c64b21b504fe0328e9100d23af4a13811b08360354063802b00363c0c09f81e303d20e741c88ee705f2500420d806900ce1bdc446940b09d2239476ac69f121f1a9c193413f88363a4408d9427285204fc1ce9444827f106ca1481eb00ca3a4408d94271e0612140348ebd01ae0354063805b0056006c0f0818f1d721bcca1f888d2816174c767931307e209f407790dd08a211cc4878e83027e022402091929d7307ac03286f90b521a3ca188f048f4706ec27d814883d707ac03591a703d601ac3d190651daa3a4475c81ea9fd34cb41f74eb99fd203fc0b0803d08363ae48d9871d22ee480426881249fd301ac0338feb085e3fa276ac1eb1d22505c76a4fe185623bf61ab838c9dab01ac0338fe11fd11e8e3d180d7287d1e8e76a841b00d600ac00d87a31dfa10bc21690a29dfb429421590b29dab0e6495080d5018e15fc8e048878ae211ea0f5c06b00ca3a4476a888703d5006604681ef003107ae03580651df60194035841b01aa031c015801b288e134426b85351dda0fbc77e81eb0aee078a0f5c88d0df20e740f585a90dfa1a3c4af4efd8836511c268802b003601ac03284d71dda0fbc44680671d46058c2bf86f9073a3bf42c0868f11093bf606a80c700d6019477e85a903d1511e08d806b00ce4cb449c85170b0216341969441927614ec4a448879d22019403580671d463b5420d88871df23bec0b1852908523bb4a2094290236511637c9443a65a2232a20c6db112150a6015801b0aea50a29f2c04527c9221e278806500d6106c4438efaa87f19fc874543d90a21b52950c39b254240ea386c70d096550dea1b8738a87708f485f54398e9a50de4018588a86b108484054338d6a1b3aa18c4fb12c150b6075823104fa1e7c3e0871b000a01daa15c41b110d509e0359427234f469c21384252119469e842842f21053a46a1591a7285a3a42a17c1ef0ed150b6213842505e242328d3ce91285601ac8d3842f05e2420a8d3c06b05e24212833c283234d4196832842f20cd50ae74882f1284d50a62bb83eea84f01ac0328ed51db6108c76c54158c921be24aed1bf0439243e4ae890f0562232281dc0d7018e0b4281cc6490c453bfe77f84571d013ae6035806920763ae481c4e91a84e01ac0328e91282a3ebaa13d427084e10947db542780ca509a0f8c1f303e21c2aa13ce9508463a4aa12c7c3235244448d6800d0291508e2d886330b8d5086351869d0a29507e2d785c4a83b0a2490548af8d8a22baa0dc57b26255066210907ea40300ac00d9200a82f05844495415885e01ac7d85321897e15ec99054138c9e02ac23f5411873a1be2a07c3a908814e7e0d9939ea81b15bc37c540b8056006c32385d307e141ee8218ed491cb41ec47252d5828248d610c8fc0a17315842d050b7802e001c96a50b5807e01e41e687b70e39425632085ca9fc310ac7f050918266078a83dc4ad11e104ee09e813b2305410e212842b20f53b7696b809e911b00ac00d85d307e521f691a817490e3193437c432d865a21c476e887c90e350248a7888d00d2184476e88712122410a76ed409065e3b72196c88d065a424403580651e0a109485b503d89721362446c06b00d2423ca0486ff065e1b749238edd21221afc443888510e2223427b903ca11f1b0c19593fa9fe70ad41c64fc791e208644be4ebf921e0ad44ae4eb980d601a40328423085e3ae2744c06b00ca3c1c2ef8efa865b424419649679d36058c744495580d2019c03289551d32059c7bd495580d201940b281631d0d221e443895512a214f448f49558a4e14ac4904887910e21f42918884915f01ac03384bf0a290cb685c8067065a3fca456c7b70795223603480671f8e1844438852711ca259c10c88ae90e321c44468876865b01ac19684f721690cb6033806b0a2e423c75f88ad28120cb44718391212922b68478ebf00ce01ac28b9409065a221445688e300ea086448f861112a9502606a9407818e07a275fc06700d6145c034806520863afc7e381651109423e848908ea80b255447182191159424606c80d500d6019c2cc86c11fb3131c28a4edd81b2035406380671dba42440b294051fb1424606c80d5018e4244a02c1e90dfe491c2cc4edd81b20354063806503d21bfc92385991db9500e1118749029d425603380651d520be47745087a10e177c84a488d84322232a00c6f90afa15fc1f753ff84ce0b229fec5730df14fee034806705b20c8a9fcc7210f8610941fe800900f11c26384821ca287450c1c453f785c20d2a9f2c0e9036e064493a923527c94fd61d2841f07f94fce145821ca7e312bc92ad2550fbd48ce02392328f9f1ee43e753efa212104a9f6c49f08254fae2fc93a2a7d3037406681e8a7cf0334065866ca7cb04040c88174a7c70e441a453e181e6067c05653df89924f761de86a8a7b70a0c11153cf8372053a919c0f10105) (ReplayFast.packedGroup 6 0x14ec509556baad614b42a08d80aad728542948a3aaad30b9c1748038a567024c959556781be03341665565835e03cc0f45563875e113aab0c2e70b761aa2aafd55f0c6a18dc60f555f98aa190c6e95555aaaa18dc3188c589b9f373c31a86370c62306aaaec64507ed4fbe2dd85b727dd556e31886371875556625f84e6aaab395c31e8c54a85700e4173942aa9f74d441b594fa9b9f55546e7864318a1555e2b2856315c5555631d863d18315546aa8863d0c72310aaa9c6b719795546721864118a1553e02780acaa9b055c28c554b8aca0652aa4cb070c822a4aaa3c6c70b7e1aa2112c6a30d3e0892aa2c34f0696550e14c824c844b089430255418d564bc2a9fc3c126f954f686986ceaa7715bc26084e7265a0ebca9cc05707e154de35b8ea49a8b35142b28ac8aa6b1acc6e655338d8a1aa2a98c6330c6e2a3aa86c6332a1954be1708375069154b6a9685630aca2b7a53ac56b14e954b66db856b15f954ae363942aaa5354a46df856b160554a62b1856515cd549e71585631b9154962b784c12a47016402a84ecaa430ab4870549b8c92526a9bec63326fa4dcaa8fc641101554769b989319262205a8abc57f22ad546e1138604aa33204c3d5551780b20fcaa8ac23b069d544e1e49328aa231b249ef550f81e602b2a86c63717e5542e2bb85aaa9bf537c40b55098ace2112a83c81b109154162d786b321a9540e3638322aa031ec48ec54ff898e255aa7ec0fb252a0b229ddc6af277553ee896946ea9f31fb43a8816ea9ef0504a7ac7ed0ea205a2a79c6c50816143aa78c6b30da153be02880b2a9db53b442054778ae651da9eec3bb27b9539e31994e6a9db204ca2e54eb85c20dac1a554e9a9d2190431f8c18a9d3310c3218dc2a9cf18dc31a8c14a9cb014405754e38c6a18cc6db54e18c6a18cc6e354df8fd61382a6ec6b51a7917061de85c0a9b7133c0c58556a9b318fc4a85331a6621382a6bc3b5092e113aa6ac6331015534e36f85b10c661c42a68c2a10d0540be36f85b10c6640baa36d46d0a2d533e3628604a99b03741c0512b8b4244ac36752ff8af60f9c97f54cb86be527aa64c13f124d249609f8924a98f07241bf52fb8a624bec36a54c5899200e28f3d1e70d9d4bee2bf884b0fca4beaa61c6c50a1d23fe36f85b50d66210c47f54c189be52fe3f58816a5d71acc9758908a97b202ca5dc84b0da952e63f584dea96f208c41c8672a96b1b0428754938a66524aa59c5250a7635c2a58c03905d252be26586a8a95b03bc8fe54ab933e4e1e9c38edaa953036c0f454a7a2561b52a52c6551c01528e1fd85e2a9430f7c23f549fa39e431aa4ec1bf01c1526e162942687d30fa423f53158dbe4c52a4cc84b0d9d44e689c8194a9171ab4a45549783fa0a5c12954958a5e14c428d8d86a92714bc28d8a12a9231494516548f837e079aa45c6df0c66522aa46c2f92059522e2d89314a7e303b49f8495b8ad6256aa44c53f206504960228124a7f303b49fc548781ee48a29e4c35327914d660779358a72f01849cb436783720d9a9c9c487272547ae14291eaa56b127c95a470f81da1c3aa2ec63328b900660308018a90b06dc0bb4fbb8c663eea9d0c493274149d60749274a71f0a4c9c752e98c764ba2952c0e9254908fe142823e90bf123c42f485d8916217242cc28710b1215e01d8856a8f315cca3c544380b2510aa0bc483282d504e2bf9412a90707040ac54818c664dca484c6311211447e0e8911ea69b15849a653758ae64dd2962c10f258903e607c8846906b039441a46d38d561b4aa3fc6fd248d435e14b90d6a8eb11bc1379475016251f60108023049a037c227547b8bbe1c22a3cc1830ab151de0c185570d4e0d3aa3ac0cb019a093401b844ea8e71c54864547183ea089aa37c2e1063d51b64ab9244a8d351a4484546b89824d1aa34c823107219d2a33c641269d3e16148822c8ee720443b9412589ae0492399c733000600447c2546583ea08aa975d2eb0d9d1a6634c84d89f3319dc7cc86d4a8c703ac38454618d4e0c8aa2fc71b00f13e261c88f88a16f0b6c1a54709a16e1c229edc1ef27b551761e49372a8b75164a2d863b0c72370aa2dd4591c8618fc6e754598c6218d43198dc4a8af309c31e8e02a8ab15d427454538d721ad472a54518d921b1c20a544f9b2619546cc544d869e099c892544b87920f1c5b654499b260f146e65447a2f619d2967c0f1259d511602490f2a887099ca20c5d7287f07dc10854398982155aa18c1cb268550ae354919f285316fc01c54278e061a0aa0bc3a708a61102a05c34f070550062f893eca25b07f489651a5838203cc8d25173821e45ca9f9c0fb03c207a416482d126cf15e4982c70128294a8616c93dea487041c18381568ccb07341c046638cc6037c3325201852208a28e0c05301591ede214845d008603a424283a523824fd43df91a90f6e1f7c1e58533095d4706214845d008603a4290852707964c1425751b38a42149c2968deea34f078c97081e09ff318fc2e249518d6616bc7fc86d09277254449d852512712546298851f12a13a9631f90d483d7177c9f9413f80ce07ac09f8ea5084e10947f84ea580ce019475384231d49464e27d94390f4541960cf80ae9fd715f40f14eb98c7219ca748c64f248525a69b385a491cb47743be93a4910b0bd49aa486b871e)))) (q (q (ReplayFast.packedGroup 6 0xd5cabc56a99db64164118902881471914b1680a2ab170a7411448c1a92a156a051d57f2b160834303809100a2082446090df2cfa04a47ef84cf02f2028c0f456a7854219b2b52c49d082505e60bc96a49183230409f959ead4b070408c5683ad06316ab51cd0d06be330aa5ec6ab2979562e10685d70c8a15ccb4f958aad430b64862566f85b23f0a4a7cd271aae2ff46a3966f1a363344252894ead3f112c23a50c5a18a0c72b4ec6371775562e011958a9fbf15cc26781811fbe5a6eac9855a9fbf15ccb298557089e0604884417d82fa155a7d4cfdf1f515a661a9835719a15a5686f967d2d295a5e36396790d515a5609482f2ab3f09546bf959f1b32364c6c68d9f0ac21b7c31b86b32a815a4e1af8d08ad2300f403c568f8c860992b46c8210c555a2e1d6967caadb2d145ac835f16d555aeab6956aad130c8cb43c1130d515a16aca8e231cb212e431b93baad07396411e8d0cad031b24a57567f825200e2b3ec2dd05be00e2978cbe7187e316c5fe955f0dc20d44ad086ab2aee4bc2b3cc2e32cf1596e03480d72cb523fe35588feacf7131cb29567985ca00e2b3bc29f045150b6030942caceb158cad9508b9dbe05947ed500fa11a422c8149075210a3b6c849900f0516177c0da870eace70d44aa055a18ac2158c6d5549f86be0d44a4f55818d92132c17286a8aaff5684ac0957e99c3338467f56719b3e0f0c705566f9a36349c1e18d32acdb1a9c18f55a19b3e382c2978e3c9fbf3f7c0b08ee6a927524cad0473380c61ccab35c1ad0df159a6055889eaccf0d4419f56658af24cbab31c10b021a1aa2b30c1c50b31594e2b9855499c3335c670965319dd597e660835f1a1559760888514aca71294b294e31974e0864718565b80ce03541bf831cacb3133c2ab56578da2595635a86b31c35594e1e1852f21550dbe1b6836eaca3006c015806500d60fd421e5479a62251e4266844eac97592c29a964f8a722882b25cd7f0a8228e2610c5b121a928b6610964b0a6a1504516564b984235fc29c8a129843147c2948d7e939f308428f8539139d3086610852d13995926b25964f2c9135e66bc8a5f0a6e14846c14d799bbe28d42958d78ac9b5934b278a210a3a290ab27c5370a423622b26cd7f1bca14ac51c564b9bc628dc2958d7cac93287c28e8a40ac8f060c99e5645a5da4bbab21c515253e143a460c13f118159060c1855aac7f032c0648380ac7b0eb420a563b826657dab1cc6b72bf558de0a08fd6a9db18cc2b394ecac6b2044a2e56338dbe38124a8c3c112a1528e32a94a2ac6316349ba562f8b1a16aa386c1b90e1958b638085790df158ae2be84e8ac531b1435494298b7a50a2b13d547007158960c1834aac4714b4526562182664cb2b0fc5391499587635b9616ac3701641f89619806e0842b0bc5b12c2b18cc86a543da87a171ab09c5250a623082b08c18326ea165c99e55fb8c6657eab07c05924cd5836323847eac1713242de9532ac130f24a6f945cac0f13249af56058c8218cc62956038e064a22b00d1d3095d50f640a943cabf357e436a48e584f62392a76c6ad0dbe53b2affc6410c66309aafec5390a3e28eaafdc6cf2bf3212c4c1c811130557de19882f2abeb0d5c920937a9ad70f241e38d6aabe720643bb90baabd70cacaf555a580ea08e2a23c633056a511c4c15597ab2e38ea8d0d1a12b490ba61749544abe315fcaf255ef902a260aaf6c3c71b5557ae09982f2abd3015491755e782c23f3aaa8d5510c6218dc3198c44abcb191c1fb55e38b6218aa9d3d3a72a894dce36f910526e5578613195df8f0e2062aeec18305b6566eacd90b6abb7050403a816d0b4a20363a8880cabb31dcc11c53c5908a16c49e255d7856a3142aeac5b50d761954ae9c2190bc9574626f94bf26e5573e0c19570a9d3467c1f854e7a9ce53a26eecc8f146205046ee55cda55e1062a69c6ad29a5572ea5f85caaa3b0f24a8e55a3853609327b7c3c3215642a422a8f6eab4356846b8852714213606ad18d810a422852ae4c0cd0b31571e0c195a4ab8b1c4c3d655bdab7a0972ae1c4c921bd3e6615a8f98ab83044c0ad55bf86ba56f611d92eeab770ad45f455b98f524762adbc357101556d61ab95010de156ce25285a4ab630abc33a55af89921aa2ad6c4a92b570abc7cc55a9a2ee1efa41ec2b11079569e1959152ab4b0b6c89255a38a3a14dc51d55a18a4614f4516559f9a360d5c606559dab1a014c0d7559b83864cf61a7933d069556661588674906f206c41b4dbd8ace36f2acbc6551c65565636f8e58ab27126422755918dbe202a9c1c1f72705563e29783c3094a136423087d70fd156360d7958b81e602c2ac4c021006e0fbaac3c68d277556162db935cab07357c2b18d729827560c31a86371825560e6dd86431871560629885350a722852a2bd4570c6218dc61443e98afe192c05383e8aaff37c429d8d7eaafb37c429f8a38aaf30ab41c354b3889211d2a4ac4990b31009604980250699362e6c59495296655e2abdd5690691362eabe957b1b1555f66ed8def0a5235caabdc51f0a6a360291bcfd720523b6c82c8fa520ea0a2417c816101d648da6c5cd8b0a3a383aabccde30a4635f2abbc6b70d6632eaabac5b50caa18aaab9c5d50df155c6ab281c306950d361a5834d012a55a2ab7c093012a0d32ab6c53f0a4a) (ReplayFast.packedGroup 6 0x5976b2e9642aee70c7c19181cd2d123f240ac425d86a60972bb8d32929310c4e354860503fe0c4abb7c247069d49b6010926c86270a7418982268167013c059576d86ae0e1abb5c20d05955bc62159062adbf15ec1f284e6ab6756cc01c569589425a52afac1cb2dbd4d6610c96f09d47017402f80631d451f3e1d384430f9e0f32058c0470161116e497857500ae139a22cc6b70da10ade00480ed00f61c943f187230f1a0044244867126b2488c8fc82b706c6116c22c95f4aed304240868556aecf15f4276566d8d3e59b2a3dc49328f55d96072807aaddb1aec10c96ec8e3342fc1af8718aec715ec27757618d5e15a440549238c4e248abafc2311f895d761508668aeb700c41f8575980760272babc10302915d56101824aa44307f491057538d9a188aba8c5ed0d515d3e27b8542ae9b00ec03c574b8d6e1ad46395743803e5d0a19ec2d506795d260e5818cae8f073c0ae5745811a022c79a5743806a0fc2ba0c7bb0e595cfe0fe8297044d472608391c902ad5c3eb87822d0226036c0ab41c7821e071ab9ec497076a1062b9dd22f2e730b64194805505e55cde00880170ed1117e22f8264a1cf0a5490490e6ae6b0ebcac95733820e056ab98c29f04595cbe0e6815cae5b163c2d5572b8a725bba38ac71528655ca624184b0ae4f0b6c35457258ad2047427053b98c721ab49dc868b0d121c42b91c13322a50ef635185570ab60ef4ac957218ae60fda615d4f909c1274635386a10a252736b9089d10a6227324eccc2b187a14cc4ec57218a7e14e461155eb85b257aa96dc4530ce5178e96d85e2ae3f194ca4d571d89961452b8dc32922a55c661aa880a8eb70b542b28355032e0d7c3ad91b9067952dea5b8628ae2f0164b5c53c58d5a4f124b4c35512d15c56033834d021e00e2a31c27d28c53746722863f1ba15c4e12295c6ae23191c32782caa44703bc91147d18efa1f428c0c1c3230147e602e91f8ae1f07fc115570d8bf24aa2b85c1bb09ea5ada9fac49127e95c2624284f727e95c1e24583a907f91cf601e873cae0b0e5c37c52638376498ab81c3a5083e135c1e554398ade50e23e4c7e50f915c0641b85e2adff40a417c9074adfb03ac03d56fb8e4201e2b7cd17504455bde84284fb1fad5bd63648960ade741e42ef906eab9f15ccae7466781b2035c3248666ade30b5417e5105a20a3fe2895c5610a6244aab77c5692a815bb616a835f05f95bae36393faaa970d64aa553f9890a4fe29acc28126b147ae0da91eaad9f15ccb6756418ae65902af1c6332bc54ba62b192e8a0d315b483456598ae6596299dc56f2675509608394828277017c09d42e785ce0d228cbc05f232d4f5e0b093d688f3017ca12447788f21bdc23b56e9885600fc03c539f81164e7ab73c04b2299547e356951ea76f1ab49db42c385860af407056e58092020ab71c8110b955b863d2865eadab0ad487056c580ae0fbab51c2df05e5473e8e786d0ad2b0a549c456859f4a3b6c0b08fd6ad03024404b847cacf7054cb39c5152d4a144ab38c153064556ceb3c9680861b0c3435440f186be0e1a012c093012a033c068928d004902c607880b0a59b15cc966559f8ae6567a966d6530ab64b340e580e0ab07560c2b085671ac5028e10680a2ab5f032ca54559fa3ae3f7c01c558fad463572a03c03902fe0d32492c4c9077d248636495ae923f083cb4a43eb85b24d7a051c0a30ae61914a038133262658b41f58925027e2484292891ea80f1914b16957f0145097611e825ca0d316349a240a38c8a58b405144a58dc21b7c68440a3894a5b142b980a3026606bc0df940707d715cc09992b320d20f942cf83eb04123f7c86f50698b3e13b44a7c4c521bd167e1ec84c309d912964a796c51c7a15cc05184a50c8a175c23f44a59c1615843578c5b1aba0d5c6cf8dd92ce2190c2529069087e5654b42880b0b3e59eaa57c6c5295d167e2c0859ea5e3070c93881e8a187024c04a834ea0d312942b0958f08c21a4c8614ce1a092416412c8f64929f571cb6285730146191430386d5129e175c23e955f19c20b6497895b32b3d3386b6294c90c8a028c2eb847d0daa214c40490690c8a175c23e85cf256606bc67081170a9e437c2669652ab67214c40495b32da9568606280cf03d1253eb6286d50c0e571c2b980a30c8a083c2eb85cf04125b04ad082d908fe253c97895b32b3d568623f86d510a62024ae3955f2dc20eec670506985e246d48344ce19b7e5b543548ce10d621b84b394dbfab4237c42b38dbeadc3113cb679108ad73025cb5c56df83a20d2ab6ec17f025206bab6dc56117295b66b3c8fc2ab6721543d88853101247645d495b317095b5e2b085a4adab351c68d8d272b675684ad956d3818a034416456d181f607a2b67c129030206bab2cc1812cb13f0e2638fc2ad8f037cb6356cd809a02020e3c1c702b15b2e1568238a2ff036c8bf56c986a22f9a9b5d27126d55b1e06682c8a4eb010c93a56c58e065b0e32293fcad8307dc12856bf85b60bcab5ec391216d5aee03a8ef2a0d33d948469081270e11746b7503fa07e3c041189068ad730ebc01c56b781fe0522051c0a30e061914b3556b593e627c629889f0ace359c46ec56b3a7ce509ab58c29904a55abe31382408147175c05196ad8afa04cc27756ab86460c7c0e68158ab8759bcb4095c2aaf3)) (q (ReplayFast.packedGroup 6 0x89617182252a8d60e678a81bd1e4203ecc1c539780c23c3c0468f150e361c7c3cf93971e423c4cc1ccf1503723c240da8f0b021e1e841cc81590b1a07a2c05c4930bbe0ffab7ec2312df96016c1b8f1b1f66120c25757bf8f4221aa8f5d1eb037a3c54c0282930f424fca8f5c493050e0234c0591eb0bbe60e28f5c08d050e124cc058063306e1cdc8ba87390f8e10943d091eb08023c2427893ad1e1a5efc0ae580b80c660dc39b91750e721f1c21287a10bb620fc8f58401002e3c24278815d05ea088cc05583b8c4e197ab57c2872d5d60e69d68f0cb06310bc78f47a19e3a1e842439830b05f5f949b1d6e91e2d1e8678e98370f423c340d890f7038206fc0e18e731e123c2c9b18f1501160a2417c982f232d60de07697f2b06b099c1265833a5523c5a942c41d25091c661a887188407080c12947a1b06643dc3d0517d8bf208a23d0d17d1e463c243d08e72b067036c789830f28e160c60e28f20b05f07049b847a19e26017c3d080ed1e3947ae27d84008f43070c78a828d038a3c8424a81bf1e16022c0d880db01861ce43d087a5305e19742ed822d27620bd48f58f0eb05f036c33790e91e2260b63388f1c8023004478784030bb64ec2c15c5db275960a617a8226b04f43d47395825893e1062c11c0fb2461608624183a708854e4e9c98f1cb03f0a84a00849f00620382bf6c5db1e3a0a5c787808d05223c4414f8f2300be09e407784890ce224b2417cf230ce2122407785db04f2037c278840b105e3c2402f81b9303a3c3414b8f0f2fda4e92c0ec1b900be0be4a0191ad237646fc0098222a80700340079402b0370a74bfa8f0c905f103441754ad8ce252b2c0cc0831ce55a1e0889686a41f483c2cc581782ae3c22c0ac5091e41604e2448f1cb0233c348ce8f12b01f109478e580d811a0a148d6580b9e260c3c7865361a33e4d82c04c1cf02b1601e06580cd0cd5488613c827b04fa0a047878f0d24423c8ac02c38f1e25057e0af8f08b007070c9f9580187323c4abffc0ed00f520b62118f1e8b070a6c24d866c84af5fd478681f501de1f2c3ed882d235220042498063084a12d412b85db27624e8c787829d274a3c540dc8f09045611961878f1284af1094249883f23fe100412b8f1b0b061194790536d850e09049b68658a7ff0a3c9ff430986123c4abfec3a9074e3c6478b97fb886e0212a17c08d285d5fe69aa8f0aafef3c74bfad7ef2fe743dc73957f18bbe124c8d491bf07fe005c0f557ef81de0a2c118842528f5550e2428f1ca41703bc78e516984fa01843b4916903da07bc12a95431e1d45ce8b98f129fcb000c0078fe4a3fb10dc04151959e124dc490548e591ca3c540da85511e15239624c96a688cb06c4242846507fe46a43ef922308a2564c2a880351e1606d40d98f151e120c5c0ab446583620e8c1d295931e2e15c423485511e1606d40d98f151e120a74b82831707010eaebf58f1284af0044140867101de1214031873923fa1f8c3d284b50cb6158c1d483a50756005c00880ef090a018c72f8e610c6a11943ea87d7104221143168257232a0d4447257ed90021972bf5d23d021e3c2c0da8f152fd30e44b1f8f88905f0a342448411082613c428485db1e423c7c0de865d27261ffc41757e78bbe0e942498402a79b17bc9e657e5886a50024d7c9af1de6109485549af883a108478149a79346269c29889aeafc7454cbf0c055026d5f7e4e997dd8c86289abedc6410c7e307abecc63f13955f5e29c853f1bcd5f566a98d0706be32eabe9ccb51aa20d7c68257d197fa5f3e5eb835f17cd468e280850703fd27664f591a31419179e2d785e6939b27344ec57cdacf24c72be5c6c90a2505f62b9817caf934b447d64fb3af923ecc22b8f1caf9311742298f1aa4ab03b492a9728af8f181430f57c580b20fd28f1c0e523c55f0e22997290c4e5f063ee87cd08855efe17a8858ae53114cb9457bd81da10bc25a91f500f15eee8e984b088f31f0423c97b9802a0ff2bdbc34f03920d22bdac8e101c1063608a818caf131584bc457b3993233bc1af8d3299e733cc651835f1a792ab668d835906a22ab2542c35706b22a12bd8c5690ad63692bd7c4bf2a655eb63c28260af5712a42d257a58972147c26d51338c965e9285fd0c7226642fabd4c01d2f4f00bc10853498e024d22bd2c57b07ca5a0246cc3e12ab10bfe17f88d8ad1b15b437c502f8d5a40ba3c0c25d047a5a343c04ff58c7a3fd29e5c091012a4f2a7d1c1611f454ace06780c503d215e4959579f81a2033cbcf528b812a024c94557a3a4b6223abd0c5990ada156abcfc37f24b70254049925a87ef19241fb579d8dbe18d42b5880aaf3700d426692dd2e935d242aa5799aa7a5202578caf10ac22c021a6c34d048e55ea1a6c03903160d32964c3d508964b22bcbc4490b1e1552bcac6df0c625502bc9c35b0aca202abc8c6390ce9577e32082652bbe1712bc7c90110b55e361c8911e92cb03fc0a544678c7e119c4b285caaf17060ca75521ba4365c1abc4c56314455e1e2c0913eaf0b1ef43da4edd81d25c1c22a8edcaf0706e4b5b57818b5e4842bbfc0ed2dd14dce3199372a39f1adc8e7577d9bd214fc5194a478a6214e45235703808a5c0abbdc6c7064d5de611e833eaba7533c2058622a5b71aecae949098caa4b6c484577786be5dd6370835121c1) (q (ReplayFast.packedGroup 6 0xce407e84f98eaa05da0f5c1eb1e1a3c4c088811300660c3cba8822a83d70cd4065801f03d608c4bfb8e73108e3c620f5d20b066a13e4790849503d6177473946258872104a2eed7f71e32032c88641eb867201840878f0b011661148d691a90e6e45d43d085dd1e32177c0f58869002e0bd420184f102b9177619c810f1e16022cc22833501be044c08880350bba178620d88668bbb1cbc8fc85db007e60ca27cd81324165fcc19c8061021e3c2c0459845235a0cd406f803509f23c64c0797f089f3142420c84110bb6111e20d872e86730cd406f80cb021e3c2c0898111006a009c01681b7036a3c8478a90fd21ee4e3c14e8f231ce63c4478684471e325fbc78e4335821e3c2c0898111006a0cd427c8f19067206dc79084478a12442c20c4339805a009c3d0833501c20c0c2ee8f2330463c4433884890672038c3bd8f15308e3c340878f0b011645a427c8f19088e3c6c19a810f1e16022c0889845006a176cb9e84132246106c95484391e3e3c8478b8f1d050e39ca27cc5dd1e460ce401680270f420cd407098471e1a611407190f7060620b4a3d8e72888f1774791848f005a009c3d0833501c2038c3bd8f15308e3c34030810f1e16022c088984501fa13e478c844702a6448c1c18f21066606dc8c29484888f13e478c85dd1e46123c21f8339005a009c3d0833501c2038c3bd8f15308e3c340878f0b0226611407e80350832176c22397a11e4113e62ee8f23308e3c342ef84f88bbb0cd43bd8f15022604449e696a689f30ce401680270f420cd407080e3308e3c34c22848b21ee0c0c41687091ce5111e030808b036e21a406182f5231e4aaa19cc02d004e1e8419a80e10ef63c54c238f0d0226044401a83391e32219c21c8e730462111a19cc02d004e1e8419a80e10ef63c54c238f0d06723c8cbfb84479e223c4c185838f2c7d0ce6c238f0d066a044c08893cd0cd619f478882312fe50cd63bd8f15308e3c34030810f1e16022c088984501fa007c72f8e6109025f9c9c98f0f0c4a3c643ab8f230942126c78e8f211e3606dc41683a9018646b439c918f23521f4ca428175107e5c1c2238441066a0ce42ee85e109f11d5ebfb8f111e260d3c94c46258c4a611c78697e727263c3c0f78481019a1dec78a8061021e3c2c045984501fa127424b849f1e423c6c79181b70c4e1ce43ab87d30666217cbfe8e7304623c4c94c8f108c4b043c08986251e32127424b855c8c4b3c74c238f0d2fce4e4c78781ef090201840878f0b0116611407e8e5f1cc260d479184a109363c8478d81b7105a0ea406191ad0e721da48c791a90fa617742f0948502ea5c1c2238441066a0ce427cc4f90c4a4362c1ac1ef0902043c7859845003e07ac2ef876f285e1f1c0db883f1e420ea4bf5c4991e354e4e3bd8f1527263c4c18597eaa7271204c238f0d00c2043c785808b308a030c8c793931e46613c24b8f192fee3c440199834907f120406683ff107e6122c27c10f1e16022cc228481308e3c3403080c3231e4e4c79191ad2352033407e801f00663c6c1298333290a3c8424e8f191e3a177c1d491ff07fe6126739841b01054e4e07e803309423c84c2494848ef7043c785811101fa00cc1ae877b309e463cc2b84a127263c82c2bc77b022604449e6866d0ef54e4ea428337272560fe22785710aad6096c1f9824b0ab550c78c58538a126092c27c77b2fce043c78581b5308e3c34030808b02260444c2280c330963c8478e848509063c6478d85091fde5cf2c25c4871e391dee3bd97e7b06e3c729c9d84b1e1d1dee791810f1e1606d4c238f0d00c2022cc22877b309a030c8d687ff2352613c27893931e325f9c9d08f1708365b34c28d80f1ce54e4e278810f1e1606d42848f2127263c7ac27c10f1e16022cc2281b5308e3c34030984d0e721f4c39b9175006a613c2ef8f192e7a105478d84351e3a505c78b584f86ba611c7868111021e00cc3d0984b1e1e4f6c17a815cb09b044408784950926123c7908f191e36448cb9e477b8f421dec36286c702b91dee0878f0b036a0d74c238f0d0226044400f80330d5216dcc258f0f03de0cdc3bd823f04aa08423bdc0fd0ef6463c0bb584b8696094ac23c465308d180e2fe86030d5161261998252aea31e840ae86c52ea16116c248f23308a17ccc228279006608a2c24d84504f200cc113828d1e2a0c24c2258478066089ac22cf0d04fa3c441448f1504f2460401382831e1e09f478882891e2a00d400f802d2ad20d14a2652aba5565212c1fc49b27395fa69b88f1306165fa2c0cc1bd2fd60c2c78a58058b3a121c40191730b0d50de99b8e730b3a121cc1b84351e2e5ba48b9871b0ff2161a8b9c1bb036e06f47848f0b22e63c528b3c7a102b10a1e02e806b0b3a121cc1b87a1235a1e7c38f87db2dd260149b88097076a125ca1b84f108320a1c0ae85eb003e133cb4b428780ba1674c1b87a1286e13d40ac8f0883fb60fc8d18f211e3e3c8c0fe8f0f050e02342449837006e0084c0c84132e1a10e478b8e7300ba131c0ff850d1e124dc40dd91672dd15f062448f1b1f66601431383a72f8160667918f0f019a125c2048f1b0c4e6064c21c42f1b3160fe01b84192e7a609420a8f1b307e3c8ac20c1f51e1960fe24e8f21090210e421a8f1f1ce63c5c968859d074e218c3ee87cd088607dcc1ec6271e1d) (ReplayFast.packedGroup 6 0x5f9ca0191ba83e307c478880b71e3208fc79185df066a1e8417a886b1e250cd605b8f1903d63c2407e828f05263c3c78a82f90bba498a11fc1f11e2207ac78481bb016e3c6427d80b91e16611407e87a1052a5f9c11791bb05ea0be478a839501f60de40bf81e0845f02e47858033011a08fc78741f1afe6482c0f58f09037602dc78c84fb01723c2cc228033046207c42ef8f23045e0234787829b047f062c129422f83d63c24c2281bb016e3c6427d80fd26e21f020f8d2df2e6e100a05cc0b71e32550c05c8f1503e23c4411787a1241607ac78481b30116017cc2280fd0e621d5411f82f507060ccc0bb423f811607ac78481b303e23c4490580b7066a3c6205cc1f11e2202e478681eb1e120be411f41f183e23c8c013802d0f420a54bf3920d03e23c8c0f58f090366022c05b8f1900be6114240849b09421ce478d8f211e3a1f1c1d484fb105a0ff211fd20b088e02dcc2a422fa41607c479180b91e1a07ac78480b71e320a8478a82f92a86111a0f8c0b91e1a02dc78c822f03e202e478681eb1e120a4c78a82f92fce17820f8d7e7016e3c6405c8f0d03e208bebfb8f1083e307ac78480b91e1a178478982f91e2a5efc05b8f19092602e478685df03d605c478481b30116017cc2280fd1cbe398417a82e5023212dcbf387370e72465c8dd886922ea1f1c27e97f70446005c0f883ff0ee2569205cc033017208bc90592011e2108be0b880b9045e00cc11f8446845f02dc78c81eb0066124c791829f045e0b94184c4cf023102e601980b9053a0c2411340b9afce3c542f98f230172178605b8f190926111e05b8f1903d63c2404581b3066b03f4c2291bb029713dc78f40b9816e3c64791849303d63c240d9808b00be611407e82f5066a3c44905973f0e623c3c3aa833702ed02de3ab8e730296176c05c82f503d63c24c228035004e00b43ac8f0d05f23c547898447016e06ec0d9813d1e423c2c24e8391022a045c9aa938f1e1e3c440f78231043a462438d85e100f9111e0f58f0901721d647868f1305f23c543ab8e730c4a052c2ed82f5308a1e843b4844710d63c42223c1eb1e1202e478982f91e2a0e440a5877b0bf617fc24f9845241618942ed87571ce608c4a178f0f03d63c2405c82f91e2a1da417a8035003e009c01680330f420de49aa94b11e16104404584468ef7611490586250296176c3ab8e73046250bc78781eb1e1202e417c8f1505ea1e2c8b4877b01160e14bfc478bb05a3c8a3bdd20b22d20aec007895d0f151da614982991e223c3c9058231285d1d662fc814a8eaf10e400f80808e5f3c742438f208c4b052c78e8489044317c4791414b9e3a00d40a58413083607ac7848027005a60dc3978f210c4a39cc9b88221018206e40d98f151e164e3c78884351e2e5ba439287e30e9612c42a88fb28e9719bc338925f1e451d2601f92550aa23c6a110c035029610640f586251ce64dc4c1b84f11e1203f40a4822122221224390982f1e45189601a814b0c491cbec1b80350296104c0f58f090376121c11084391ce5088601a814b0826106c20c84f103d63c24c2280fd044205243e0911100065bea110c1eb26e1053e1a28f0e829702e417a81eb1e1200cc06f80cd045e3c3417c8f151f123c4a05cc1eb1e12611407e80b90902127424b8f211e363c740dd808f306e46ec27a8f1e81733c7401a80b90826176c20881eb308a60dc78f90f71ce608840a59371085e3c443a59111029e45d43908f0d00f2001c1114221806a02e42088f1f03d661140a5874b22224dc48ba842f0e420ce43018f0c817307ac11091110e4243dc73980b91e1a053c7888f1d26e20ce690596e92e1a3c5a0a7c033029e0a4419c40b9a1ee39cc11091110e421d2c8ba841b308a180c3978f110172053a397c1eb086a4dc49b18f1c891b123403d460384625bf4246c0070435088620d81eb1e121cbc78a8603016e03040dd81b3029e3c847858f1121ee045408b8e73091a3c34118814b04423c720a5c1eb1e1203f42789371029508860a78f11308a00d43d084190bb63fbc1108f230ede19c43f1920e891b0a74246460383d63c2407e86028e5f07ac78480fd0372180e0a384f9a1ee4dc4739414f83d63c2402f984501fa00d427c829105260a3c7868f151e1e06e4046814f2fce46b22eec74927b513e6013802d0f424832246c1eb1e1200cc0dd81b31e423c2c2a781150c0608a219cd8131e4618041144335852200ccc14414f8e8e46fc0a7925727b508fe17a822a83d7611407e8035021e3c2c0458335067207ac791829505420a6c14f8f111e2a3c3c786920b066e01842ee823f1e32614c79098251e3652142469184847f0cd40f58f23053e3c3427c829b1e1e007c06582951e221cbc8b582f50f42057419a81eb1e460a7c786829b1e1e07bcc22801f052a3c44030810f1e160a8478a83372416044419c808b022603f401981770eb2463c3be80c3047e124412a8f210422142c93c472f8462609a27cc33503d63c8c0878f0b05423c5414d8f0f066e0ce407e84f90ecd17760f58f23022604449e641eb86720cd40878f0b0116044c088984503d63c4414885dd0eae1cbc8858f188e5f3c3403084930e5d1d5e19a81eb1e220a4478680610672043c785808b308a1774c26872fafce1cc22eec10f1e160cd40f58f1105263c541478f0f066e))))) (q (q (q (ReplayFast.packedGroup 6 0x1743d091ad237e4f6c17a84011e460a548f480e111020e3cab744019e22111c1488f0f05063c74c1b90f71ce60174164808d235a46fc9ed82f50736045c03580110f42100478d809701c20a4c2a4cf15091b0be4c0b44019e22111c1488f0f05063c74c1b90f71ce60174164808d0e721e94c1d42c987360a4478781ef1e263c4408b806b088e1e84060983905260e3c07091e905a20b2404b8f230cde095478d862726d90e6e1488f0f03de0a0c87b8e731e263c74c1b8f11022e111c02e80df0902127424b849f1e423c6c791839b303206ec784439b8c4e023439c87370f4a1df432c96af0cde095416642919e263c441cc93fe822f0e6c78c844721ee39cc3d08f1d306e109424284011e3647fc8d487df022e3c3c04a921524263c3414885fb0cde12c4a2192d08523019c78490f71ce60a44387828909190a460dc848c822f3c6422390f71ce63c742008f1b23fe1f148ba8291022e3c3414193db0bc21c3c1d5c2f507563c2208bcf19088e43dc7398f1d08023c6c8ff87bf0f9a0e6c3d0811710ba3c8a148c4011e363c6487b8e731e3a10941cd87a10a923c341489019022e484c168860f12463c8a2a4c44721ee39cc8ff87bf0ef207bc141870f23d23c4c79198392d5e0a4c8f844019e323c7424290f71ce61094c1b839b088e017400887a1012e484c7868549300217ec78782d123d23c4c1498f231e2a60e4c0691a9237e100442c84f102bf0bd417c815e8bf71e8481d92148bc3121487b8e73306e0174789838f1e2a60e417c980d237e4f6a2a4c39b0f42025c9098f0d1e32111c7898549058a44c41c780290036019c78a82111e120be4303832911d5152633e8f231e3a19fc34086f921ee39cc9ff8f0f23d61524790439b9e32111c87b8e7301be12041cd85fb300247a41688f231e3a19bc2f08f0d275a183c30385ff1e36126479091eb27fe3c3a2ffd0f71ce61094c1b87a123fe46a43ef84b52e5212c42cd8f1708a20fb42be81e68bc3095424090f71ce6099c78791eb03de17822fdd8012d8d17769d6915d0c0e5cea1cdc0df0bba0b34b63867f0735177613980df0bb917869b68f210c4e5faa2eec6f90d020b441cdc39b1e2513f621297fe891b0e5478a44479e3a60049ff980123d23c8cc158f0d0bbe3c642ed8447266e3c6c87b8e731e1e189cc218f1e88f3189c247803f08563ecc1d387cf2f86170c93b4447883660ac786980123d23c8c14587a100d610d478e8f17088e485423c8f0f1e42023414344798f4201ac90a8f0f21ee39cc01f8f1d306e60ac78685db091211e404b973d01c214241499371272e01e223ccf1d0f42481cbe04447893a125c7908f1b011e0a1e21a8f171e3e106c87b8e7322e60a1a201d21f177507fe0ff82288673605478443358f961e22187c01122cd08be242841d249502de78c8f0d04fa018cc1b84812fea3c8c24d84a11e363c8404783a9105a02dc8d691a907fa13cc78f40b780221e840dd8f0921ee02dc73997070f8a1f1c8ba8725045e12320fec1fd22f90ade3d0849d056e0a4407d9018856f127478882b7083213c428491a31e124dc419c871b0e8608ac11482f5053a05340dc8f14856f3c7c2179837006e0e8c1d683b51e2e3c6c24193b12cee3c3c79186712f8508fe118827d241600443d0871f237e01f43019371045f0bd40ab41f1875a482c25a86712fca3c8a0a1cf17007e10bc118874b24aa3c6c00cc7250e461e3438d8743085e08c413e920b0f42125cb9e92a909e23c5cc028f210a123c240f58f150e960aec1c2801902864a3c9ca414383661d247854019807e1c6c8c4871d085e08c413e920b00ba397c730829905423c3c791808d22d612243cf82b7028600620f5cf09037246520a5cf1f084e4674a328f15061e3c249b884f7037211e208bc29f0be6406205cc3ad2fc902de00887a12505004605b8f192a863c7411f814b03e23c8c11780111e425f9c08b80b91e1a02dc78c81eb1e12017cc228027005a43dcb4a882d1ce63c4493283350f8a1f1c8ba87250c0604f403e4335816e3c6405c8f0d105a00b401381f11e46004479096951e2208fc87b8e7328c6176c0f58f09308a017c08b814b2fce08bc932970711ca3c6a11fc1f11e4602e478680111e42009c01690f72d2a39cc1188f1083e3052c0088f21004e07c47888f1d022e07ac78480b91e1a5f9cc2280b71e32177cc0e8f15005a4e241ca80fb105a1264b6382d127423c6c33787c51002099cc1e865883e302dc78c80b92fee3c320a5c11701723c3405b8f1903d63c24c2297e702963c8c2ef981d1e2a0a4c788981b1e39052e08b80b91e1a07ac784984501fa0a8414d8f151e1e06e417c921c822f02dc78c81eb02963c2205cc0111e42045c14b8f0f053e3c8c046984505223c4490581eb1e12017c14e8f1503721ce43e980b91e1602dc78c855110ba3c6a08bc0b91e16045c01a801f004e00b40198227045217b4b4b4011806607c47868011053a60a40f88f0d002207ac78481bb016e3c6427d80b91e16611407e97e7237602347878345292d004678a80b71e3203f40f58f09047e498c3a687c70e8e07c478681bb09f6017cc2297e723766034008423f83e23c3417a81eb1e1206ec019822b2fda089a0f8c1eb1e1208fc17c81f11e2908fe05b8f19047e3c8c2ef81eb1e1206ec27d984501fa) (ReplayFast.packedGroup 6 0x38c06690f71ce601743cf91ad232250b438d91bf000e13c403e821d08360fec2ed84171e31006600b8f09016e038c87b8e73011a022c05d8f0f1e1622143b6401381f602da007c0b721ee39cc118807a800b02dc03d800521ee39cc00782313082050a007c0b701c643dc739805d002e3c2478a81b9001e46b48df87470f3e1c6c06680191e2e051c78682f9283a21a430181451e3a176c038801309fa4f3c78c84f124b9051e00280b7019651c2007c0051e2a005c78480b70196031c008808d011e003c7878f1b03ee5c5c78b814300321c6c8c4814528e23c320a2c2f90435050e05b80cb21ee39cc11882271e19006605b90f71ce60a1c18140059e2a001400c8f0c80f703ec78840198032022c785808f1e36023478793b11e2617b436383050aa61aa200cc0171e1206e405b80e3019643dc739805d235a46a478e80191e2e4fac9d18f190bb608ba00cc0b7018e03140088f13060a0c440fa9360800b0bd400b8f091e2a06e405b80e3019a43dc739805d003250741188f111e3a01ec3cf91ad232e1c6c8df800500265ba403c82231e2e10942ed92a91e3101ee05b8f1d002e3c2407190f71ce602340068f0f028e510c8888f170e425ba200cc4f9002f02dc07d8f1f21ee39cc00b842f1e39005e18780171e3214247908f1f21ee39cc78881431e1a08c405b80e3047e1f7c78e84870b3a12bc25a81f125a219c478b8f1b1e460a1c2f88018802f0c3c278807b0e361ef40a28f1102863c3413e90f71ce608c48c480111e3a12141fe801704360bd491e4145a1ee614203dc0110f42055c87b8e731e22050c7868231061e13c405b80e3018e031400882f50d92051479085031e3e109c03d803f03fa440c9b08f16828b09f487b8e73046202dc2488303105a13f43018009255a1dba0a1c0110f4211940ab41178a4a14c469440b7816e3c6412b8117093a45cc7904117a1ee39cc14b9371016e3c6487b8e73022e052c786823104ae0a5c78481b91e2a1e8403593651e1e050c0af871b231245ac0a289be852f050c187415f82863c7405b8f1921ee39cc08b814b1e1a08c4905828700fa3c5c20d83ad0821050e78e80b71e3201ac87b8e73022e052c786823124161e8414b8f1526ca3c3c0a185db20ce462438d8f1f2fd249a20a1c2971e2a095c78e80b71e3243dc739811702963c34118920b02be3c240dd8f211e3e4dc4217807d2552050a0afc2971e2a13c478e815f016e3c640a58f0d022e482c87b8e730a123c7c79097e9085e1674a1b823f1e361f7c25781f125a10a5e12b80b71e3206e40de833884af3c740af80b71e3201ac08b814b1e1a09f487b8e730462482c00887a1053e3c3c12b8f17007e10ac14391f90e36023c00791891e36086c24b82f526ca152212bc29f1e1e025478e815f016e3c64035811702963c3413e90f71ce608c4905805d0f420eb412b91ad011e3c6c24b936501c23c5414d82970bb620bc7f2841b22010a5e05b8f19011e3c6c24b92a884af0a7c78780951e3a02dc78c806b022e1e8414b825708264d9407084111e2a0a6c4174257852e3c740af80b71e3243dc739811702963c34118920b093e125c7918f1b0ce2023c16484150bb6095c8b48f14859313c408b814b1e1a09f490590f71ce601740af80b71e32125c78d808f0e72200c118849d1e424e643c48f1d093e3c8c33882bb070a16242cd93e8853f3c740af80b71e32045c0a58f0d04fa43dc739823124160174046942f274a46b42ed88010e3e0a1c78b83ad052e4cdc9f68f1b1e46189c8de4297a1ee39cc08b814b1e1a106c11f4287807e10acbff425782be045c0a58f0d04fa43dc7398231241600443d0886905ea12320fec0110f42055c1838f1282bf3c74c258f21022e052c786827d241643dc739823102be07ac78a80b71e3201ac24484831e463c6c04b90fc82bf02dc78c80110f420564284872e816f3c741fc811702963c3413e90f71ce608c490587a12fde02dc21284851e461c242ed815f1e1e025414d80e100ce3c240fe886d00ba1e7c8d691f924ca1c6c8df800700fa050410d41fd837207f478a415f82963c3487b8e73022e08c413e84852416109438485db2fde3c8c1fc80b702be5a9c78a41fd836606ec7858f2124be19ec33c854b0df1057e0a58f0d03de023424290f71ce6109408b827d0462482c02e80110f4207f48d69265237e13c40af821a83fb121487b8e73084a045c0a58f0d04fa08c400887a103723c240fe821b0ede462438d96fd0012056427892ac83fb06e41d5414b822e43dc73981fd04f20a7c7918f1d091219c41438f1904ae052c2ed865c829743dc7398117241607f413c829f1e460a5c7878f1d050e3c64244808d02963c4a143c2871e3a07f414b8f0f053e3c8c06f8117241643dc739970d0bf23c5c99b84791e350a1e0fe8279052e3c3c0fa8f1d011a034403480111e260a1c78c838f059217dc1484287a1ee39cc2fc8287056e3c821c7d0f707f210f2164c06900223c4c0fa946506220a46175936083fb3c7408b90f71ce607f478c84852746176c2f98f23050219c412b865c83fb17e40fe85f90f42127c80c41179e22045c1488f0d0bf24eb2148cf1d1e22045c03587a107360a4424484831e463c6c14a809701c10a46164839b05223c3c141808d21ee39cc7898f1d306e3c4408b806b088e)) (q (ReplayFast.packedGroup 6 0x14462638510a3f338242b08e3a8a2314442aa4a519cae18cc7254a299452294c3198a5a945318e43188a508513289c31c8a28850b0a2414290168a23131c9a292cb0a2147c6960906884071a843538202a3db5d242ad51eb8d6e328a8f4c57b2521476e31e95989e1b18fc78651cf865e4aca8dec56f259146ee225979a84bb18dc12e45e78d66179a8d9c56d2e5946b624492229fbf00cc7ef51a38aca4b928d0c48b281d467622998208bff1c0c2ff5195890a4a128c8c64f2279452e135914aa31f15b4bcb518981ca5d328c2c03b2ec946061499180a2fb058cb85517589e64fd2012c031004945ce37e950a8bf706a42fd516b81125d1222dc4bf08b545a6b549236a2cf1b24950514d80ca5b9a891c4c72599447e1729688a21b18cca8e50d98c8656b2036c06d27ad3f7e00f8fdea19f0b6c8d050cb8ace5822862c63d2b55009600e8024a16715c4b4f50a5945a5922231c56308c5428e2dc93eea0f715c4a5942e385c6551a833c59d20e5419607992d8a07703cc832501980aa453277cc1b32ead3bb612c975885370a6c97649af8d3e5182496c1bd125907c60f889af084e108c20f8ef083e307c4776842d08523be2776d0a3085e3bb20f8c1f121493fbe83d90829fcb15dc32583dd08e93f8e380950a9f730a741164f818ac60f2429897709ecf14fca5391589e47158cbd5450f8a1e491a790c64925613c7e0a0830e9e3b1aec9ac4f1b8afa556278cc219046d08760e2821c86070c0ca334f178a9e145278ac0a30c3d3c4e16a913a9e231abc9844f0f9f721b42786c5672a250a5e35782969e170f1cb5d4f09828214847c34e8b823a4c2a739c5af25b539861ad863d1081397e29696369b030d64b6a4d7b86b221026bac569023a51ccbd24d7382823ca20f8c1f1216535ae260952524cd07f638181fc9a5320443f285c70dd64f52578d04b1ece096482d4aab9caa396c32a8e58950743140ab4a818c6619045fb417d8b2e05f2523c35b013615ac8678264937f1ab43578d7492bb16fc12949578c2a028a4a7cde50a72290a49dd4931b0235cc517852b1bb5248e26093d9125e163483492c308b6042434783af0a224914965946d05c254ac99b48eb8a2a041cb2148e5ae7e08b414e834883ff0c84191829d03fd2216b9f92ef069e0a74436c1c9070121ae1bd905090d3174c30e485f8986253a42ec5af0735143e25f931309ce015c1f8803507660eb42878515039e055c9218fc890b30b64ae148438dc20b5442148478dfe0cbc923483f80860f2cba0809e905f1494a19482da3b22d3a400c51b028d1f4e6b58d7b078a36a23e7c4b90d6a4c2a3e5c029003608423d0c5f32e611e36be5895702a64dda3c5c78b15060d44540478b86ae0d4c555478986b60d645f8478186b60d545f2477d80d65a2a3bdc6af26611dc612b893b11211db677884551ddd1d2e49a8fe28e471c8c3a58b7e8ed34abc2084759804200cc09b475781964a523a5d3a90e460f0c5b94749825e04a4a14472f80ae4a02391d44b27511c3e37097188e130d7c68d412789ae049a32ec05500a206ba32cc23d029518ae1e495d08c4b0434a62433b8c564f1c19d460385b20facb1346018c7e18d472345ff8c9250322fdc0f30bef013c05745e185be056a2c4d2af0829152e1ab826505620ab45df4549899e133486f4507acfa1aa227ed53d0b9513e62989540891b1b841aa954088f315ecaf244658c8e1c0486544478c664f12200c35f239d0eae36882b523b50e6e1e48ff8871f1a4486a43398dea11fa188c68d0d1215a4984430f8daa05a43a78852860b19042e38303aa022062164c2d90b6e570a15bc2d906525c6c1d0831f00aa4eba14bc569052d0a7e158976c852f04749844257a366095c29c853f1bb50a1e523977c84af46cc70791b30a66378a110c221149628dc28d8a40847f5a1411f8f8102ce3a7211fc16502c63a2a110c2212bfa28ba110c5312921087688c85988437036c11441fd858a0e820f8c9af08563bea0f5c1bf03c5057e31c85af0ce645ec2e2414f897e5b7a0a5c6312ae9050e170814282471cfc091414789720f242b384d882874c440a19640828b0f042e54143abea5252060c3572a3d02de00f81292b1901ee57885690aca37ba038c6f50de611d200cc64f2cd1005e31e86550b6a1e02009c487037a1e7a008c2a12719003e327857108fd001e13382ca800b02dc07d8f112442005c05b80e321ee39cc0028011000e0c0c2438489001e3c847918f0d03d63c4cbc68f14800f004c78890f71ce608c478680070009004e00295431e3202dc06698131e4617c48f64011816e03ec00282f5000e3c3406080171e1202dc07190f71ce63c4411893710ed9003eaa18f1921ee39cc24384891e423c8c30082b6800f07d405b80cb0452604c78e8f23090a180478c4005800a604400b90f71ce64dc4002800707223c4a003c0131e22003c00280171e1202dc06590f71ce61e8400c8007036606ec7858f21060601c438d918900223c64bf78f23223e0bd41bf916b029d004605b80171e120c0c0dd8f2103663c2c0078005019a031c06290f71ce600442a7807b02863c5c3a4867104421d2a0a1c059075a00e40f69103043a141c2ed925c80f702dc18190f7306239ca038c0b70606038c87b8e73306201f2003c0131e22003c00b8f09016e) (q (ReplayFast.packedGroup 6 0x174c74888af12be254c35b89590da13a46032806b087a174c015801b00523a44b284959a1a6256274ecea705f23b9a744c9750056019c03281411d1225d4296852112920bc499648d192ea00ac382868f1d3a23444af49af80ce01944d78ea69d3b1a3c015806700ca258429681411d133a9c1cc89ae931304747bd497d873200aa4bac893132600ac382806700ca009c00d823f128e077409b85750df222bc22c884b10221754035806512a625641e0843c92b352044ac48af8aea2364457861a928f00ac00d806700ca08fc01381dd0e0a04dc2ba86f900d601a401481411f823a74118843d255a0f8413982109283148481e491580ce009c00d8141023a04dc7c348d1805607744508067004e006c9bb8949112204dc08e8f0885670ad4bc842a9841a188a13ac56f264d07ce3d895788057224c459802b122a035c06a80c7003600a4a649409128e0bc40f093f31d120ad4468821126ce3afc0f986112cca25f4333894083e7251c014802b1166532417880651d7e3a5444980d5018e078413a819f1d0601040c7891501ae006c9f98e8905660ab404e872b237e01a475e82b511a25024108936712ea0aa4198861b13120bd42ed937104460d740f990330dda50f213ac02b0052006ca6482f11126251c06b80d527e63a244689409018e078410893670af206bc13a914b2cca186c94693709d7f224c4a3802b11660bc406b80d527e63a2403489af046205847ca4e8980ce01947678955abce3e824a3c8930056035c06a806705e24fcc4a3895513c3059c0b28f7e92ab019c0328966928f224c014802b1166532417889550036502406a80c703c215e448a82b511a208449b38947131218441958fc6928f245445982b5112614b429c8ebf2626251a468c8b3122a0ab415a8615041a23424d7c06900ce5d7c7e7498b8caa476a44cd3551131250603480651d123af249fc6b30c62195478748e38c7e3e0246dc6152ca11c5628f87150ad24dca464c63f0b5e4412463c351241500ae015889291735bfc7eb45a985b6589226ec06b00d2019c4d7931e8057262c4c984dd00560bd406a80c703c24e4c0ce891501ae0e0485b91450282258226ec02b05ea035406381e1272606740f48579271a532406c80d700d601a4032868f0b520e0421e86f90ba65944232938b0cd2403c29c894a8057035406381e1272606740f48579271a532406c80d700d601a4032802900561a3c2d4843d0df2174cb28846521ba4e2c12690cf0cd24a34b2d900f0a72237a015c0d5018e07849c9819d0352046c0f48579271a262c48a806900ce137418e89af27f65bac1ae86b1005614e42968938805700ac367884b10aa1f943d8838926f61bb437788b909c25e941e088c90ab6155c9509592917325044639505041a24fa26ed36d11c6237c4f086cf0972212c42a87e50f625e9426e85670782236c950846511723f84478539380ce019411f5145a28a24129c6c0d5018e019c03281e1026608fa46bc13311ae5d9a4c5d08f131653227cbc6bf0db9262e06b8619018e0b4448a80d500d2019c1c0898b11ea22cc15a8f96a6ef15d42d549838c66260a339c6310caa19ca9b9c51f20794dc6034806706620b64bbd43478d520d1cbaa536d8d6a1adc471536586a60d5454b53638bae188a41bc059257d080e14c82028ceb575441b8674a6b315f427753558ad20474bd25331aac252c2987d613185e147c61150578c4e415a984c09329394b963c3825c9e7b02240478f3ca5bf024c90752db98b24b5e1568d5aa33b189c8ce52d18d921454a1086a704ad4b3615682b518ad37e635686af1bf147ae35a91eaa3a7120c22a84af23a60282964c08d0112023c7a952b38aea13ba958d0c109d946ae1588b2492430e948d54257924256ca110c25704414ab694c9058a357018c24991aa9fa713cc7e952ab86b2534a907c6a91fdb133c266803887770eec1f549358d46483a3a5c9350e963cb422e8feca543193c8784b978a3e14c45cb5299a0aa13dc7e650b1890a122424190b0a52b2ef459682b116d14a3e244867109690b3e07d8395059d4a162b686fd2c5d4a0e0e285aaa4f31bf42d54a758ac629d28b7c6e11a1909060f7828304813e8e7d18ed0a1af435c8b7831ea403126c2275199a32a4b5c95d518b81164662650c4f51df106360e483430319322e6b38da5078e3702567d201156927a68c590fa93c715ac2b38ace93c3278464589e90a3e278a645c5210a7232824f0c9e1191614b464b52778982133c09b5269891252b2932ce0b0a6638f2186d6790619498eb5f915306f5497e1e890b2a4bb444c77c525785be48f27a8c08d01123d4290bd1a1242e5c1a8e0d54b0aca4c3a894c5670792537c1cd447b88f6470423a4c1d983a371c3218c46983b190431f8c1c8a3b581462386371c8910c628e91290f9210c292ac7690c091c3e35686390e1d492e1af929b2dd9490e35693728f2f0d7c3cb920aa46f12a433b5223803a5d6a3b2c0e90ec93e0e74681651f0548861bf829329a1487e0a98118a3175a94a1040d181a259e48c5521980b2175c90c5201a4022b2a8c5c6c923165f323b2c4550ec9487625f93468ecb120c3b251f1a3e224ba8f2c56523c9484e1af91e4a41f0464a14520d9cb62f0415a8d5ca4170d7c19e520795e615946f8520186be2aa28ffc6a503fd) (ReplayFast.packedGroup 6 0x4662847c133211e5152196ccd71a36451c6c6832d293d451e66b8a21237e14b48a351bf85aa08040a09147a28e36228cccc7b0c46335c6c88d7f1a360d448cc957f2995466638083510cce3664319886f0ace4a246b75159a11e13a28aac70721b5331666b835515b91c268a28c65228a1c24662514599ae0d7c63d51438d5a4842898d5f328cd35ce04d8d72a25712743b451238aca220a882c80f1042578a87ec4bf1f01438e48284e8a1bf437c2b585651ac5437e56985631599434e27684c5098641fe105907d840e00e27b1c5f30bd25dca7afc1c102b93bfe06680dd03c1115e22b8eff08aa114c7af4effa0fa11747b04027804e3bfc229845d1cfd115e7b1908908ae41fa7dec13326b2515402c8fbca19f04ccb5f4f1386be450c7894bdb847a1c62347c68f198a0d5c5ed508f8266423a860c029064d424635186a724a9423e35395f6a117519c15695f28037006c958503d80364c2280cc01b25a13fe600d92de9fdb006c9074feb80363fb249ac01b1269095e00d82569fab006c9984fc780364062186c01b0619034600d80d090bf006c42f42c980360b22312c01b0c493e8600d94289f03006cb14474980361d223c6c01b0f19141e00d85068c07006c3014f7f8036607a7bdc01b26c10a4600d82909e3f006cb8b4011803600421a6c01b06993c6600d96969e13006c97e4ebf80365ed2748c01b29613a2600d957a8587006c1614a8580365a524d7c01b2b3d264e00d9406931f006c891497f80365ae24bec01b2db1247e00d891e90b3006c42c436f80360dba4bac01b2cf925ae00d967892c3006cab4495f803650aa4acc01b131d254e00d92149297006c9c4494980364e3a4a3c01b23f5250600d92f89273006c87e4927803644c248ac01b21bd243e00d90e281c3006c0704039803600e2482c01b218123d6411881c91e74d9cae348f1856a238e1ac838c91bf0f2450748db838e0c82459ca85156e0d6c5f448b1a1de571a457c63f0c6635a2451c5690ace2b32450c30b2e5d2266323913c9127159c1e488e30d161a344988ff891233c34a4c488b8782504a403c539100d21fe3208633180d21de29c8296905f20bca11486f8d6e220a417d2e51031201e78694ba8edb026c0cc468f86a60d445f446678dbe36622a4c52d144114366c6832d8a7e28820a3c01b0a9104fe2b783bc80e7082c03940d5873652fc0a340c79fc257148ed4073803651dc98882471fd901ae0df819d03c101a628686c70831019e1ca980280cb13ec8cc405b803604bcb3f402b820e0562014d68702b1009e3b68e7a803700ac02d832f027e249c02d908f004e006c015805b0dfe491c3088069280a40a2013d4c90052009c449402980b6423c47a40278282016c308897f116601a403392348037006c015805b065a160434780270dfe1b7435082f312d6035406388930a66149c0f181331271009e02d832f0055006e015805b065e00ac02d86ff004e006c01492470dba1a7c350869d0d7e077417981370aea4d1c37c85d7042201cc139866721da224c4b0802b00b6453c03288b1128e23c2032c06b00ce4a640328671210613dc7ea406580ce019484546d38b6a528a2e9c565277113761d283ca85fb14b478f413d8d121a4c98540d98c9648fa02dc05b1165030e84290290bbe424a02dd4c9112604f406c85d312d6030c417884b0fca149402d82fd09ba237c2b9889889bb019c0a08fd712fa26ba17ec0d5018e3faa09ec0d90186016c2e988f312d62244293856f0ae6252448a88a081b3264c061805b0ba625ac449896111ea1b4c429880901b2160434740d98a7e45642b988a2818700ac19493fb2dea264c01583292dd65c6c02d85d312d6149408d897f22aa212c3f2934d1296139409e405b8186016c2e980d5018e0bf406184dd01b2016c2e980d5018e019c03283c107b6201c848823e900f2244445887f0c7e21dc35b937e8ee35b8c42540d9add6036430d44dd8ba6030c02d83e101aa031c17ec8d703c504f603580650879030e06180d98c2a01ca061c05b01b20bc4276802b01861754a0840c38d461a7c03580690186186a06cc05b00d601a41f082f100e613a430d869f0d46030e061860481af1c0c45e40c381b2035c334407380561c0c00d8029282a084202dc5d301aa031c0f1807300b600acbc588f480e7174c061877100e6016a061c05b0ba625ac4c986b7129644ac2c0937480e700ac0348065030616a4b5e83952d51016e449894b0ba6264c02d896b0ac214fc01588f500e61684403811b2e3501ce015806b00d2019c2c0807309ba1b2498f8391121d01ce015806b00ce258419496f680b7174c4b58561132614fc35b90c72256212c428884910a61f943ba878f1012169448282d505fa01cc02d813d037a0802039c96b0ac201ac0328961087a0f044a0405b89e221bc243858100d6019c02d858b098e1ffc28c80c30d8a01cc0778f1912fd0e4e1c986f88f97191c98142fd85aa085c1b282fc8ba700ac38285d30f96505432493490aee236a3e5c5d30c2a1f2a2e9c02b0ba60ca42e9802b0e0a22bc4ac86f90c9a254a4acc02b0ba6009c00d85750af204dcb8d48af803600a4457821092a75bac30d45d38ba623d2468c539023a44a2457c06b00ca175c21e45d391263a24468802b12ea031c035806503ba169c872843d0782)))) (q (q (ReplayFast.packedGroup 6 0x29ac1ad8b1c998f50dc72f4c51961e0d6c6284aafa8ee2abc1ac8cc6a3e30cc4179820723e152467af8e5e999b571c66654859a6e5e94696547b8b42160403951f18e9247c269fd5c724692bf657e83591a7d51de1a88355158151ce2ba940ea64f28c42b489a896f74c9c5c4856316f5518e7028cef1a6650ec6165429a58a50a242fc13310be5d9aa30ca0b1cbe34ea169c1dd211d05f62c6817c84e309c4169544b9bae159c7045443a5863bfc227543782b65ccc26294549343159c4d05375898e1634a79436f8ae2193c23f847501520294224836f069936566ca97b126e936a66d48aed0ace2b8a6d4c5690ad6369a572cae51b51279664e852d13c94ebe7e881651da136a66d4856b15dd332697797b7070105ee85b92ef02f65c4c0704189831233242ac86a72be933260c4855a97bf33241ab835117bd4b46672856719b948d69d792d09bcf323c6fa8c25287634b26dbd2351bce36daa19cdfb0a722952a17ce010a7229626cad7b115d52a3e5478d9515812b0e9e38a6d06ae299a548d42f15220d5c561542f86b20d6c5fa542d994e14c464842e983160ba2522d7d7148950ae1ad8be6a853535c28b541da6860bcaa08c13311ae0bcc1f183d312e9503e362840b097e23ac9894ca99b92159c6fd4c8da81e32042b38c8c992732a42b08c92a81f158c2b08c7ca813351c2b08d3282fb05f426396592a99501e2649642a80b1a9cb2e53ef995e14c464c4c5d80b625d41794bc5ad325b245fe4bc3978a0d5c1a88bc2978b31741a98bc4a74b4fbc2b2856b19012df653a8af30ace2b9a53ac5690ad636aa538ca7516fa159453850c786b20d5c54c4d4b8c663152659d0c710aa1ec442584a5070e4e9406097d0925b12544964bd199662f343198bd0996718dc3208cb290db5914436912495032a04a868d4aa80718dc72353f5a7ea0bca9ffc53915d14feea989548a7eb45b4bf053ef953e158c5515397aaae2bfa9cac3c91a4d4e4eaff8c250c6e37d25d9c6df16252d969ca856927252d46690856b15812c9e5d98b3d164e2d4485f8b64a45748ac9bf445b8b6e1b1425f845b243a0f64283459f8afa04cc2cf939709d14fb68f6932ca7af2b742b58d6e9b1f159456e4c058cce363456e9793181921fe43f8c050c6e363a7eac5b70d8a12fc22d921d07b23f526cac35b17e53336666835106ae2f8a666cbf906a6333261dd5c71c6a350c6558c3b217e33ea604d3d71b2a18dc60453d78c6218f46034ae58ad2159c57253cf8d2613629e3c35b06b22c7a9e2c5690ac22c0a9dcc35506a6299a9d7c35106ae2f729d4c37b2fa641d29d2cd511c8e312468290bf847a42fa9d0c1073011393eb3181369897312c727538989964e224d7c90509cd16ee7e185bb135d4e6e7f585549bdb08f48254de9a586535c92a4c4b8c6218f46254db994b618dc4eb4da59b4a36e42b38de89b7b36f46f685631b5136f62b08dbca7331b7c72b5397898a24528d9d2c32366113a9cacb7b0ad629ca9c9c56714e14bf606d80c905992e9636f8bba971b2e842b08b8c97232e942b08b909c9f393c31b8c4c972f2e5c97e538f88ae2db28abca7d06b22daa08bc1171a6a147c69543e987d2455c87a538dae7a11da9c4c6c92cf54dfea728276a6f724542dc885893d316e44f44a8f86ae0d6454753758ace2b82968cbf306a6331a6d2c5610ac63692664cbf506a63322897d12f2b012916522853114612f660b8939a8f171e2c968835506b62f629b9c037004608429b8cc4f06a6341a907c6e1241d4db6a1c849923d9379e2b38de6a6c3509418e417d898e05f29aac2d906525cec18f51d585b247528f6c4c10ade47b4084855aa66347bc19153278ac2159c5be531f81925722988c4c10d51012602484eca6130d64bce46018c02372297ecb870a4a2e221bbc2e103120ddc1a54375863e0c8c1ba92a6a5f3598cbf152e5a4165f8a96fc1c7216d48feaf482f2a3df0b6418591ef02b1359609a923e839716640e5855a915f35944578d8e91b70b8446d834aa5a30d643c545198d4617f428c513986b244e26b2c8af0c6a3592958c45b07e24872956c5411b11253e4a7851f0a5a28e294cd2991c2214fc52152998a4a588a946c3292e45451e3709146a5135f8c3ac8153203149562c694fe948f190c523523f825a00e214bc4b9052d0c260c08308a46b158c2b08da2a42b3fac30152118dbe391a907c6df1a01482e0838322a3f70d64bb051f18c4a54ca8edc4c91f01278e08481369147228c4f18d5e9d1714e474551618792172a662c18305b616a403981d183a24cf2421c32d1b3d1e5e10580388a93070c8b081e28a1b0f0490e448d8ada4b82196cc7b0d6e188c286832d0cce335c6c88add198a12342a48d8d0aca1e5c4414549908615248f88d889087364435b91be891b2b746c886b70e0635fc2b488432afe1234317863f227a35ba421cd7f1b22593c56e8d7f0d6e52642b487e51442047427083c908ca35ba286c32d0e1231ec55686ab0cce335c6c88add1a3614346c691e50f2f18cc6cc450d9a360e243cb87ab0a1a21346c490c9144114360b89068865b0cb48ed850d0d56335c6c88c7b1b321adc2d886cf1096210c25b857d026613b41e09798a3b70cb463d86b71b2255fc8dfc6cf10a236648ccc6332bdd451e1a9951e865b07743848c7b065a) (ReplayFast.packedGroup 6 0x4bc5d882b5070e0d7497781f719ba50fa100cb7f164258e4a7989770d6e1b3c42587992bba340cbca92d105aa0d7c463820102e241a4a804d03ac7255225d7c6cd06625afc08d8b212c7225dc35b86cf10961f943778dfb2f4a58c470b4b7fac720f547254b2187aa2c763668b2093a7281c366833113a6331c69b49d3a8e6188a4bbc1e507aa1b3431194f30d6e1b3c425881113a61b341ea8b21163a53cc198963912ee56845a7d41307a20f7c1038c5c92ef1b7ca2c89771f3237242548e2a92ef1adc3678853101236f44bb8e29297a0d44a3d8d0296430cc497d8622963b53cc1ea86b70d9e212c4088b1d13a7508c4e94b1d8d6e1b3c42988092bf62ebc5cf8f23293e2dfc5a7882d8afe02ac00cc20b2dba504c00c820712fd0f56366833107aa2c74106882d1a7e379c59090bf06b21adc36788550f6240cc8ec97cea17f19149a489e296431adc367884b0d560d64bce87010dbe42fc2328b209bcf1c0436f8de706ae42fe31b886f0abe22f26f3c20d153134fe58e81e4905b1b3419883d5163a083435b86df1596379c3c5882d138e280431b96ee905b1adc36788530e9e0f5458e820d105a2b2c69f8de7217e18dc36f86cd06621e2c35b96ef1a6542fe5f48bed00ea04740b74de787aa2c740f28645269134fe35b86cf03ca2b2c322884b136e2c7c9e38637269204f45af478b8f16278e10482db2d7e551410789e296a324bc8da8eda963b0f5436680a3105b18541ea476d86a20d5c58e43d58d6e1b3419896390d9e21543d883d51bce34fc3b68d51080220b23b6ca8f0d6e1b3c425875d05b65afc232912500aa046c0b8943f25de0d748198a8f15822fcc5a8876d1a41379e4fa8d3e9bbb0d648194d3f87aa07925eed15f2e7e4bba4fac7010ada50521eac6b70d9a58e4367884b0f320cc4a7983d5106e274cae392350dbe58b4232862f10de4b4485f8de70ace30524e9c6b70d9e21543d8884b0f32571c69f89d313ea20b64168bdc87ab58e4a79832d07aa37729d4c23120a13776366833127510f56366833104165afc103812907aa3376a09897f00310f5636683310c9258b416d86b70d9e214c404884b0fca5844b5f81290236056c7eb8ddd2a025e94ab0432d8d6e1b3436788550f62214c404884b10220cc48e581332c76235c97d820b2d7e25d41e083d5065a5f4c9b38cdd071120de099883711ad53ceb1c8d50a9a31594a5e54918d9a0cc4a4854958d6e1b3c42a87b11cae3f8462a4deb9b4e158c6f5413d823a15a409e9760960f52fca4a4ae395c62c1a6dcd5691a012fe631b863117f130eeae386df0d6e30eca6884f90c6e36e4a798be2986f1b7c5fc8c3b0c6e13e253acaf308ca29d24fad0bf06be522461b49d393a650ec4fa55a58eae251a4d0c569134123fe1ac835715110bde35b85b50caa23fc17b85e4aaeb0d641ab8a7ea9e70d7ca4454118c6e5e4a68ecabd2aea5e749a08d1ca64753cc4054f13882a0edc27349e98b6e27a228cc69d0a3122761a88f12865b1b341964073913a01ca449c531112522c62bf88b0a51f03bc9474eed81ca3bb21c7c689071d177616285dc90bf472c42f52fba39650422cfd1cb0b3d46ee2b99322859f0a4c1674fdf8ae246ea79ec0351fbd37e60458f3c86831aac6fc42038682080a342c56125f5143e360850e8c5718fc315440186a21002188c685062113e62b084f8a4d30a0493454b78c6252da093c045024d111e36f8446871f1b8c1c7473d82ce1cf2acfd56f2e2944362b3910c869b55bc1a64e89aade3a22369c6b90da556661ad8c26ab035cccb51815a956356041ad8353156156065f08355152533761a89581290233d4b3a8cdcab030d4467c96752a952a2e54595750a5a55ee4ce835b138d1e263c48abeaaeb2fbc1ad8abcaad30d4437786ed19f234bc44993291116337aab0d25b28f63832aabc35706a22f82501c54114052a2e1ab8359133214b45454ab9aaae2ae41ad8beaaaaf0d5c1ac8a86a18f431c565835b17f95536aa68bf706b62b12aa6c35706b22a4aaa5cd2306a2337a697cce906a234ba665d54319960d5456255499aa2551e1a88d04a1231a7c848554386b20d445584ae395c62244576553d8c924d22a99cb0906b23542a98c3d121e1074609b803502125da40e8834ca3af1b1435291d712e954ae65e8d5708023422a8ed0ab20c619c4857536da3da113c06e934326d90fd68cf805707e9288e1e383c5144553a610594e8aa271b1420584bf2c855436354919f09c65b12a85d493268d54066ee8567190636bc0a08a26a9ff58445be54f388ca4f5a501c529140505160a288d689a71aac2d8937d09a61c2a64accab0ac23252a72ca0b1a625cac56354d19a6232547018c29217e33aaa65d25b05b65afc09690fca3af10343024f81a3ae131c7c054c99bd6159457654c59bf615a458454bf9c72158470254bb9bf6158471554b38efa3e02a58cc8f0ac23292a56c86f1949501e01a840d280d528eb498386a93b3814bb08b12a9333f8461649f98dc21a2434986df156233a474589f8a92b12944374c9d87820f6c64e93a52a5a1adc9be9397aaae4e5c2b58dbaa9270f8c1e98d65120a51529dcd1eb1105327635588411106204c34586b50d6e171464e44ef89ce4ee4277547788161b1425f88eb26314ee62618d649cbf0d4c5974a6ba772)) (q (ReplayFast.packedGroup 6 0x1ec410a82171cae0ad4a5142178156193c92d820b040e3174a989752842b1adc71a82b523cd080635b86cf10aa1ec4a2d8201175a370c6fa8e430ace0ad4437845b070d080635b86cf109638147868dd28277051458e4019828a006c04086b70d9e1b341988351040204ec2bf80ab042a006468042158d9a0cc400d82150156193c1a886ef0dda212c4089329078243c46dc96bf02360cb42e34215815615fc00c8d2e82771b34198801b0d6e1b3c0a286ed040202041a886ef10aa1ec4428877502762eb44b8896f1b8637d44b98e431a020ad47cc96bf135212ac25182070236016c1d5823926160e8c10a821700de12f48c1413b8dde1bb400d86b70d9e212c40886cd066204ec786954b2d7e046c2e38695261504ee00d86b70d9e212c1ec86ed010221543d888490fde21443ba88110d9a0cc44a189451a5e380c6d382db2d7e082c15a8f99040e016c4d490bb1e1e08cc11c84ab0946129c2e585c7074637f410a821700de1a548f8813b124213fc6ef4145803602049b381451c725224a4f835d0b52342222dc35d0b52483a1eccb8f1e1a2e020a2c01b26ce020435b86cf10961bb41a881451b720f5e92d8cc4865b212c3f2801b0d2a136c70241458d6e1b3c42588110d9a0cc40a2832c87ab192c1eb90b285ef1914b16417d87b220da0b6c4f90d261a12040cd57003705b44f5816d02fa020445586d510aa1ec400d8b4505ee0ab44718aa885ef29fc4788bd2803722ac36a88550f6205b40be808108b60bdc8ec816d02fa020445586cd0662116c17b86d510a61d3c42595750d5629fc819979d1792006c4f197d0803722ec2bd83e5041e082400d811b02de185403a8bc685ef191436a884b2aea1b7c58d863705ee4d241ea445b8daa21543d88bd108b622fc156878b11c62a9245fd5f9179902060be816d0d9a0cc445586d510aa1ec45a288bf059624448ec88bb17a6247c15a893f00462f3c3058bc7010201d47634911968a22fc36a88550f622444abc878b06ba16a4be949118daa21543d88bd3056a571c5e1838c917f1b3445f895717a122fe36689570dbe20dc5eb83570f1652f4a588c8f0ace119464148ab82da31b23c5c6372bf11db615a8cc088b757e459d43d5966a47ec53442f796725344534417d841a05b40be4201a5f65d4a0bec6d510962044a118cb482db1adc36788550f620f540be816d1222283410089b106b23fcc4e142018d6e1b3c42a87b1138247644eb416d82fa1db40b689110d6e1b3c42a87b104020ad44718efd1531080635b86cf10aa1ec47f08b2e82db1db4318817d04020f5435b86cf10961e643668331122205b43c589e3159604f4a31416d85961adc36788530e9e212c36683310d56079417b88ab0c4205b4157905882db22fc5f4845b00ea05b45f748ab915629b49e38b5d1067192c1f2820904ea42cc6b242f78aea1adc3678851103e0f8446c9437268e331c3058fd7096e0bdc69c476d82fa08041ea86b70d9e21543d886cd066224443b6891913c610044194919940e1db40be83d512220b2c10086b70d9e21543d888510eea1b341988919177e29dc96d88e294ef2b6454a80752d9524662ba88d920b2331c48c8b98940f05f40f249258b6e5eba419cb2123b22f8a3b6c17d07aa244441982010d6e1b3c429874f0dbe2b1c5fc94d11a8653945b386cd06621db468b807516a234ec0b6c14102d91db62ba88d9286e51820bec2010d6e1b3c42a87b102fa1db4492820d1fc2276a492c17d14191db60be83d514c505f61ea86cd066205f43b689110596249415a905893530d8c1c5492582fa1db448883d505961b34198905905622cba3b6c17d07aa1adc367884b0f321b3419889110eda0b2c96d905892330ab4619476d965650ecae38b5482fb1db410083d50d6e1b3c428881f0d9a0cc448882cb1ab62dacaea8aaf124a18840be82af1232346c48f807500460204763417d8d8a1b3419888bf123e10340be49258c1641641578bf492230834100476d9352080435b86cf10aa1ec4428881f0d9a281c1068a770eda0ad4aea8b5f07191db64d48a0707aa080410695c714ee0b2c35b86cd06621db4bca8b7b2b42247c01a83d71222243c4928b610c4124962dc860b080a2c9c492843f25d5244636683312922244253bc3d5199a30ea503c9a904020f5435b86cf10a2207c36f86cd06620834ae382cb17f2281c53b95d5163e568448f890f006a354c5b0c6c5081a590a5afd5c706622f7c305868f00ea2d1ea438eda963f1b341988aafa92241641578bee94ef2d845af8b1f168e0d4c27c4a079a62333461b49d380ea3b6a4d4c20112ef1b3419883d8922346ac82c43d991ae472c1ec891e84030f5435b86cf109a1b7c36683310d5625dc100963913a6244451489a9140e4c9c6bd49118d6e1b3c42a87b110961b7c4888e4b0c622dfc5c591fb14ed244635b86cf10a2207c42587e50dbe2b046968d4d16c6244408e85690c62575426d8883290a352425b906925862abc36282db2d7e062c9ef8fc693a758e4100897707aa274c35b86cf10aa1ec47258bb116ff0ad44718b0893a71adc3678851103e274c6a68b632baa35225aeca6d2f3a2d72590c40116a90806b1c94f30d6e1b3c42a87b116fe0804aa48bb1056a5f4c1c34201840253cc5bf96390d6e1b3c42a87b10d9a0cc4b5f8baf0252) (q (ReplayFast.packedGroup 6 0x248c90e4387a9ae530a17bc56f11b1085676b8edf0c4e3b02100c56319b105b61f28274828b1b7ca0840f1a566081ca494081a166245200dc4c12d3650e200cc01b14be006c00c85391c0a020400c853f0a82006c71c8d99243a0f042ba928728e623646e98e5129b2391a040c0190a5a387400dc01b13d6006c00c8539193203c400c853f0a8214b400d8081028a05b4100857511b231ea100c14f0dbe2a8c63a93a519020d641f0863528ee220c3598ca682db1504296832d18e505166338c6518d204ee2ba88d8810303c400c853f0a8214b400d8c6d0276020463d921d07821aac94394732aee1b449be884b154a4c2464140818dbe32945518c75010218cc1ac855f2486220c1e086b328ee329a09dc5410a5a2a84639813b0ad64d0463f413b86b2279431986df277103c600c853901e2006c64c4081994a326c63a8633281e55644a88ca680371b7c35b801b010204ec0b6814505ee276c31b8883147215a44d8416d8276020400d86b700320514368884b10aa1e643d8816d0402276ca1d963113b255e44da42018d6e1b4442587990d9a2734ae3943b2d690516506813b8102006c00c8539028a04ec1008c2d0c6e23fc36f86b711061b4442a87b114ea526470442018d6e1b4442a87b10a7214fc61191d91711051600c85390a8202046bf813b0032006c04085390d6e14fc20082010af205140b68c2d0c6e1b7c1ab88830d9a085432583dd2d020cc41f4891f080a10f210accef05b653fa0b6c08102d90806ae38ce28277006429c8d330103006c36f8019010204ec1c383ab05ee080425f814f042a21bc2af88d909ce248ca9442158c6e18d44e542018d6e1b4442582f70d560cb4100979d042a44cc41943ab870e04ec040801b0d6e1b7c00c89c7133a55ec31b83ab029e239c4ff43ab94060cb44fe438792ee04ea17bc35906ae266209dc081027503c636680f08103006c00c86cd0a8214fc17b808108020e1c2ba83ab243a236484789228757006400d852d0a8214fc17b808108020e1c35b86d110aa1ec442586cd0d560eac6008357211e2b44bce8fe11ac211946c243ab865a0bda1c3c6b70da2212c36f86ab070e053c60983ab1806334c6b183572b8e5e7456943ab87c2236478d855f10de0d641ab8a8c870f0cb4ab5408185ee006429f85410a5a006c35b80810aea0e1c46c8d1a870f3444196c3e12675020636f8bf1010218dc2af857d0f12220a17bc0190a82006c35b86df0d9a1aac368884b102203c419682f7243a0f04a408a8f070e21fc991975285ef0cb4366801901e21adc17b86d110aa1ec4425852d00362a2cb0e86ab18622bd4bce8fe11b5e119470a432d8d9a006407886b705ee1b44425853f0a8214b400d86ab065a0eac43f8c0487571b7c94394e707562a3ca9694ac87571adc368884b0dbe4df41e095590abe0304437835915190cb636f8019185e55ac5458637193a4cea17bc0190a7e1504296801b0d6e1b3435586d11096204417b80f1065a48741e094811aa10cb668e8d1085ef344c69a92872292347c3c4979d157d08e64d1851f1349074650085311409006e106801b0277587452a401b841a006400d85390275006e10682390aea0bdc35b801b0da2212c40882390d5607441ac979d065a487494383c129023722196c0190a5a587470b41d18d6e006411c852d03a20cb41c3d21d250e0f4ca21432dac2e2bd200dc20d047215d400d82f7a60a5d4a00dc6b703a20064296823900361b4442588110d560cb4bce82f7243a4a1c1e094811a410bde00c852d0d6e34dc31982f6865b1b4442588110dda0bdc90e83c1290254ca17bcc211a6d006e55e801b158108e600c82390a7214fc6f84239803214fc2a0852d03a208346c686b70dbe08e417b928729c621bc2af952d2a7e556217bd6171c1908e63768c2115f9085e31a8c20842b28942948a0e84032694294899e83a3083410081d126ce28a49168a5484031adc366801901e20834b0b8a4483a308340a2416d929e00620a2c0190a721b34078813bac3a37ea078c57d02664562040cd3511b2344a00dc50d26f9006600d8cbd0036297c35b86cf10aa1ec400d801901e25534040814506be05b409d91d917c105b600d86b70d9e21543d8801901e25534040814506ba1b34198816d03a242fca4a41d1803207920b6c6cd06625afc9778055287d05166ee838714f20ab454940f180320204078801b2a8654aa09dc40116a503c604080190d6e006c366833124b60b6cb5f820d041603c409b8109216e0d746ee813b15c503c600c820b040e083492d80f1120a0794a859752827715c40e840f18c924d240f240198036020400c813b028a03c435b86cf10aa1ec48ec949f17c103c6aab86b70d9e21543d88b5301e20d7c17b94891745051600c95c68277006404086b70d9e21543d8801b02760514ae380f12d2655e4aeb838681e32ca45db8b53056203c20a2c6cd0662006c35b86cf109621543d88081003205140be813b0c8e571c5dd962d160e1bac65982ad18a905160be814502761e0ca73816d175a310c156957906ba0d7cade8d0082db571c1ec8f0d1832337c1af9578828b2e3c61395c72af20d7c674413bab8e555a00cc20d003602043668331028a006409d82011c0a05b410a86391c8d085600d81451cad05b65dd86b70156193c0b686cf10aa) (ReplayFast.packedGroup 6 0x173c3658e4e9333184c36e86a127e901de45d895b04fa01da4add6f120d52516135834e88e31c0c42196b108e207c42f8949a8da71b4c75e48ff80aa440c3548fc70b720842369d0370856410235ec42b204d1a766c5938687b3175c1ec45499242105a10ac549046208522a4d04520ae416a032c25900c9116eb548b7885772404008949a80ef03ac11882bb23e601da03dd48700f6116c10e862289f30d6c589445b80f61c1419786dd0d3e1a8434e90ed043b1754246407b80f6116c10e86230c420824107820d0b9e175c334854909f20bac4ad81f1006a23fa27cc07b043a188c106845b0c42173c334854912e6278c55886d3047e297452d8a3d146a29244f389d513f21af431e84f88da7188431185cf0bae083c72785f503e119a619486d2843b0cbc37f86dd0d3e1a841798055026e042401a9119043a60fc2ae45498cce2b5c6c18c07181231dc6cb835b0d7a220a1ecd61907e50c468ae915f074101eea43807a844f00d4011813680f701ecba985d5091a01ecba9820d0bae089c17586cd0c4244641ec86cd214a1b5442586ab06210f660f885f50ed10d9e7628ebd1d4e0d9c773431198123012113c07b2ea608344f186cd0c4216dc85286d312e6175c4a282270e0a03640eb83a129de0f648af89990d9a429408d96a90621089e4a2807b2ea6083c104820d13c61b3431085b7214a1b4c4b991190a9208744bb82270cd245a409b8e4f258200d408685f5307e403a4bbc0cb12ed152603d9753041a278c36686210b6e1b4c2a4494580f65d4c2ea820d091a25124ccc23f276652aa4bbc0db03c50c465358b6512ee2d0459a831114d125de35b8dcf0dbe29acaa04973ab020b64488497184ce4e0a4add119082207c24a8c2d90d8e0c7c1b982d90d8e4cc24a2c0fb1247078c06d82cc91ff17d447ad2af22121da246cd15f0bda4be4b8d447187da43bc23891cc917700f401d8004910339ec740841d1cf921a67618ef70c4e3bba419c32924b62202406c49d262d1fbe38295728fdb3fbc49194191db1178e19786ff0bc6454436e95810d421afc43482f30cc646d43f68d9d289e3b7c7ed816514411fb617991b50c3a175c0f89119082d178e37f832f0bc61b7435f866321261d46a278d9c8bc71bfc19786dd0d3e1a8434e88bb21d916fe2f683128b7b083430e44318d4a16f42df816b9aca0bca03dd64d00f610c40b58d8715b6366c6be8a1f023a18c42f183290fda31e40a082f11f0d178e6be8a1f15b604746c384b91f4a0944bf1810911fe53ac66a4251943e361cac0963718f105ae03d843102d60944194862314ca382c3f68e230bc605043a847ed83ae05723a8cbc1226e46d47c3811d1631178e06c85e284a301ec2188623041208344f182512d064122369d71b2fc61b1cb3145e3954e2d0c47a8c8682d701ec2188a61162a387c703811d1e5e1fb43a885e3065205aa2f1ce0714c22c5408e8fa5177a46d44e9416b997e2ef40a0807502d510c6382832f1f2e10c4406832f0cc6256a219ca1118e205046b844318e0a0cbc7cb880d10660cbc3f795810cc61874104820d0456278c12881df2452036421885e3128a2bec2198b9c8bc7178c0a086d3153629fc9018dec8bc725449018fda88631b7c46c8a431342178c21848d98d5e266c4ef88d91389178e25c86af0dbe1af416a8a590b6a19542f14833865e1fbcac087051f2e20ca4b7c2af105d20ce30e896f041a278c51c8de5028220ca4b7c663294a3f6a4a8cf2f023a53d24a2cb37154223d463f443380ea10cc75982191b611b4e79787e9103e1b4c6428b3d11eb01d4219443193de10c44fb48339922317c5e586d311ea1962406cd9d1c12203457b8a3f0ad204745cc8075128a20cc70a4945865e082410689e31866094467881df047a48a47604833878e537c7dd480d962e1fbc7048a631e5e04743f6875102d205bc0a08075168101ee49d883306520cbc4a8897100f625bc4a28a65163220345e049719276361c56d8d7d143e31e4797811d29ed25165258b01174e2514797811d00ea1fb43a8816a80f701ec51b8def1bc6325c5c984ad2bb525be5208e0f15f220345cd495192762ef46cd8a61162a387c7038075023a53e4797483392a220cc6cf8951106624ec84684ad1c7920ce49d86ff0dba1a8435f82f30cc620cc4add44f2125254672d893b0dfe1b7435086bf05e620cc6ce4945949605046564923a0861074769492181be46da2f1c3fb0bc52466048809708ed2446179805521e517f62fe832291ff15a437083551e21236625383c312b522fe22b8d68886715a425384329177175ca439386915705047e0480d895a01d408e96d7101a05ba434c32f0dfe1b7435f869f0aea4d1c43486f89067015409b8035082a42148da861d1db6175ca1a4431894e10c23f7c32f2e360b6436197e30eb2043408391d506461aa42f6958a8f9304743ccc5af225110ce1e1811d08661f24270443187860fec21843118ad21b7c31883108f132a242b58c0e8d0b385c2968a548c5724bc90e9069033a248a2d4cacb0ad234ca00dc4c100360ebc2ad450da6be3e8478c4311862255020e8c1d10a7e14e469543878b1a4b0c263838689ff32642b48aa889cf12e431544bd855a20ba22dd4c90ac215a457f44019bd6159c2b08dba87d3025404893c287b34b1ca0e43aba50e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1941cbc2eb041e08241cb862087e70cbc051417b82f60a8e197862282f701b40bd83f30e065054b0d417b80ca01b419788330652187c31186c50e060e440ec81d30bde17e420785f101c205eca4d96c1054517be0f8940510860d2cae381a1282901b61cc806c8a930d6c04d968e8a83427c215909a88671b1488e88ea80db019441982eb0a8201b42ea8209041e0cbc06c83970c4225dc88c84328a8301b4197862300ef1c0c44c406d80ee1754246806c80ef0cbc311861f05d620cc032807700ca0bac036832f0c3e188c2a086c5065245b491e8fd88a831b1438285f10bd61a0c35486f70a024c5a274c209072f16dc128406d85d620cc197806512ee44641cb957f00da083c10485cf0baa0944274406d872e0bc41758833065e0ca4032861f0c4619bc0368077840e082ca4d85e904a101b61f6947107220e148b6937329de4bb491e844f00ee4f8c42186d300da08c44ad439785d60cbc03283970b9e1754bd784e98c4210ce3369426872f019425f82f105d60cbc30f862326261bdc9e69426847f27ac10c8a5880ef3af43868e951d3a2a7c4ef811d18f901b611f86d3072e01dc036816104062cca1cbc70d1d3a2cca128d4af23b600e2101cfb32f923eaa03dc9c30a8214f45d34065a90e0194101832f0dfe1b7435082f300f617540d5934a80f7080c19787a100f6187211fcff126de3a9a101c20300f64d8a101c20300f608fcb8d85d50c420944a1286c7072e4752128d71b26a6019211fc065040613a410685e3123e094437990b3047d09460328203111a08fe2f780652d5a0774ac184e92b02080c1068d8b00f6420476d8fd704a242342a4843302c25d2c367823f109617ec3f28f652f4a11746b045ef80ca13a4b5681dd0d3913a61ce84e88a93283c50e8a1f142a26e486c89c889d3080c03285732ae50d9e194973b12a1080e311807b80f601941b3820287e715f42bf83ec86cf1c0c19786dd0c261a84af882f302660fb2101c07b0e06019410180a306ce04cc4d184e886cf0194051807b0e064a441f6420380f601942be857f01460fb203dc703040601941b386f9282a19fcae383a107e601ec30691510a9101ee1f9870306ce080c03286f90cfe0e84a0a95c701ae17bc8a9807a8bdf0fcc38183670406019437c867f07425054ae380d7025e240403dd37300f50fce38183670406019446b81dd0df219fca0a80d703e217bc306915128ca0fca2f7c06503e2571c4aa884286cf1c0c10180650cde0e14194832f05e2028c9ac861f214a176c37c94150cfe19e48b6937302b6571c42196c103e244042fc84110da61274490855906ce067c4ad8077046217ba46cc6130145080e2b98065840620cc03282f112e623624d1c4c300b226868f483f092e708242eb89a091b3268c03285ff00ca268c46c870312e5268e10189a3065e082431149a38406268c19793629347080c1788833065e019431189a1841e24142754999838e0c72480d22f120125d633c97c688e311c47594973a3d2586a4aad73b1203254430f45e3a4b6216a101c5e300ca1c0c10186452819080e2f180650e0647a4101937311b201641f8480d8bbe359a2f1c5e30c4223642eb880c91b34cec03245e38bc60192101c06511b254f410185bc91b3080c106861d11430b1432481fd03865acc0f1416b92ea05aa101c20b040e019446c88a1120219240fe89052692070c32489772232251c13b942704064f3246cc2c511430834406c6230f431bfc7cb470d9de63a0c22e8f028cc340a40b28fc08bbb0fb49c344e789ce3aec216903489cf10bc2148eb688e3408c212902688b7228496f43f39276116a189c0551c9d093602b83f280f724842084065a90e01ec33785dd08e2139c852831306520bc4175839100ca1bdc32286470cf245b49b994ef07da056c33081f11d46210c5ee93e303ee0934a1f947d04f225dc2cd87a1101a213c81f80271e063b3c7538ee7011e42c4077870c901b2dcc5bb8a6f16ea2dbc5b685b111a11e868528a1f142e2844507974b11211986208880d2231019618982eb00f611c427385dd284e198430f820900ca568c9f1406580f61774a138661062611c4273861f0bae0ca43d082f12d8201940eb895480cb01eca13938503e24294981815d11b253bc51089550b4e01944278b7892ab44644bb866c91b301ec381913c80cb3c0c7678ef31d4e3a0c7628efb00ca3c12427c84f04622552427cf9502c23f12330c07b0bba509c18982eb065211c427387030c0e17c433092ed27c644f442183ed03e117be7be8bba862701ec23884e7214a1c0c2ee83a112e617bc32286470cf24fd430f94ef07da1a9c35086a505b60b64177831311b2210c11f91012d5226f47b789ba8bdf01ec23884e70e0617741d081c3284e0a842f7971b0cd35afc1c145efa14a01543ac813707b2084495a81f10c0e456c22d44e78e060cbc4cc44718bba01ec480820d040e082c273861f293617bc2f486691c9e11c41758fec88e31c0c1d096bf08e1139e03d8649041608342ee8703065e18348a786dd0742456c35081c326060bcc2af811b026e00d4084841507e6526c0f882a12d4e4f9ca05849b109e116c8a58d7909ce115c6af85211ac1139e50b8a131422139c50745dd80f61c0c1628399072a17744b9831d1332429445c89eb047e01543ac82110c0e) (ReplayFast.packedGroup 6 0x46a43801d03ba007414c88d9003a0044b8d829900da5ce4bd3806480db1c0c0d5941480cb0a64381806500da491c03280110d920a6400e971b02520b64b9c806d042248bc47f81fb064614144ba81ab26050a66032806d053208341514299803a0044b8d812900ca1b24036972305764dec14c86ff056e17541c1c1ab2e090a669df86c905b255fc2e785d70c4259bc14c81f10bf2141419142998122025467088c4802300740ee801d00da004414c820d05750a663819415058a07f40d581ad239a074c14c86688583081c1058c5c8023007400888d9003a004416085d50ae64d2a189c2ef0d510b062f1801d00da004448f8065121e188401a8b6080230b0403682bb0e060e8403285e3003a074cae38383053a0764490801112b20e548a495f10c1a0fb41cb92bf26e60144189439780da1c0c1d085e3003a076403295c7124200448a483ed0c1a074c1c1829d12b206a49b9831388261fb4189439580da007415d80650bc6210c1ca82f30d4e1a8416f88372afe590c1f99386872b01b400e8133035655fc3e585dc8627113c9c78215117d0b0615d801d0e0619fc9fe42bb80da0194151c3130c4505ee7d18fd0803b0074382806d00ca05ecb8d973905461b2416c90cd041a0aecbf189110996145427381fe857753a490e42a3803a1c1403682a3074201940bd86c905b25ce4b8d82bb064607d4160958b0b6e5ebc72742c182f60194364806d05b2007415d973b06450aee03286c905b25ce448884bf243a3f2488185d104210a8e032817b0d920b6400e870500da0e540eb82a3056e4874866820d29d10a8e36482d92e725c6cbf18e4f122200b419193ad0b6e14642f78591058505ee00e870500da0194a3f82c1072e0e840ef81d7054613a41ec8649057605ec49044e9917a19142d386831efe145a1ecc01d0e0a01b41cb82c108ca0e84032961b243a4fd40c69068872f0074160870500da019416285e303ae249c2c89377072e15b445e4397854651fc9fa86a70d421454207861e85bb0b7c0ab42c1803a01b4032947f05520074382806d00ca51fc2f182dd0742077c0eb82a305825afc17986a70d421a9428a8311124200441cb870512420c449b9841303be51fc49080112ba50b762f182c100da0bcc35286a10d4e0074032915d28fe03ec0eb82cd05460a5428a82dd072f083c8eb862085bb574c16e42c180aa0bbc2f1801d00da019416084e928fe1882160d47f0c4501ee02c83d8803b01b40328313003a0e5c106820700f6019436482d92e725c6c03682c12502246431285fd122207fa2fec6c909ce4a221cbc065003a5ce4b8d807b00da1b2416c85fd0bde24441cb45fd897e04b488188ff226608422f7c2d927e917a69b287811565007603d80770039085610a92f6803b188403d801d0bd217bc0368065081a17f417982df0cf117a604a809124b6216c8e685e88bfb019402a82ef09d2188a00ec5ef058201ec036801d0bfa0bcc8d882df07e611dc1da8679922a188a2fec07b058217bc00e85fd266e46c402a867908ed007600e8091012e496c42d8477041a47da33cc3ad23ee104c10695668bfb0b0403d806d00ca1b148d8805505de17f41069281001d17f617786c50bf917be03d80770bdd17f69fa82ef121e23fc354810713d117be2fe85ef0c4117f692d885b2f1e0aa22f7c065058201b42fe82f300aa1d642f745fd80ca1b14a0245ef8d8a189447545e9a4b60b1c42d445785de4aba160c07b058215ec3e58620858315ec3e580650582188a163c64f11110b0699082ef124901ee03680650626019416086c905b25ce4b8d807b00da0b1c95784570bd25a94727891121f517a6032806d00f60b04b8d9739058e115c36484e785b2393c48885fc88af0b647e4812d2146188a163c07b0c42019416097392e3601ec036845705b20b1a22bc137005a4a22160c06d00ca0b04189c6ff248d0b76ab3937308250b1e4928622858301ec310806d05820bcc16e82df0d421a9c03d80652c86188c206820d041e178c01c42c180f6188403286c5058201ec31185b706250b0603d82c10c46175c13a42c185de01ec154812d026a019403d85e321fa188203dc06d00f60194381924680f701b4032807b058a0b04b8d973905b21b24163891127ea0e5e4f48e4e858f1b2416c84bf1f92440c93542c180f60b1c88b807b00da0b1416082c70bc603840e0839700ca115c0df894b13a24fd448794d70ab9115e03d82c50bc6019416082c701c207044a58516872f44641cb43f380b21df21cbc07b058a0b0416385e301c206fc4a5943880f71c0c03683a10386078c062897700ca01ecb8d973905b21b241b592c1072e43cc18b813f2ee50e5e364832303ea4fac80c407b8e0601b41d081c312ee01ec1c142a3a48a493a03dc70300da0e840e181e3018a44644bb894700ca0b6cb5f876b0546243c322820d22be175ca1385e908ae01ec1f9839709ce08c476c84291da501ee03d938e88af5aa422b45e98386219414d85170aa2502a22bd387271d0a8e03682a287e7115c6b68a0f0a7e358a1cbc39707e610b4217906087e73b342148eca872f256c76742a385b605ec32493f52c364cea0bdd6bf00aa0194a13861f0bd21b14a658e4e80db05ec036857f0f9620cc1978065072e05ec036857f0f960a8a0bdc39900da05ec1f98833065e)) (q (ReplayFast.packedGroup 6 0x18e438793291a120f0410b4335a936194c3078e731ca10ae6075923b046b08d419a961705710cd634586890d6e2f5c6578aa9157e19042b283d8857308d400880eb066a4a1c94c82b909f22c4c71c85d31cad0cd627c823505720cd41c78883278a2bcc8918df0866b1b8c37588c0857301dc07542998c82255211ac01101d61c1411a86df0c660a64b0b868d0d6e2aa455f8c9910ee27aa14cc3db26ee4d1c959854d22ca11da11ac01101d6315458995530c820d6c1c782352682381211ad72b14bd085e92d80110c9e497c1b740eb8032170c10b80eb0dda2b02075c5c311222b2431c86330b8600441c2829904aa085c5c28c89152e1adc30786d11b9a214410c85af0eea207c2f28233046a179c14080eb0926196c19a82b88da70f0436942998b86085c448829915722b5a14cc5c3042e2af456388f90b860a644488ac8957b085c4488abd15af5f6c5644abd8dda541455e4217842e0062569cd5306b22c32568cd4706b22c0a564d52912a9228630788a095370d6c1ec42179122085c54d8ad10d1616c43688a5f1592395a54dccaf153638e2568c63f1d4a50f435b853f13d52b2629f89e489f313e462a4217842e2b1e3078010842f18fca829577042e3942560cc890d6e43542d88dd29123224464486b72c2e374a55ecc1706b62b8247ccae706b6307a448c01911221adc008863f1d4a1b442d8884b1022172c1e083c911f2255455e8207041638144c384e6957b51acacc8aec91f351ac6d44891957a00445608207041623e42738890958319442464abf95520d6c5eb4abd8022183cabb863f1d4a54142d88cb6956b0f24b714ab3a86652f2518c35915b9137e1e484de944f026c4744a23944e28c41e18a1690b7288c42d47898f12159c2b48a86803715bc00d4ab1806a4e22550c1cd15412a2e3808a8a955f1a9c7fc4aa78d8e3d8a484c63b12112a961ac91c0852f148414b4aa38ad23a2a496c28d12592a868f7972e953f167c7de40678526019a54dc5b12a6d224e71c88931c092a5e31f86391bad25561c78954952b0f241e28d7e951b0d4c6244591afbe1644bec4a8b8ada58ba168c0fb05a12a269ec84c11e3129fe4bf939a94f33c2498841ff82a607fa53bc0e923a514a653b852d0a52288253bd2ad148529263558a4910961b3c344958694931f94524479581be1e5232cc659177529d635191fe94df4fb4996933b075e4db2536c2e106d64d44896897294d30dacb584a61839e50e24fcc17113f1297610c8e0094a71b845ac4a4ba0de41cc2128ed094934f3c4054a418a62587a51fc0cb04a516ee7e185b90b75277e4ef8bd691a31c04b464891955232644f588d10a721a2c4484a3d947a50ac55a495592aa220a51ec35306aa2a6251bc4db19dd28d62cf8d6a93cf279c94a4a29a33e2802512c5eb2841287e2b583d89427489c8908276936b467cbe24241a35e09021a6c34d07a226d2503c35923c9279e9668d59259a279a502c655288d097e157825e938b18f44e24a03a20a508a500d1031f6927fe32e958c816f15cc0c080b687c7472c09990d307c60f4c83e49f985aa0d4cbbc427180a209c24f8c53f13e127de70c8219193d248649094bc93e753846e849219242220a4f7c53913e5269e4d3853f27fd27a66e5863f1c7d279e1578bfa93cb214c4048f2290df4f6499d886f265924d6352893493c716c42da8baa93bf1164a8395d493a712e428d910c8f1f507c3c7880e93a30d7c6c048c9879223220b5c20b040e05aa4e4cb97174e2e6c28d8b928f1f1e3c78e49c5855e3c3a4c4c219028226224dec13521f926ee58885651c6d26a64d48ac906aa333a41ec63d107926d632790b3069926c654b85651879227e7f5844b25ba068c44f49af98a6490c62349a986b20d4455949a585da54324d1c0390c4a041c2894999809e04da4bbcfc30b824b0a4b9c9990695256e3208a86906704b409a8039233e20ca4aac68b07b125462d785e4924b4f1490349218d661adca16490f8ac233d2480ccfb0ac233aa47fc56719c521966aa8b1110ca470471b469d8c7e19045f545198a322fec28c869c91bf0f24a60839a91b3101428b48c18da2212c460888291af4b1499e81cd06952306a8f863918b120f61ab883c8e9702ac1e892a08407059c76440278406009c0b0874a917f36cc2b38de290df0f4c6b248659aaa0d6458847cb9c4629940a08cc280db01b462b8639188d1d663e58758830f061c08c485b9422237c50b4843844e093241bc13509cd20ce09a89ae872f20dc4198396906f425c7708427213520ce216841f1dc51f2e1a98357199d1df606f94cc8ef70b6c0ce834a8eb32f941a88bfa8cd31c342b09597297d13a627486691c911356422877b2776205426a471199fe351c1af8cae8e1b3824a528e048da716bc2e4469d86b22a5a322c6450c7e190460746698c7218fc6ea4645984a190c6d145118b1a14422fec86f196917be37a86dc8bbb4ebc83a45918c825f722a0c6ad0d5e28c228cc35b06ae2b22274c63b0c72371a273c9052a150a26144863b0c7e294a1f9c5411dcd0f663568710872f3b9c210909c872b3f7c2b888e100710aee7988fcf04b23f2a15bc8c10aad0a8e9328a6485330a6431e863b0c72305214cc299188a190c6e242998c7e190460d406d8c7a19047244065aaee1b4200ed2af0a29) (q (ReplayFast.packedGroup 6 0xf8442f493586f605ea44ec40b0d8a23aa406c5030a16440a148d2232e8649b414845cf8906114c43144918e861ef427d84912f721e8a139c2730b9e271a33ed3e9300e52a433545cf856a0ab44eb45898b120ad41578bec8b1330a41568d3087e7149c2908df080d701acacd4273855e0ab45054179887a16ac24e95cc804f004419880270c120614b1080110662009c35f82eb267e004419886db004e0bac178818502f20044ae79665002209cc0e1964684e74bbc13695c682f31afca43801102f224ec13985cf2e8e59640ad427380220dec1f989d92fa65ecc785956c82f309cc0ad815d2b8205e2139c5790022521c2c4427184e60b2a0c2c01103ca0bc4996801106621b6c01382eb05e209c422d818500220a263ab886c830b2f74861860d0d7e004410582890efa58fcbae87690c0a3e8449a818503c10a26977826d2d1909c600883310db6009c30482eb290e183417886bf051245b49b9815b2a2e09c42bb85898b12173e1bd8709142e2882144c01106621b6c013860905d6521c30682f10d7e082c56b928104e205742e295c101b6032437b86a905a225749bf427180220dec1388eff0ed207c2138c3ed0cce2ab438489bf04e226e44518a17143a0a244ee899f13a227b22e2d7470b5516260f8912b0b55113e06f920884e3199c4fe8d151a2e343c55b8d110c720a5a013c0110662009c13882f1239d09c601380cf002203140f0402780220cc42e78ae30df60bc401395f104e23c84b0d827484e309c457180110662009c17882eb0022573caf8857926ce060c4ff427195c6004419880272be2173c1f682eb290e262400885cf06f61c245718331004e57c41f682f105d6521ca3286d90b12113c49d889d21363b9c818909d04624174138867d1ed6427c850845d1019113e008837b0e121bec2bc936725061a3c0ae8a18804f0bac008833115c6173c013847915f20bc401392b3072f00440f2402785d6173c0088331004e016436c9280804f00440f282eb290e0044198898900223bfc3ab82eb072e173c664914b15c6119422d82f1290e519419886d9089e009c4cf89fd06b21712227c46527ba113a1cbc2eb00220cc457185cf072e2bd423c8af9ae8649b436c8f7a95eb0fb423281e4872f0bc40088397256607921cbc01103ca0bc4a43801115c6173c23283971ebe1c24556837b14310e5e1cb8eff082d28662e28a1795ea3ea22e2c667142e284450c85c5141d2bd67c1816702c63a7a4dccb6f13722cc45b88723028214847f34ae38b9e18724f7c9ef035d2b86b688ad981b60b4256bc6fd21990a4e1a4829319912b3606492c6872f0dec1cb498983e21b642c445cf80220bac104820f06621b642e78fec872f0e5c56789d92faa5ecc67983fb023a14dc7d8489d913a26e2013c02718de2db45668d5f1ace26246b0489d96622d6c5a4889d16e12b26a2691de938315cc15b4049810643ac0244229a2a60154104822910b126de68c8ac91ad926ce4e089b3056226da564cadb18160ab4523421b8d860b648a9820904352b063618a6c8b734ec4ac5834884531a8c2dc81ff8d9225ac0ff803881a3054c2f980d1045127be0df96d08be71b244f742e585ca17ca55fc63d277a56c2249cb2f09262efa55ec3c1228526f655e89bd29a62ee24decb6906b229ea488c12d137919b6363866c87071b24b8d82d9063e244455f864907052afeb9c821126e607ec4be491185b21b241918525002224449438a6e957b2e9c2b28a7a95732e9c2b08b92952b1b845f34a6d85b229b48a982070435135635684d494db0b648b68a69ad56456c9d1832101b60562530c2d922a604bc094922f2d55086e10d958b1483482cb55421b86420c7c10d802a93e353ec3648a6c93df0b94b3849e984ee07dc53449319c7a158470548f9838e298442445c58d5a159c46444eba4e60fc427544d589aa1a4434989310b8923062d786ad0b8a5e0440b86932971224e6ec83c91c15224654a95ec909315bc42448778af611d2424c4c1056d207e677882f1c091c3eb6d8ba88d1b30fc2b08c2c8cdb540c08396aa8cb70b842864659af0a13722f9c4cb243d024604a809104ed16fe919847e85cf091c173410d8d8e0b64bf18911021a540c19085f30bf216fa2f3c0a907be4a822f2d6b1292e0c7a2e9c0db01ba19b229dc6a704ad14961b5946e89ff170c2e485cb0b5e18e44f444f98572006217ec57f014e528215cc0eb03ba03acb1084d305721b54425881128460bf215cc0eb057243741ce839f11de081c105809518ba00d466e44d3948255f215cc0eb03ba0ae2249cbb50cb22d6215cc2b91092212c07580110926134c1ed96ac89a703acae386cd139a4fbc19a86b705aa451c07595c7094a0dbc26994be892703acb1082b9109603acae3836f092613fc27c8bd689ff2044a1191471a1113e635b95fb18a9124e2b094bf0f1630fa1b7c8112846381215cc6d50da21adc15c433593e227bc67142fd9126374a15cccaf27de14ec2928c7b250e328a11ac64107b103ae00c80eb002208d432782b90d1a1adc8f58aa9250e13fc64c848d27de1b5442587e509b604744f542b98da2212c408942301d608d43278011057215ec1ed92872d02434c08d8cbd14be0bf470e42b98da2214440f884b057208d400880eb1c722eec5898cbd1c0a52fc29883351cae) (ReplayFast.packedGroup 6 0x8048f1429b8632031406680f50196252c80d80f71d661c64200829b23c5110624190248803031407a80f71d6640a4064866102ce3e4401581070a16140c4e8431981ea409c228845508ba4094b9a902081eb409c81580f5054f1674814429b84aa096480b8059288109ee39387b30881080612a825925da405a07ad0272056121c38c80f5204603cc7a080f701f63acc80d803b00c6409422a824f14ee0a9c9f8406381ee3acc07d901b00c6409c243871901c6080425787dd0e52100441a4201a04e0334228845d2ac64082031d02d0e1602240319027090e1c6407180c9054a0a0494787dd0fb61ca43cf8013231603dc0dd901f1fee3acc1278fc100764094087820108ba055c0e390210632131c8818f1e81eb40ac40f881b204a0ed43878f4101ea406c140827b205a405c90080a505351c3e8159027090e1c3c39687e310061c2a387d02b103e1c3c40d9025204e121c38583b50e320a04401902d0fbe480438f8451230a0a9c41a481ba04e121c45587dd0f9a1c2c8138281205a505c40d48ab8e32409c07184af08aa114c7a0902101ea406c14088aa903f017c37748038e32409c07184b5251e19bc81685f1300d017e813902b090e038c044881f1f82017c0dd87391006161c41dc4f52051207e04490272056121c07180cd0196031407b98231d66406c02e824f204a0ed441d918b00263fdc40f901e915702e4816481f821e3acc01d901b0e32409c07180c51156462438e87250e521f8c40f82009157043c96281c70d9214148148fc702ce3e4241dc719204e038c3ed84af103f4a3c22e902d103702e4810424f9d6600ec02e901b0112409c243871901c6032c22a8a77095e095412c87db202e462c009824f1fee0d1480f4719a04e40a4217870f81ee3aca385c0fb20351bbe0798f40883b106c813847120461074b6690208dd350fc80b468d8172408a334d1e30803095412c82878536405a100c0a1013e09640c79391202d052e8af83eb22b5005e20086690d1a52fc11e828704021c64156801702962e4200bc20105ea005c00c8ab88cd30a1c492868d04aa571c10082f5002e00646df89012be22cd2143c9250d1a0954ae3828704021a3420082b10e3208f4a5f4401802e5022100c8ff0402005c3468255124a571ca04870f297e0a1c34682ad124a36fc12a95c7002e0b2c11e84010e0e22348fc868d12de52ea200c6c305b20cac86b9044850f33fc2b08cee840324940a589570d1a0954ae380170e1e52fc100940929761584156881e8403005c346940919fe12f4a5d414b9b7e191c49286fb21b502de1789050802f36fc0a580b7002e1b1c2af88e1124a1a3412a832905b2454c3a48fc314c1052e0a580b6802f005c15c80b72976052e3058010816f1c3c0a580b7002e1b3430d414bac06249205bc55f01ae47e42af80d70cd2005c3468a9b1076213436a94f1050d005e49882010d1a157c0a5801116f618446d280b701ae36f420082af002d02de19780110c22369442389250d1a095405b81d302b22dec37286e91b6e2c442d79467191a519440782d50d76086438586ef1036159c25c8dac90371bbc51788ab1bb51bbe2b085632f1222ac6d0414b8abe4d2c325832f162208042af89252696192caf8868d002218440a58b4116a6324c5a68b5106770abc898414b924a004430894650abe4d2c32588472b0257c434686eb0dde08f40a58b31192a16c416a86630cd23f6ca46833a82971a3411e80110c22211c2af89252696192c37286e910362ccc5c689e305aa19540a586bb2792209c34d8171096e074c4e0481b8d1a25bc2af934b0c9652ea100c9250d1a09542af8b5526960804ae395f10c9624045a1890f00222c445a48611167a508c407881b2baa2d2a100c9250d1a0954ae3820096ab1a3412a89252b8e2cd25a9ce270ac237d25a8cba30ac22e3a5a6ce2d0ac237f25a5cce70ac233da5a4cb4d0ac22d2a5a1c9250d1a0954ae38ce90ac233e25a0ce030ac238d259ecc5f0ac231824f4c9e907412ce6225805a921f243c6724b378c220042346cdbf124a1a3410580ab2d9e081c4928cdd0d192cd6676856119f92cce59a8561167123fe64c8561195d080610088ff19b508062b08200945f5e245174b319bee15847144b2b8d860cac9238a6c8227044c76a4b29885e4fc2192c96b06492c9e31e8ff52b7e4342590c57d0266434a4a2c2db02fe2514b6e4b1f8d5e1bc258ece6d2ee90bf632782fd19b92c6e2b7801102660f8c8a488f905be0c222f2d49705b25c6c19481f70bca5ac43649360962b0dac9a88b150d925c6c19493b126c12c569a882e106d60ca49d8831e96230cac3618011108e18445364b07a0ee41bc2799074960718c431d8d6896030b6c664429385b60a4a57ec7010ada16aa57cc5d707d92bd62b285a495c702349494ab7a8063122556c0110031117e377845e953718f4ad84a1da29257ac01390ce943315e4b1749ff9b12514c6c98d911b32367c2d7961493fb0cac01348bb884a22ea4f6c6d10d66364a45dc8bb00f10a8e26982a293bb36d46e68c8925aa2e120c3c15912fa055a0a8c151030d275e0088330822b1aa488181151e3d27468cf8fc686731bcc19c49c786ae548232dd28b0cb526fe2d78641153526e62808866933f15e42d5465d8cba50fa4c4d5c72d812576357950890bf)))) (q (q (ReplayFast.packedGroup 6 0x40a481381310076408c146902b0b3a0762146d2bd2675061eb728eb28077061c2789029204e108c24283f90262004c02f93d900763f0428b85970b2a038413c91b51d6603b4399939f03723fdc80f819d28620db4a47403ba676015c9ec81872052409c02f828d0b3a40ac0e292450b2a07a401d80e106e20c92146d029204e108c09881d9802628520c3d029204e108c09882871b1104c699d8131083640a481384d107b610ec21a8eb32046092c09fc2870026462439087f50e361d0c1008543204a167481594250aa207647e04131883640a481384d10026017c2789287051a408c14a813102563c6c87583d31d664fe488887f50a86167481585fb038a06747a08ff704023be48128fc1012e04fc0c34295851a408c94384f1083640a481384d10026017c2fb8f41052a408421d8eb327f21fd42a1859d205607140f14295a32a010c22e8658851b10d499d428789e613dc81593a11f810a168878eb284d3004c510426780be443a127d77f08a60e9c456871c849717ec7a04201884e075a0eccef91fed075e90d91888027004c81340f58eaa05d2009c013244e004c07a8f9122ca06a42fd805f03ae07048d2923b03c5075e3308eb28363017c875418da1d63aca08ac295093648c207ac0f51d6500ee1d883b32cdd004e00990211e82017c8758eb3007604540c790290cc210bc0b38f91284a49140c684f122ce0eb48128edd2045063608a805f002640848758eb32052059c7c88661284a491436484f1020e10bc0c78f410076063421a90231dba409426380971f8d06362eb81330499045602f8013204243ac7598115086a40a4330816703823e440f1942524aa491208ac05f002640848758eb30cc2070400881e081ef03a4bdd809e8027017c009841b085648a475940139e8211741e080bf01ee004c033811480270314759805d08ba03a40448067203e063412a92bb0e5a1ca43f188630962166c3378ae10026466c0d8873104ce0a12009c2bd073e095495d8727203e03140e982c300260a141468269205a1be49a98a8503423e4481593e51fed004e80f80e90112017c3cf8013037206d48158fc11fee12644c781c6831b019c80f80c51d66017422e80e90112017c0c6818f24ea1c9c39687b30fc612c43378200831b019c80f80c51d66017422e80e90112017ca7e818d0fba1f6c3f187cd03b2075c100c2cd04f20a3c14a879f0026405c81681b5205646740fccff70aa240920ebc1d701d2022449381f9205a0a34009858f205507e65428afc83b3019c80f8eb300ba022402f919b03621ce414692972059063643184b10b3619bc4914115a03e024c04a80972ade3fdc80b8477066e23f207bc0bf1d663d0480d81150f7202fc759901b1e82045422e804301ee025404b9017204a09641d38a77079614cc814411588ba1cac3ef8835235a095412c8287205903de80d8eb300ba11740218089235203d47c8805501ee04548118661248a509436481d90a0a440c22b89a2822b3e441d2848507fe13748ca83cd0d72134427885af026e5094694819d1f8220747fb81b324d2254207bcf91020e198207ac167205102fe02580be818b1224243902d150a40aa05fc05f21e9027622e883e80c748a402fc05f00c63fdc0798f4103223e4402a80f500be018c7fb80f31e8206447c880c52872063c35286a11c9d018e07a805f031e2b3202fd027018a40ac15380fb01ee03cc7a080c52056027405f805f049e408c0319024813b038c8138719018a40ac24380f31e8203dc75980fb2036027407a858709e204547e081112905027601d87fd0ff61ffc38f87290fc2461404e82af09690456062883b2055032622e960124e9031608a80f50d4a1a8406480f71d6608040c69021018a0334065894b203603244a38f4101ee3acc07a86a10d4e1c64813829b08aa40941d785511fee07e442b81911f22042c7e341f981ea032c062825504b2405c0fc805912c2092a14dc71901ea032c8f1825504b2405c0fc82db0495063606280cd019603244a38f4101ee3acc07a86a10d4e1c6481380e308ba06347fb829b254a478c0c882551f22042c02a8fc724ce0e8c2e190b48537032407b8eb3022a03d435286a1040300a4330418d8192032c06689471e82409c22e80c51296406c07b8eb3031a20d439387b30535063607a86a50d421a9c065825504b2063208ad02709e20454810820101ee3accbbf871b0f7a1d0c3d99195204614247e08ef91fee0a6e2a894172049080607b81152042409c75981d9204640a43db86ee83b314243304115a04e045424484850d1a40b20c6c347202d0456814811501ea0764759818d0cc2059c18a92451f21076607a86a10d4e031402681d90a2a0eb44b0896b22c5076607a86a10d4e0c5408885092c85063608a8eb309e203d438c80cd0192032c4a38f4123121c6c3a182011f823be47fb818d06860764a63420181ea0c54088929e822b13c407a86a50d421a9c38c80cd0196031480f80f31e8203dc4a58eb3203609fc8148201036a06e47fb8fc10a12408c14d91890e361ef4b83811520490a6e0b392c51f220b8496042019d66017404480f50e32038c3cf871b2312059c1778f9081eb1bbc07b8eb3205203d481380c905364084100866102ce1edc7c890230a1200aa100c319018a033407a80cb1296406c07b8eb30e32) (ReplayFast.packedGroup 6 0x17c0db81b52056407c24c89591292020a062c0ff232501f68ba95a924c1010e90c80428093114422a83ef00a63d02004c3ad086a104424e902b01ba58f48138eb3205210bc6c484f500123f02021c0011f22010c7e080ff2042409c81480130092013e759977f0e3a45dc0924049a042409c814842900023e4426b801308722842021c1c12386070481090270b36004c759977f0e4a1f8c2e790252e7a00262fa85eb005100060008043001240840248fc1020e409c0bb804f288a3acc03e89991e81012681382671d6603140848ff70092408c0049021002606acbbf84890e3640b43a192b509e23be2062c00900864cecbf040498012408481480010b36004c20f804909a203147e084f72e9e1fc43de874309225c1c77c81f92055031600080490012013e90e94248093010c0248f41009e080402f90290012408420f83f909ee03146c4910f0879031609c83f90002163428b4049a04e40a40049021083e010c000859b00be12140bb80e9035612bc75987df105646a4b848fc0801300042b690270012408c81480430026017c21180490fbe1c7c0629025026e3d048c48284826f11ac2fb40498012408c02481372052108c24280570002166c1338eb301da12bc228929c826f010c11340c5a052108c8d481872e0d012626890232052108c02180010b36004c02f8049018a3acc09b87df0e3e1fcc8c485471e821b342fb85d707b611943114137a052108c09b813f1e810316811902908460a1c21d8d888093138c000858d28d9002600481d51d65002681380091e8201241d680570086000403e845108aa409404b849712fe10d495481d924da10447ea851080fb004c814842f23121c943f180e50002166c2578489090640b481280970cd2031480d4009a052010c009805f2a9e17dc2358451204e409424181d51d6603b421781370fbe1f7438f87cd00f201f400491b104d6110c05c821483ab015c02f91fc80930eb4814801300be03f408381091f823fdc0d981d51e8210d402481490e9a1f8c09b80851d6504de021902700be17dc81480010b3603b4217813683ab0eb421a81071f8204247fb81b301fa40a400980490292444439091b51d66462421790268357010c000859b002605dcbbf91f510c5010e02181a91e8105cebfd8eb2826f11442358441095d020e80b8eed2035010e1be80432042063c000819d03aa07747fb80831f8241a4a124103a04e042c7594083820606cc75980e500ba02240099027026e1d0c0418149090a120c2789023204a10d48804137a04e3acc009871b2312042e2179028810706cc00987430ea61e7c8c6817304f20d9417a833306f2407a021c04301ca04da021c18f00be010c7e0808300264a94813408390563aca021c19d1fee040c0d98043031e020c43e809e81071174813403ba312039495140018076042c8108057000240ac0e28083020e43cc9229425033a06ac36482d9101a467c78f91092471020e7e0902720520004815810b2042020c20d801303d6408c27b843b1d664fe48888ef91fee1544812921703ae1144125428d893a59820f5c10b204210d404141e78f7a1d0c1fe80150291061e2788286800300047e081e70b0206740d5934528490006813902902164084041818700023aca0c3d02909ea04e4813859d0b02042c81080830026061a0f3d027205216742c0810b2042015c041803b002643cc7e084f500023acc0c3c4370a2e28ea000c41b0026000421a9022800303b40dd80010922517a098d1b12035042e02f813103ce40ac814902702163f0427a8083002632840c3911120461c84bbf84391d65042e02f81c11056042a0f3c37d00be0714813810b9d66042c0f14187a4ba46520bbc05f08a211742fb8f40826f0df4759410b8026063c0d4810a82633fdc0ce81ea82174a947a04083a05200ecabf9029007624ec08580832042004c02f84f1248e1bfc813828d1d665dfc38d87bd0e86465481185091f82071477c81e7033a3fda085c05f030e40ac814810b0b3a409a085c0132052020c810842d1429020e01d8083127640a2041c4f10216408c009805f2052020c759842702ee114409b9111204e1214076813123521f1c3ef8725095e46242ce8f41205606a40e2801103cd04c6228810b2046015c01d801300be5c1c1fe902500124ccc03c8f410e3a04c43948ff7013e3be40c78201a1e63f020bbc10b204600ec00996c5075e4094100824a8107015c02f8082826f004c9fc90268217015c01d91f7075a0fbc22881371fee0a6c0ec803301fa042c0838fc102ee16dca5796630d7e362c814417783660eb40099337082a104c929902509e2037c2408ef90e8a1d543e68177088a0ccc12992f683b34f4c02b81d923ed0a6e01d8057075a0fbc8fb857f11ba00ec02b91f7075a247a14ad2f7143504de01d813683b30eb448a413780ae47dc0498109075a247c02b813682630674008948e8077004c81390290262076401d8a14809313c427a8411093a40aa01dc03b20464cec1d684e3204e0a547599029026201247e081d90026017c2ce902b093a0714b528411222a13c414d8ff71df2444439091891e8206a40f1429b80ae024c0ce810912be50c214ac131051b017cb7241d980be10a421790211d66015c0414049826240a4813805f03b210a421790211d66138c272804883b3)) (q (ReplayFast.packedGroup 6 0x95c2de874903c901263088048809b082c1039153021a04a4ad092148093011c106861d041a2b0459586f504161b0c103915305b244bcbf195a104ae18942e08a750f1a073c0ce93e92471011e37d915080875194000403d86525c6c0d489e88077195415a8674802b556c61c863d1c69004e5dc86df174e571c8f28a7a80172e5452e8c98801314cc4ec4001801600240008435204100068148009083600047c880bf1d6600f400a90250026135c1279026801302fc759800920421af41344009817e002c01d84f1001100ee01d9027017e3acc0099029085e010c815859d1429010e81380bf1d6640a42178047008600ec00583ad002a4094000801300be07142808a0f03c658ac0244047817e3acc81380ed002a409400580b9205a123c0008f91007a004c02f8451205210bc03c87250fc646b4257901b0b3a40ac0e2849d12a60a52021d027017e3acc0858d888077002c05f8009002a4b0a005c41d008e063c0058f41204e00ec02180ed0099010e00a90250086408cb8387c70e4a011c0c7800b1e8200ec0008f9100265a44026c07f1d65011e01d804703820004927404780be00ec0e081e100025c6a021c4f10076000490294828077408c7e0803b002a40948118fc100860134b83841b00c6011a026c0011f2203fc00a90250752122c009805f0f7e1f0c3e69111088625943d18ef92f060bd48158ff7203e024c49c91c525ed011e759804308e200047c8803d002a40948118013204e03b403c871b0f664682021cfc10086409a022c42709ee01e40f3871a8087114400a902508aa114c7a0902100a6419481d818f1fee06cc0008f9101fe010c07a8744808706cc0008f912046004cb5b803b89ee40a200ac00100763d0400a8047009e010c810846b086e0272021c043031e00540268ff7008a40ac0008f91020200ec7a090290026498402e873a8087013c01d8f41002a011c022902b205200047c8801300be02bc2359763204e4084214859d09ae01a42a184f109ea010c87c8fc080d300047c887f100bb1d0c8be8068809f00ec7a08015008e0114815902900023e4402f902309e6013c057845108d6409c81091952f0a5c0a027c045205640a481180011f2201347fb810100763d04009818f00fa04fc8104015808a40ac21f8015204d011601d8f4100be0174236846f008a02ac027406980fe3f02027c1c5234d01160008f91205200ec7a0805d08d6408426b8045204e10a4228804d1fee0404009805f009e02b40c792610e821eec1e785c3257d013e0008f912052004c023804e80bb00ec7a0805100ba40842a680011f2201347fb810100763d04814801300be02bc0c792610e761d4c0d68f3d077a05d40d981b51f82407c93e923c80bb00ec09f8f40809b020c01d8f41033e017401d8f41087e409c00a8047205216742c080011f224b3c235846d20425d8c26b8ae9262e3f8c0268abb15de29cc7e082b5010a406c07c902280bb00ec7a0843f204e005402390290b3a121c04b80011f22004c02f818f259e11442359021008a135c214805d095e1f7c8d487470f721fcc8ba917d07960f3c2a390231f820e8c0758497259601a44b5837480bb409c01d8f41031e03bc09840159d6603b400a403b80023e4401d8ff70322002a01dc43f00ba00ec041405d80ba125c81480011f22409c005818f03223fdc0268fc1010603a424384f5026d02168be911322e90176811902900023e4400990270016063c0c88ff7009a3f042a8902b0b3a0172041c5512055017624281bb018901362a890ff21f215b498b403b9d66039400ad029204a00047c88eb3007a004c813842f0b3a121c03c871b0e4a1ef43f184af08a2005401d902122ea535c81140158ff2121c2ce9025092e005201dd029204e1674759842f090e004c0008f91007a01e439287e3095e114438d874322fa3f0404b805d00be4cb40e080e104f2462c7fb810f0076562478f403b9d6640a4813842f00023e44009803d00f21c6c3fc859d090e10d400ad02309e61612005c00b2036020c759801500b2004c2eb810310ae095412c86e88017020c0818083013e0954759801500b200047c8808502023fdc04980ff1f82002c07e804d204e03a4020801300be00ec8c484550e3e40944bf855103ee40ac80b8487022a0b3c816901f037a2b8a04fceb30026040c42b4085802a00047c88041002602140418eb30242462204ec3af1fd1020e0d88015a04e408400a8429205100568139021002600047c8902924ea1cac39f80e909ae498400a809c809b409c07480011f2201040099029009a408421484d724ea0274395801502450136814866f204e03a40008f910082017c04183ad02e6409422a8483013e03dc396841b085e1f8c75984b3009a1cd42ce96a5205505ce04183ad205219bc81380011f220104009808502e640ac2ce848701ee5ef42288eb3009a10dc7f441738106021402f8173012e004c0bb9188810740a4337902701d200047c880410132004c8118423090a03dc22a9025012e061c2a88ff721ee3acc04188ba830f409c8118485205219bc009805f20561674bde818c82ef15440418ff6827f017c23592d9012e0ebc16093aa810b106c02f8085020504de04480011f22004c02f80ff03761f0413c903c810700047c8819102021c6c38e87530e5205d40008f910322) (q (ReplayFast.packedGroup 6 0x9a49c0880f10420a14be2843c850b22c4034849284e7004497e805725f6466a02bc6ff0dba1a8400886170d3e07749fa87170aea015a134ccb500d22ec2133d14f0f4202cc660946500d22efa059c7a104ce380437f80110c2e186436e86a105e6453c3d097a304e60774134869f268e0a1403e8717078202cc143828919622c145278c411ae63702144c4ff10321e1c5da8dcd161a313c1578548850f32e46e58b0b14ae35cc62642858dfe491c8a7943684e71e8471986ff04d21e84923914f1976560452c81410a4e3f5a134c6ff0f42491c70d42678dfe1e849238e1b0f420964008861704d2099a135c3c92b9604da133ce411c660774586856904ce205c3f593d514b109a69a687e9102a3904133d4231ca1096637f86dd0d42471a127cfb91f0a0e82125c8af160602046ce40578ca24b8200dc94f0a524cec1f0868526760f4c996824b003604241e0805709824f6412784f9290225ac286881510a2595a127ca5f0a5a3872125c94f268214a2124caf70ad23782114c4c128a9085610a89671d9d08564f0884e824f135c093854704031fdc3a041cb933a266c4d681cb135507e673490e083e72de46ce82af2b7507ae145805e83cf04240ce97e083b31b841a8921283af0d6492088e283ab12fc47541cf86a23fca0e5c2b5249506de8e58b20836b1b04176919f06561cbca9c8479031210cc30e41b38bf25192057c0af033e3bfa0d8c6ad244906b62ba949309dd06ae31f8ab482170ad4085403b8c6200ea0c8d46722f62a6a024c32b0091063637e818928aa4d1c2ba86dd13fa26942e6850e83131a7c25f89fd0db9061e5c2856b2c4229f20bbd3130dea491a0bac619002105ce19489f082a30cac560414b859208a209fc4bf220620ca057c1bf015d04f62678150826f159c26f4131a51a0b4a091c57d07c504061ab8100824300dc44f411792ea188a08ac6ad1191043e29c813c821b147c3e7401d89920072085c63b246d040e1ac8194820318f497a40fd8ace237a065c2d9063e0c840fa80cb2b3d03e60868b2a81ef38c465640f58dbe5352079d02f1cce114c8a140f1a5b62efa076c2731365039616d80e505e6275c92d86230c42051cac240e581e2060c16d9625265604bc92d801105e2449410383d705823fac072814b01d903c602a82db00220aa414492770552021492d86030c4103b616d95030c4103960fb82db01960384b03862081c30b6c550897281970b6c2dc83170636581c46d40c5a4665b3423f407f86b601fa05fd46500d102e607480c8815f067cad240ad8b62450a04ec11d1855020604080838b4e2bf2040c701117901fe2b58643108101c69d48ed080a3185400840138026020c44c95c70ae201c4028870305b6583405680cb10d90146009857100a101c6009857100e20146028960c80e30b6c0098083113201c405c8083113215c438088e12b8e004c0388085089600e404080af05b601fc0fd92ed061a0d22040c01311321c042b888e10c8e09d4040809d06ee21dc224844b1aca02bcb0680f301c1020604188990ae21c044708013010a191c040409d91321c0400986fb0e060064aca82750236020cae3851d05b644940b8809d1c8a1ab4432409d8032571c28c8e4d013a3514a69409d8032146416d9525287e26f4a699423069226c440c835d03e5004e04188990e02571c2b888e10e061bec1e0801309820f941f38085017e180c00c943f0a32565428e92ef06ba02740628e4d0a32490ca4089bd136207cc40c40c59376441c72240bf9132004c1f283db0df6187a057c2492a5d021601982e88027016444c8701002e0f0404195c70ae2238438186fb010a536c53f8037015e07dc0fd85d71d1225f41a0835d0032004a057c0851132020c38095c70e061bec2b888e129b629fc01b83c103ee175c05740b98aa64492042c89901061c043818647017e2264380857101061c0c05c81890c8e571c23d80cd2472062c98f84c7019619ec37d803707aa0eb41e883b30c3e021432d951a817f15c405c81892b8e11ec066923903164c7c4708961007202fc0fb8e88817f571c2b8847b2c7e07ec7e140b98ae22384224844b0aa202e42638597089615444b093a70d924cf205cd2b712c20d2a057ce8906ba0d0400b8013017e031405c80af13922b0ca5e40c5a61e1b544258811018a2a3c8198bf2818b508c62a40bf871e4842057c0b9002e271c057811729ba5534bcc8a8e81734fec9c986370c821c5470940af9106271ca6e40138a3214744d79595013a271c009409d9aaa353c6a29242810b1b14360861e81074644380809d0ae223840428083017202a4057854f0396062caf2864705b641f41068f8124be187a05cc083013a15c4323907b01be02e438088e1010a02a4057854f0e0657942eb818b20fa2c0492f83eb0c3d02e604e826b010902be96e86a72ede3faa04fd1270f2d027604e91910e061c040f2409d8106112c2a88097264a449c02d40838ae2226c04185710aaa133444d80850152536c83e40858c8e221a041c57129b6112c83f407fad7e449408497e080fb03c4103883680f305c41ae93f680d308640004063ad8e45fc4a9405fb016177cb7c87c480bb330465d86551979014e37d9246809f2684a8b404d9dbe08c482d40498d860834024804f009a29b2027c2d90416454c02395a1040e) (ReplayFast.packedGroup 6 0x76ca43800d00c6093c14c88b4816b17641f6404580d2000c2bc86fd0c22011405a959d017a067c2bc959d011e0224046800503b643ac0938f531cfe4ec403181671e8a3d741188872817b1bf405e4127811e02247ba80bd8aa216aa05ac0690c220114b1089810836000cad396650af2166c0c78089011a02f40d78005258a02d40938f55225a160ca6b8f471ef2177c7b84127811202340938f4f1e5644b40b18f4310e6086443c412789ae253205ac08f01123db47ba8f2d02c6049a006c0b5001a02240468e771eaa1cf47a740bd831e02d4006808b011a02c40cf80bb28ea3e2c8018fff0e7a3aaa05dc0b5001a022c04780bc808b184400196650af2063c05a800d0116023c8b9971103b6011405d819f08de489c05ed0151d5e3e3439e9012817706bc2a88476808b191c331808f011211a423990eb1eea3dcc7bb80051cfe3d74338816714c5000eb328045000606a4234819d1bf1011609996650c5e0114a4380bb017a068c0b588b50532093c33f82ca85330a64154807510f60ab443a42a98112220214cc08f01120234a6b8f531cfe44b41188f44849f023c0448f591eba39e421094d71eb505ae044808d0cce242c4618b79123a246c1ab82ad2f5a257205ec0bb008a521c0458089011a02f479a8df91e7239d40ed912d29ae018c7998f3b1e6e10841188b78817b17ec05dc045290e599432397110352067404580891e7e3ce473a8f37085a07ca022c5790dfa18441be8003250610f485e8a192719000e37e915106fa17ec0ce80b5000602f405d808b011237e479f8e75248a3c94a6b8165008a3cea034c9950dfe0cbc59b914f049e260447b8069116900b6016803502d645b20dbc1b71caa569c02a86c306564a2c16c82990552081c2dc8323020e00e49ee82bd02a21324b2042bd836e395414c82a9057a1b0c16c82072b4e0cac2dc92e4857b04ac0a842a9853206dc72a95a700aa1b0c93395c724ed0a660db8e552b4e1b0c195928b05b208240a585b9148106de14c82a9057a21543d881b705b22ed4627957906ba26241a442bd8da21b54b2a9149285d0aa694582a9057a1b4436a8e412caa052c9bd8ab1285e0bc498d42bd90aa1ec40db8299176a2c3462782ad11c50aa658a81b715220a643558bb5161a313c15682a90c820e3c4aa8a470ad2373470083ab2caa585c72841b7857a37340db82bd05862c541c782c90c7e2b4c4738b0c85931a2ca9a8ad3161a18fc50f42c3841a390215ec1b7162a2b4c5da8299057a21543d88ff30026394a15eca5921921b5470d812b285d06de416820d1c8229646e6863f100e38048a481b71c3659541e0852d09f90a6658a8d5283a30b6c4424173853205cc27c81d10552190412a85c305b229f4a828b0d0d8e0af456593110b5a0c1215ec2d9002245b4194973b250e5aaa0b9c64104aa0a64075952912aa431c0b98a3c85330744320829907821dc436a914925310a66b5681d183a2095414c82bb978a571c86341d1857209542e1971b06525ce4b9d943f26a20b640e8864104aa0a64a82866d26e1074600b864104aa170c27c86c903a25c6c194973b0236149414c8353066a1b54a1e884b0d2a1f9451b41d189f20a641ab81d105b21904a1e85ad1f850a6600b82988553063c075835b0c8209542e18955002e159416c82a92e360ca4b9d82bd0576435215ec0170abe03aca82868b0da2212c40885cb078255643368e3285530d6c32080eb12aa005ca82937305521b4415dc6b11ad50aa62b280170c82212c42a88110f62171c2d682bb23b20aa46a042bb802e2e84154d52515110a9e29c852d170d0a6e7cd8fcd02c23b1a13dc6470d0503a6142862a814303a422a827b01410a568a481e4851327bcad7918711dd0a1e717821919550a16103886e827f00e44b0976e82570b64106812b26761b2425f9103145224f40a993d91ef504ae106812b027e187a095c20b050a0a2409582f10be504ae16c86c9050e0a241428153064e193c2bd85f3072604ac49781e48257054c16c812b06110a26143864f0af60b6444490fc850f0a1425f82d926be1b24106813f07e215bc276812d20723f1c1788093019e02440088ac9063d0a1616c85ed1f9104fe09f828505b217447e4413f850e0b6498986c927b204fa143c28505b21b2425f84e5233e2804308805909d50a16aac86f522a109ce0a986c9086a5c72133c2e72b8d09662d7823483231b14a03413787361a5409b4057865e015a0bad2c51e2e145a088c5d7267d02ce91e8111295d015e0ba80b304b21bfc3d09247229e099c00897a328ca185c02b819103ba433403e826916fa4e0440b87eb04e602fc6518aa913d63cbc64c4273973a270c9ea8b948323015c10386ff0022185c13380b304b2491c0c88bb12702205c3f5886f050d06463d0914f28ca02cc0c88069195d064600886170f42453ca3280b304d21bfc36e87a1229e099c05982590d3e491c9c08817017e20243f594650022328c9a68c990e2e56044f589dd0a4e3c8a02bc0110c2e099c05987a1229e015c65a8b4517ae01740c8405780ae1bfc36e86a105e601540088617287e1e848a780b3248e09cca12916505090a1e5ce8ba9269a2e52142c0bf13862cbc5ce8ba90282149c15d42738dfe1b7435080110c2e4dcc3d0914f28ca099c05992472ace1064139912127ea))))) (q (q (q (ReplayFast.packedGroup 6 0x48fc18f41c7a00e411419b9050829700b4495814b0c12086a0d3c0111a3505660168d9e81a718e435682b503ad03360168011049603344aa8a311a35033668c8adb2556365a027cc0d1b3216c40274059805a3644356887f002222cc5bc866700b225544db4059a6e600b486f88a31ad64ac436389fe809f0c1468d404582c23f9a018c173181900b60168031290e07c2017c61f01021882016c5d7008a00c4016832b0c460bc402c86c705b2467c0888291009e00bc2bd867b044a438a016c0590d8e0b648cf8111154e00b4112802f0071011602285d70c39013e02c804e808b175c30f832b0df6491c560402f80b200bc91182110af60b1a018c045006a0ee401182d9006200dc12b83b70a1a105c06e80cd255e1b0c00881a70c3e02040f4404581a6070c0ac80d30616514416c81c7008a076e1028512808b071c0ac801101a65e7c19584cb0cf2071c265850102b2034c008979f26f6076c37986f70c9216ac02295c725e1076e0ac832b0c3e103c069801103b650040f086f50d02446c02292f12b5e251cab2834504ee571a0f0c0670d05076e1788158838f056406980110656104420a927b01be03341bf80e50c0e07a4008911b133e0782069d45105b2034c208841501ba17e42f590c081a7056419581c701a6103c30f8ab11229071e20982d9221617e4282977a835309442db821082b3514416c81a902b2011c0e3861e835306a430e81c7882a104c069814a8353514416c8159a21617ac2fc911f2cda540c0e6850502b1069e36185f50c41067e26484052969063e6a893951a6506263be92b682d747b413a414f92e24bba0a1c6fd03124d1a09bc2671325049e105890482171ec47f94101860e495a07cce6b03f1036e10c89ea817b09b4a1f40bb9c4a2e7c10c8ca4816b036c1b993a30639023e357927e811b5784a2e408b86a62afa044c35704b1021e1b5935480c70f24b718839021501161c881e48007261402289850006023c0448063104a20a442687d90da21b544bc86b30036260404389370c0e2634231838712d9021e001860b029e24a429a894c80c7000c031808f01120234045863112f218b434586d110961e0c08080868117263404589810c0e25e2045c08f011a16d431689790c6e021e10688d480d318c4ac8406380c601a4001845911ed01a60348063122e000c043832905b225e40a3814b0da25614b2a4069808a2612031c917109620443f2882300c601a44c6807712f24b8c00182b92e36046cb9c89330c7e04dc045934f128608444c084c105c501a6028898c80c7245c0318003057201a2031c84b0f0602d412a8062816b245c425881100d218e441192e3119a022e043808b011e5ce419482d92e36081c9a785c7130216b436386a9016a2abc80540b58d8e598c1dd803880d3212c3c18979041a2354031c089011a18f4031826306b60d4c44b95c71151018e044808d04bd0116a11933525c5000e03489170006011446a4003916a000c1ac808b01120234156806304c21bac0cb87610f5e4762031c7850f5a4762001c00311490116031804512d9018e00188a500d2245c1ac8995011e023437e856d15ae21c449b8979130a15aca454045916a01a448b8003114a0d640228907132a159497387630ec21ebc7f9898d0df61924009940d130a24dc4a686df0c6a2c7a022c003114a0ccc4ca800300c601144b68ad714dd0116031899512da25349428963008a1e6c3f38f2f112901162b689950dfa0114001808b118e23dc438832b01f2569a031c04506a22654045808925ce1d6c3b087af11ee454445a86fb1fe62632022c069122d00362b982d903064cac1058945048e3fac09f96412a22050a001c99500d2000c00695c7016a0cac05a80450116023c0448f6100c6402a05ac907001a011448b837b0116023c044808d06a2235447b835f067a40447b4879d034e1e144138101131a1bec45e897925c62612022c00d131201142a8808b011a245c48380b506f623dc1af8ffc816b022c046832b1ff5018e0d195a6808b018c022800d0112023446a819f017a3d3405d80b4817b245c044808d23c23d2415688b481770cac7a540b5922e241c1af88f680c70034b604045801a2624045808d200a25b4045808d20021674801400d801a01149f48087030637e4045808d01123cd4123806328f259842b98183077a1b04263972680c72ce48dd4045801a021c03180b5229246f4260804525fe060483e40b5841a023c0468017122e241c4bc898506a2522a031c57307ee018c4b640b185e20b02022d439038a2122006c00d0c925c82006c00d12da26340558045095224da022c08b011a400413793fd0db64032006c00d0df625b40c180ab126e011448989030156022c04686e106a2263449b856325d218ec3ea87d723722114343833e80c724dc4c68045930a023c04484630faa20848dc863b011602343168907122e1a5cb33400d834e49ba001c6fd0af2000c93786fd21ba0224046800d22d64b24a6b8f510aa61544a5a8f57038e3c9c27d8962801b09b4b3240038dfa063c03496650006011403188b12d820034237923308e6029c9f080ba801b063c0448005290e4b249c5800c80c7000cb32862f031e022c0468a9f02d602d403180b1033e02eca3a90031ffe10b47554063acca000c3178a9f02d602d40c78089000a) (ReplayFast.packedGroup 6 0x2243068d9d016e364403186fd022e2de437c855f0cce034a08ac063022e599407840b78c1203c2031c0290022346c04480f10c1a04540a58d910d5a04bc5bc8c7b1b1a022407886bf1b3a0ad431c80b72eee335c16d8a1d041635fc9408063282635ba08ac12f070a03c400b8115143a451205bcb79029636446ce82b50d5a04bc1c280f10cce30341658357016e287400b8b26829704bc1c280f10cce184c2cf820d1b3a005c6bf8c0d03e61abc1ab8ff5164e4512097c38503c904560789149143a04cca438a2113fa3d7c49a40899b26004468d8089005231ec0a58d99025e176c08b80f10cce2de410c803b008636744fe86130df645246c890db1afe04546b740898112052c0088d1b06a2335c01483d682972b740a58359034d052e6cc85b5025e199c0a58d910c660f620a5c20d011303c404486131b3a069c60682b106ae0e1409785db0cce198c3a88b79157e0b2c7374089825e36440d3866701123032097c5db00522de463d82190052157c08b80f1008627f499780171b1a45246c7411781e21bdc0978d9d2bca052c08b8d6e8297052c6c98159025e367407880470c2636440088667038e02246324159825e36743248c0c822f2de40ac812f1b3a192437b80f12bca184c37985670ad606a408b8219038e00045ff850f13f9071e5bc80f1025e36743098d912116069a08bc14b022e03c46bb8a1d15a906a60978d9d01e2011c08b8c71143a2a720acc0f1025e367408b8011008e07420a5c0f1025e18346ce412f8de603c409786bf0dba03c409786bf0022045c01482db13fa235c51284c70d5104be5bc80111a3600a463d8d930076366208bcb79022e03c437b83f71b3a004409782b51a3504be08b864d002200a43848d910d5a193c31781a71ade335cbba856727ae58846bf40b780521c241bd80b7290e3e74510820320b9045e0088d1b181a36645bc81171b2212f466b41178dee03c4aae8d9d00220b2c0f980290e120dec3048663289e417a079c5b101e5044e0088029003103c60148aad1b3d005600a853128ad0386a5385a081734fa49184065809e0192051c24127b501260778487009102563058028809f1b5400d86d10d66025405180b9243a24bc0278133036e4a1c1e9936c8173025405c9287009d02e605c809501464b0c9ba953a81730254051813b009d028e04a812b01c203c405c80a281e3025409586d50a7e03c44ed817314a903c605c80e18daa1b4435980e0812b03c404a86d526ea592a078c6d10d6650bc36a40e19c6614fc52c40b98c16013a051ce2b02e630fa04ac4d30da9000e001892c80b3000c8cb404980061cda018c0f122e22ff415a8b2e805b122405c4029812a00a4106802d1b22013c00d80e11b1100a602c802d009e36240148011012a1ad4195868f014600c46c885d50092199c604870725e6220a051c059005a013c6c480950d6a00a419582d9002200bc36380a31b3a188c0f98c091e1e16dc329820f0412045c302876911ea442c3ca8112814700b40408d91181a013c04a801b005a1e2c6cc4059802200a419580e50146033423280812b8e0162066d5c703c9028e051925b002200340f240a3805a08346c8802906560394324930508ca58b42af80cc812b00a41958158809f00b46cc802d012a3644014832b16f20044a11881510a2367c02786d50256592a04ac0950b6e00b44958858812b0044014832b0c42187c017804981460792014c02900aa454a014c029005a084c0248b790022025430f820d1b3e27b44288775046607ac6064117842604bc5bc40958d8e0b64014802d03ea24ac2f686a9120a02546c4821300922de40088117025f48bc30381f30466367c3bb86b52769045e04a8049005a08346c88d891b3e28b4070c6b5237d0256016892b00520b6404a81f522a604a4097804904ae4dec2f6861e812b1b24014804922a60254106812b0c3e082c2f68e4e812b454c014802d05b20254070805503ea06a48ad40e1805a02548a9802905b24c740a9805526f648ba04acb790022024c04a925b2f3e23ec48688c52da60ab40e3402985b20bcc014801105b20384364831f2f3e17cc02497e32ee6244409a8f090c3d00a600882d901c21b2418f979f064605542f980290092454c097937b0c3e188c93387490a0a533c08b867b2b8e4882070c0e10296454a070c2d900920784017950301c20b6402481e1005e540c363831f039a00a4008936b0f2a0dfc15090912b0a188c88d827b00b107868a983970297012416c866d1e2a1882014c04905b20044179820d00aa187c10386c72a060c7c083979f039a00e47d0960b00510126008814b03c251fc095804883c30b6436182f31482052c10382d905e6015410686c30022078437986fb07d218742f68fec83c31b0c36e414b8d8600440a581f90595052e016814b1b222de400882f503c20cccb5f8055287e084491792ef03da00041ae82050c3a07cc2ed904527b60a0c3b3877923ba090ca1188190f6255e468d42058d8607e637d86dc83c300b45bc801103f207840f5c2ad1a35078600881e10d860b640f58323053a45e20f5c14b005a4dcc8b6801103c249c43ca97a90d860b6418b81cd254e000498382a1208a07bc10281eb24b21da20f5d05b05ea415411281eb1ef60e948294205808e18720fcc02d181907860a586c305b2)) (q (ReplayFast.packedGroup 6 0xb4375949c805b332c252884d1096170c07a8840801f044c9a084f900be00b408984f900be00ac027884b0156003c9a08207015200e405280170132129416c875d109a193c3558571099e01dc23a8ccb089221040ac813d02e660fc0b88197162505ce2a882e50b31056600b804f10a62024425875d0d9a046cbb482250b022bfc4d390b915d9029601580a50c9e1b348c885710e0e5c6c872976881eb06c4528400f82264d0401584f900be003c016c02b0416044c027884b0fca20441e0802d0b92172c00d86950dd6136470240ab8156082cb67907c81d7081c4a28038818302ac2bf82f10511017e027884b1022508c4c3402d84e641f2015c05f18aa017c015802d0572013c42588110c82044c9a7860f1ca1017e01682b90093013c4c1884a805700b415c804f10962044a11805f0c72012401682b9009e212c40882f50b861b34b8d973906525cec108943f2702172c00081ed03f6028c30d86c704364d541b980c10ede1f1c07586532ba600aa075c04f10a21c4c75c904b045e17c482340c1809e212c408938110a21c4c3ba82f5043e088c15582332f21017e62c8049818201240b98641005a0ae4027884b10220bd42e186cd02265ce419482d908365cec8b682112702508c2e3800103da16cc145805f04461dbc3d280eb0cbe122424790832112186c2a6910a81d70ca438281dd26ee5f8a060c049005a0ae4027884b10a21dd440882f50b865ce45df83292e760844a119467046600040f682230ede1e9432b4049805a0ae4027884b10220124a118e56809300b40b987050572013c42887130b862a6cbc882a52e365ce419482d9009222dc8b2943f03ba4fd40ef8af112724dda024c70506520b641d0973b22da0c7497e8a82805b13e402788550f6200b402482bb00620e32024c4f9009e212c4088048805b03040759621005a129407a82bb0d5606ac00b8158835711940759621005a129407a82bb037903aeb1084f9009e21543d880f503f203ac8ec8b8503562e520fcc46502e506f62e186ab29ce0a0c40540f59096013c27c40eb8032013c42588112c4234cc0d594231a450306075811301824d04bed8299009d0306075804f1096204406080f528462b1207ac0c1153203ac02788550f62476453e40c181d6013c42a87b1109600b407a81bd23b207e452980c083f315a45ca41bd81d606f42b48c2c837b00b454a804f10960aec35581599a96202a07acd330ad22ff4027884b005a451c6684049a846355a016c02d09f2013c42a87b110a6202442582f502e60aec355815901ea571c1998a9313aa2fdc4658c3907120e3429f8f670b4a09fc0de83690091056601695c7002e08e427c804f10962044a119396805b571c01680eb009e212c40882e10b863f0c83485ad02e207e40ac80132aa2171a124c6ab10161a2434986df176658cc5518a5e82b303ac027884b0eba20442e185c70dd618fc322869d0b22056408e8102805b07e40164239a682044a0fcc4c10aea03ac2e181f90d8e013c4258811036e1b4c9a3402d81d6013c4258811005a0e3c11c8641269e0a7469980c11b2a044c307829f15c908e6075838f009e212c15d85c3139e1e2411c8f0d13962a1c6ba8c1084731914a5e402d88ca00b4075804f10961f9411c80eb009e21543d882bb13b62a641248d330b12238a124c04f10961f940878f2f0c7230ca11cc9c314ce2c8c7978b24805b11942cd82bb0c822554075804f10961f94408802d0492508c5878e031e5e296a016c6e505761904075804f10960a7cbb0802d0a7208e214fc04f10aa1ec442587831a660a7c1ae92ef047620c2016c6e50576044c20d80eb0c82013c428871310961e0c4089761006216a453e90c52f22425401688e8853b0aec26880eb009e212c40894230b86539c6d493b685334cec42583c12dc50a5e31f91608507307c2b38c2c85030f0c031427b85ea02fc72a426fa53644ea136d0690b1a46cc96288d884c30474797852129ed01ce99583d700e60914006858f1281097e5a78010842f1c0c32493fc832b00440ca857f128a081c17e4195802248ec10b83df032906d61068e4d015615fc6ae826108ca396c906863904be343410596dd05b606d440c87b107160d741a4824719b9097e1068e4d04c211946ae835104bd09861068e4d1aba193cb10801722aa39640098d0d06a2534a12fcd5d1782396c31c81b50217042c40c4195802201dc72d825f0ae238f458c93411c16193c53282a3032a5c141a6425f8c6239620cacd0d06aa45bc08e85690d5e1bc414b88a70ec6388c2c08bd903290936271824c84670a04145823283cf004416d96bf03ce566a0f8c1f1087a018a12cd341002d095e42f811284a3045c0a8424f86fa1772125d4231cb1090e1ad8c4884834d0c42442258dda066a10dc2d92e720ca4917950284270b64194866c840b1a8c29d42039122018a0fcd52324cd07ce3f6806283d704cc09184c52c55078629e8062838f0f04a3540cb86522c541b586c70195009e0148026836b222c2e541a9894e018a0d3c3c700c504be0148027243a04bc497403d858a1c0c324803c82b3256c56f414b865a00a2097c9fd0db606d208bc61100510456214806281e30f2426a40b78ae6193c055844b07a211f2044ca6500c600a4a4380752b1e0dec7684063822a2b740088d1b01e2) (q (ReplayFast.packedGroup 6 0x5c371824880e72c5c71d814518b1013e62a86ab1cc22c4a024d5770d5600f46278e61161900f602489de80670054065800e803f00cc00f803501a1005600d803d009e212c00b8019001e1aac089820d041e0b64194971b0c16046c3318b15094a179400a8073101601fc04a857303a616ec4708147212641244e0870d034604347b2825b1869025636689cd06a60cd203fc0192e3600540078329041e192c2bf88dd0242247a039c20d2aa9005600c8113001e0ca43058b15094a5c6c08d8209041e083400d803d009e212c3f280170d5628f44058dcf119e0054a2b84db096e3f7c2b8839503fe042408380b5056d00f6087800e8033003c2ea800f007a043c00785710abe083400c804f10961e0c3558dcf00e6202c2b986df176600c462a85491ba501ce007820d057501a6aaa880a807b003c00d810f0d9a1c1c37c401b801e020400d864b0056555401e81130c160f74878809903ba0064018804f00e6212c3c1854b00d2356a01ec02b0036003c089820f007901be3058aac8037003c106806f001e020404a821d0062006c039cc5518b224fc627401b80de044c6f4800f012a5954104886f2abe013c4258081005a1aac039801b1ba601246e640739ab64e64a2595b68037003c040803100de013c42587830a92044c6f480950036106c104886f2abe2144389859b005a2a6c33b870d0956128c22f807306ae01a2039c26501922922037c00f0ada1fbc00c4069801e355c49f80951aa5012632a89c4807b192c1ee950f21e100ae106800f801e00ac5848049007a01a42b7800f12f64c4c6b5952505e20bbc48886c9245e09a472040698226003c908801b007a01249a086ab1ad61ac4367884d189201fc6e44049807a00ac007804904862c22024c00f009201a4908800f156501a6015800f2989012601e800f156d00f6015800f161201246fd803d0036385c35a86cf10961f947978a54807b00ac089802d007a01a49ba820705b225da034c02d005600f455680190e0a46441364049805600b401e800f12f601f4089403d801e391c01e800f1c56295429f86d51096214c404800f1c562c24355811326823724bce8f232a6617fc725403d801e2c2471585651c8e1aac6fd85310daa212c42987e51046202401e8dc90c025e74a998a55023a5c9457a8f2309b6114c72586952e3e18a201ec00f1c5637ec089841b1612114452a85310daa214c404874f10961f942b2800f1ece0474b928f2f15ea05bc18784db090e01bc0dd84bb079a162c3fc87b4805700f4007802b0092392c034800f196a11640ee8e2b12f62c6c6fd853100e627946e44073a1ba0e7412f40698056003c7258e4712f600f402481dd0226013cb8d973906524a344258851027a081c08d8129058237ec00b87e510461c4c27080b71b9248544848e408093003c02495c71a0901260078c4906a655440ee8113001e484409e94bd04b2549a01ec00f005a006402788550f6200f462491d91aa100f6015802d007a193c1f481130032082c2bf804f10aa1ec40078d511c96504c1e880eb039e341201ec02b02263cf40918019009e212c00786ab12f6391c6a88e4b195201ccaa380688057588401588d10c5e11949b3803d009e212c024800f24221aac0ee92351952202a024c8f3005500f601581dd003100ae0248649005602ac00c402b809200ac01e928b00e500f63249303034253aa015c113001e38ac02481eb0092081c09d813d007a15cc470820b1fd6005c01580e1040e3c7c1d788ed01820b02015c017009219241038159027a15cc470820b1fd6504c79e803900560386b29858101c105669268a3f142504f6007801b2292291209dc217003102ae38193fc8093012400c8703015618bc89e94e681570124ae3800f2422588400b85fd001e2a3468240498226571c007804f109602ac9469341246a0122055c0ab009e212cae3800f242200b43558017148a202c91a971b065204a4b9d81d321ee5a848c096a88157013c42a87b1005a18bca73857f01564c0c54040ab801e47646244049801e484435594e72a4e202a016c0ab005a0124ae386ab174a2eec5978a7d0c6e05141ad912310961adc0278b448093012409d802d0b36044c106825714a64d045358a71165e2e1432194bd0a7e270a09dc00f17622d641068e5f041a294c016859b002e2e5459785312d3a52f2087c615022503d6305811281971854556402d805a2ea400c804916d602045df820d019602545da40cb809e21443898b2f13162eea016c00f005a2ea40408bb0805b2ea401680ab801e02a61068bb0805b00b40078bb102262efc4e1813b165e2e5431e85390daa212c0ee8a7d06b6043a016c113005a012410488b7035900b64e182a7005901260078bb0805b1b5442587e513862e745ca8f2f03ba29f2007c02d098213e4007863f009e212c40894230b8e16b49a78e5105b24d72007c4f9001e01246e9402d805a13e202fc2b5172900b6027884b1022508c007802d052e374a016c04f06de212a015c3b503e1003e00781130056193c92f400f89f2013c4258811284613e402f81130056013c42587e50156081c007802d09f20294009802b0d9a1c1c8c840a5ae72032a016d3410bce00e40c590691626297c7028f2f1c39003e01584f9009e212c089805f01564d0432786ab094a003c4fa848d1996) (ReplayFast.packedGroup 6 0xcc319813d0d5a005401740d3841a0094009820f019201a406980c0825701a41ac80c881a704f406980d081bb44e4797408785ba235a010c09f004101b6263858d2619008604980dd004203a40608b1503f603440428069003600ac157800f043207fc08e839905b62c5447282f11f1d008606e80210c160392010c0dd0026024c107834100da00cc09e802103a646644224021898e0084362926680430b6c008840b0d8a021c01081752a89037606e80e9812600cc06880e90c6e006a074c1d3027a0214034801b01925d84adc4097812e083a06ec13d002218541078ac7012e07ea056c033027a02b2049c12f052a03a40498177041e0374095801113ae05f400981d3019d05de2eb93190266175c06e921d072d04be06e8010825b4b1492490b681bb0cb406e812b050a45b4a8940dd81260a1410781fb22920374373809681bb024c09e91490026083c0fd85af26820a140b78abd2675033ea698032812f004c00d89bf00d1024e12d86c1097e05dc09a8093050a499a049c09302561b040bb81d5097e025c1d680dd24a1025e0bb95590dea0bc4923409382561b040bb81d5097e22740c8840f0126556437a924705da219a049c12b0d8205dc0ea840f097e2274096813504b61394a598093012e033c9e08513247204bca3f417784b61b040bb931928360a4498c825b0d8212fc142960e84b7096c2eb931884b7185c360812b097e04d409681d521460c4a06ec0dd0ed659ca12cc617005104ae0a586c9025612fc12c813524cd0966364812b097e583c98c4257841a006a129c3510191093628081f0848b06a433b415f86ae032209fc18305b619741a7409fab8e00960c1809f03ba00942bc82db041625141a7813f048a13342ad844d1281027e416815f030615cc04f84c70ab6155cac982db2c15027e2b98183013e156c2ab84992cc1027e09d84cd099e027a0afc2530ae6060c0fd820d041e114412b80c1049600cc0b5824d02be10fc9e881f884af003485b4253905a02da126c20f03f616bc060824b02d652da125c0c109520252078c0f101ea0ad403242498ada163498b42438ada163426385552852155a062c0c5144508a61148057010a015c0ee81ff023a01a2114c11b045109062b785548227106c089410f8836043a031c42500c508e62138062846710ac031422f885a018a03ac07500c5089629b8062844712b4031421f885e018a10ec52b00c5086e1fd8062842f148c03142138a5e018a108d37913710816102878c83fb084cb8d40b9ab5e02e20f4c63f04d5028624180a0830b0d44925416d87620932098c057026103162e1885a80f300a40ac402f954a01e45034015823a07fa009c211002607f49a08063005e07a42af84c1231e3f7c2088015041e0f94325816d0b7e0bc43f6401583fa4d040098fdf005e07a4260918f0822018c2af80150c8e00440148185018a0dec0ac8a4a802b170c00a81fc805f07f40f483ab005e0e1c0f4402f842207f49a0802e802707f49a0801301c90846034856b016d07f60348569010900be01781e9812a159403441e3878a018a0d0c0950192281c034400d810600340e182bf27e500364fa808325e227d404181e513ea070c04181e92796020c006963e81070044041803281c3038403280490c7e00b2041c051041e0b14381864901061a0c32981a103fa4d6a0d0c60f0106580c16287030c921a0c2e9846503c5020ea4d81a107221c0c32482c50ca6014410786f901062284b3591cd03fb08ec50141a18c1e4f9c0fe87030c920b14307821101be037437c808303c61be4b3581a1239a081cb5e825284230b1432482172455003e007827a841f003c7264195801e06520dac00f03690826007824a8113003c04441ff801e299207bc00f01ed07ee0078e5483f3003c44941ed801e27ca0efc00f1351074e0078518839f003c27441bd801e22fa036c00f00d906ee00787ca8363003c3ac41ad801e17a20d5c00f22dd065e00789e682e7003c906416f801e30720b5c00f15550566007958e828f003c3c04145801e5a0a09ec00f2b2904ee00789968243003c4c84113801e1512087c00f0a8d04360078e0e820f003c64340f5801e3492078c00f1ba903ae0078c9681c3003c5d340d1801e2f02065c00f187903260078d5c8183003c72d40b7801e376205ac00f1a1902ae0078e22812b003c71e4085801e382a03fc00f18c501ce0078bd480df003c5ab4069801e2c62032c00f1705013e0078b2c8093003c5c9403d801e381a019c00f1cb100b62b1853301e100ae0078cc28037003c62d4019855a31aa00ad3410c45003e00780f5002a003c12b802b00322c5401580150032006c007811306525c6c17b88f9016a0902015c00f041a003c00a8257001e0054556802b00321b34016888f07c20bdc0b5827504120bbc6b286cb27b900b6015800f002a2ab436682f7010a4f64a9286cb05b629e2015c06f001d005600780f5002a006c00b800f00661294016802b0196312c024402d8066005400d800f005a0834abb80cb009e315401e8c58809f1294abb8017009e34241a995551105013eabb80170c6e00f449083531a1501269b889208067003c10680150036005c01695c700660194425884d00d21b9c024804f18a10126ae386e700ca212c355807300ca2134ae3804880d3005c35580692b8e)))) (q (q (ReplayFast.packedGroup 6 0x8c04980050d96009416d81ab012e07ea012c00f024628d2011c00f000a0044196916d0043020c30d40058022008404f8005001e4d04196820f006616c409e81ed0046009400d801305b61ab4007835b108a218400a87850ec2046c0cc81712a2a098a012c09f00d1008e0028021013e01a400780112682006c04d80b6804300140078011065a58840d68013041e00cc2d8813d268207b400a800f00224d040198005065a5884009820f0d5a07b40d684c10bc645b42d8813526da3e841e98407077e10fc0a29314802b2af413a4005801e00449a0832d03da001410786ad03fe024c0418207002a00848e5812325f604cc7af812705d6060408c4021827a004c0078093015602dc0348095016a092c2938968802b081c007934124b6049c105856f002a0f4c27740158072062c0174005801e024c38280110aea171409d81bb00fa003c098806900224d0405b822929de006c04d800505e23ca2007c0850d5e0344011801b004a003c00a81ff004202ac54d88390fca3cbc034809f0059008600a80850d5e0344011801b004a003c2788021020600aa00ac015002200dc011820f0036009401e809f00d20d6c067403d8046083c068800f00360abc05a882f006500de007866f0c1605aa016c1ab0057022c05a4025802a003c00b802501b2083c0198013013e008c00d80d112de02d2012c0850ace02da011c085041a083c0078023016e0a5c40b88090fd61f642b381f9004a1b8433780150142441c1aa806903ba092c04a8461100210fc0558573098e15542c085a2804b008c05b800f041a083c33780a10ace0f2414b88170fd600ac05a824b004a119c03480ad032604ba015c0150022003c3378229260207a425c93750155008e01186af0109008e0118069002600540ca80b506aa06ac0508845102a0834104820e8047193c00a90dd073a00ac1608037006a008c66e402b873e0242007c0d1018200f4024800f011a00aa007c00f0442003c00a971b0236005c041804f1be2032c08680510972083cb9d802d09b5013e042800f002a5c6c08d8083003602ac028934d041e5cec016c7e9102a519c0fe81fa801f005404180512f52014400a8083001e5cec1c1400f802a00443078077002a020c01081ff00a2083c02787030622000405080f7001e03ac039802d00fd013e00a8083009e01bc1a980e08057003c015405180a20052024c0c11516030400a801100ca021201ec085018200f402480890129023656380148113005400880658c1e07fc040820f03f616bc055852101aa119405b4049802a092404a403d83fe030401e811b023a0194024402d86a600b4083406580d200cc00a8329002a580c0418021016a00ac00d870300ca5b0c107406586a6028405b945d011a203c04c8573237227e40d74049802a07fc060803d023a01a405580770ae602dc06b803313a6083a01ec0150022183c00a81ff065200f4024802b04c202aa024c049002900f600a803d009307fc29980690ae601dc06b80b70066432c107403d802a020c01081fb0ac200440a3801b00ee02dc04d819b0ebe204ca338615041d005607a80c1010a00f403480c90d5e00f400980f501420d6400a804901a6039c165819700ca03446c080f905e2398a032c35d216e05c401e8013015603740ff4049814206ac8fd87a911e2034201ec0a1007a019402480c9010a02dc35785670112006c09e8ff506ba023c05a82e12c49023e06480890036057c019813d011e1e1c158825c8113032400680b503560d4404787b11fe60342024c04901ea019401e80a1005200cc07881fb02d606d40cb861b011210fca3440f18052182c10781b5006603444b7801a8113192c7f2915480cb03d4060403d807a012604f80b4807b0324015812102ea0b541a88333002e056407a81ff066200f403280f1011100f60ff801701ea159c01e8049056a0226044800f04de4dd40de417586660dec0ac80f501420cc473881732ee90486199837b02b203d40508121036a065c1658b1c824303d400b81210c9e08341f4833105821d2c311412181ea065c00d8bdb0065040e0d58021015503d6090800d016a0484106820f010a05d409089f5002e028401985b102ee0f0407a80c9016e00340d586af10c21d8440587a90c9215c4a098475087e4c541c48069066e005408140f5801a077c1a8941301e905de09089f5002e028412980ac82eb00cc0648121041a083c1a894ec825f0a8c27041218242119400d813d0192005c050808501a21abcada412b88ca005a046c23d0119048609081d301a2006c034812b01020792095c0b70136032415680850142083c0fc8a272bbe1e1c348808e8243027c0d880b7010a159c4ab820f03f20284056411f8c7e083410740a18142083c074c6330065039e06980e8814300cc31b825680835c04339402f8ab6564c2ab400d81a627d4106820f006616c4319813d001a55bc35680250026095403480c90256025401786f109821d8c97790b7041608ec1238171031600e498a8aa523460e8c21f804101425e1c120402f810a00940958121019201a4106820f006616c4319813d01a6003433786ad0026095404a88450de220543d88763005e00ac97790b7034208ec0b8836106c6111c98a8aa523460e34247811f0eca039c969913f283e000a017c08501920094034820d041e) (q (ReplayFast.packedGroup 6 0x40048015004613c442392470c321bd401f9141038a4ce483c96f30516102421c92a90a123afc76885dd20da41cc7e880e32efe12249cf871b20121ecc2a8941720e100fe0028023108e1b0401b819f007e1994bcf838106f6498c87d81c9224e0154748403f800a176c01180690c2e491c4238093006e08b40008009002a41e483a96f320ee102421c92a9092a3b448369073007e16746f880bb07922ca4038821923a20ce46404023800a176c01b800900b6015c30c80230cd61df4250849f160d008e02d801500a20a3400285db00b60144b9e802326ae15742ac869f0bdd008e02d8009004641d47e884f520ed01460028057006e176c116800100120054b7986650312014202dc06300b501a633180658c320012031c0050c32176c331405b80b6001401b85db045a0004004801500ae062414696f280b700547088009004641dc83390748047001402b802280a7015c0e1838080a30004061908709ea3f4a008c011001a0dea027d06f00c641ca01bc00500ae00da025ca0d056a298a01bc0152b5d002600280570011004e8a78004801300140048117000a002416c835d0d860c8418f80052762004c014801502a2024c923815302aa1bcc37a97e3275a07d49d195a12b4e037c02a913500b6081413b9167034648e2009c2590009002600280090026185ca4340338c120012009c005006e2764004956d0026185c03a40138012083400280090c2600dcab682cb2fa2004c7634019802a0792004c015006e1c44004801919e6085ca43956d0066276200cc037001255b400c80370012024cbd980150e22084c5a34043a1ba01ea00cc07513b1002601b80150e22006467980932f66002400280370c225f54ab6804304320bfca328619002a012c16590e70186101416081e48097001401b86112faa55b4a3296a90096013201ec76d18d900662788037002a1c444ec8527003200143089465006e55b400a871113b2149cbea8055009a5aa40028619002a2b8200cc005006e276401e86112faa1864ab6801528ca0bcc35386a105be056c00c820b009a2b84b54404d800a1864308843921ea601c0614019806e0bfcab682cb26e65f448a68019053500f600280370c225f5405f956c806f00140068617000a003430c925b2d7e0d7485b810925de07dc02a80392e7e08ec16d8015029e00dc37a86110dae198c7bd84ef007a013c000821905f238cc026870d00a2007445c851b1c35014609696be809b000402691c91fb5013e0178bb114062eea01ec005001a18441ae92ef0c3208ec01e802f167e280c59d403d800a0d74977973f0002003430c86110cc6053c01e805d009900f61be96be806f0d7497796bf03ee015405e925b216e042401c86f9001e06941134015800a00541ae80370c2e00f485b92ef2d7e496c08481f700aa139c01c80bd2cca089a01ec005006e008430894650c2e186400a802b2ada5f54be98001043200f4be88bc318da3304024c10b28cd00f600280210056005401b86112faa55b4a32800104320bfc30b97d30b5e51fc67986fd0dba1a8486682f3023601f4bd984b901fa322201bc005002a00ac010947f001a521c679956d13b20874019c0751db500661578018802b00ac00a402f88062ed2015c05700090056010801500470decb1f96bf05b601aa00ac005004251fc37e80152242008c015402da0da08cc839402b800a1b7435f8ed1004b41d411c822f20de58f48364023800a008400a86fd0c3209c4b464021800a1bf48a84015800a51fc00a820d0042006e011801a802b0014a3f8015004a006e17985e100350096002801528fe008eb99824e802b001400a86fd13864334011837d000a0bbc038800100861afc308818d07ea06cc0f94023800a1bf417986a10db90056002947f22da056c00a801b0043270c002905101da1834a32800100e21864a43401ba1ee05ea00ad13503ea0054000837d00e10056002947f22da056c12789c280270abc96b400d85b6004401488d7000a003401382db0db2521c049811103e2131c00e81da801b0014b5f80150026006c37d80530042003c23c800d2c350086421807b21ba2be200dc0052d7e05b416d925b0c3a43b435f8431022100562eb8013800a004401481e7143a050c0f2400f8afa001402b857503c9003600280270dba083435f83f70c390016006820d001a0014040801300410016007800d065a052c002819705960394198802510d5004e007800d065a05f40498026801b003cb10801b016e008c01589f5000a003c10786ad004600340ef80130356047c4228815027606840ac8015269e07ea00ac6c709820b641f586a905c616b46b280148057008c00d802b000a003400281df039e083c356801303561bc43d8800502e60e32015c0050191008e00d816f000a074c009820f015a003c0e380208037008c00d8023006604f410785b1000a074c0098234804b001403c40238046003c9a08623000a00340d5820f0d5a03a400289f50341008e002800d001e4d0403c402183ca0016007809300224d04196820f000a0ca40529723035600841b3816f03f616bc0d6801307b100860418005001e0044196802109860fac30d4021800a0ca40079723014a5c6c008934126d900160078011065a00140108011001e024c00286cb065a008c9b984c11401008e0078011065a) (ReplayFast.packedGroup 6 0xfb45df87232a39041e2f881f081bb037410a4087839a021c04240e981ae03a2081c0951fb1014605580508017002c579405981fe0be402c40fd8136000207dc019247903de0058aea808f0064023800d002203dc84c8ef100ea02e207bc019001a03da07cc49d0d4e09343b440f7810a03d484f822f1dc903d605a81a7017902261018dfa8097022c0d38281011100ae015804a807b00ac01e40878056021a002c613000903ce015818e81e300ac46940ed805656ba075c02b039502be01580ae81d300ac9b440e780562b82072c02b04e1038e015844e81c32b5c00240df805619f206ec02b0b110366015956c81af00ac56c40d3805621b2068c02b0525033e0158ad0819b00ac56940cb80561c42064c02b19e5031e01588d6818749e400240c180562b3a05fc02b0ead02f601597d2817700acbea40b98056276205bc02b2fa102d601597b281630fdc00240ad8056439a055c02b2c7d02a6b328004814b57c400240a1805655c204fd1730009026e36d800481331bf400240978db2001204ac6c10009024e35f8004812300ac693408f80562b2a046c02b1a79022e0158d32811300ac690408580560dea041c02b141502060158a0c80ff00ac504407d8c22001203dc60d000901e601582ca80ef185c002407380562ff2038c02b18d901be0158d5a80d700ac6a840698056355a033c02b1aa5018e0158d4680b708c4010400f805e43dc749800500c63e7c02d800f0c2200641038021045608c47c9406380560014007861904e22b84b32801e80b700ac002800f0c32016a018c02b0061016e16580311f3d003e7db800f1f5e08e402d400f80c6019c007921880cf4cb4002860900c60eb4a8b40639f6e3eb4117805ba90e3a4a02bc02b2ed5007e015801e80ab002c5774053805603ec05c405180564ae2027c02b00320742003c02b000d013626b81250402043a023c02b290e0064008800d138655b4772909f02ca059c7ee92451f4d010611281e11be100a60498027804e0002010c0410ae600ac0028b6b00422ea44e180291762184c5df8047165e3f843d788090082167c5ca80170a66169430b8222808f02a4014c02b16d6008400c8b450d5a011c5c28037002e0134020802903b220b45ac404d805600840238b85006e005c35685c316d600645a28b2f0c8207645ac813f03c9011e01586ad16d600845d48019168a158c31f81d916b20334015800517762dac0108ba90ac6270c00c8b450d5a18fc0ec8b59001a0fdc5df84a9008207ac5ca85330b4a58d4402404180560794010cba5004100fe996802f85e20002010c005005601045d8803f170a000401089c3005e078c4fe800d0022024cab68b9507da089484d402f800a00ac5dd803f170a01045d8863f0d5a18440238b95009a58840329157177e00bc0794047807e270c0208bb1177616c45c28047173a148406a40478042090a020c0050c2e001401f8b850c262efc3048bb50352011c5ca8093173a1ae410d8040809b00fc0c34041977e2eec20185b50081011e01580050dfa18245da8613177e00fc5c28b6b0d5e159c5d28403107a2cbc2b68870807f00142bb86fd007e184437c802b16d6191c3278bbf165e00bc063403f800a00ac01b8b95138600842bb86fd044a0034008956d219a00b432397110062417201bc0050002024c9a089fc805b4cbc00240298c662eea012c02b000a00040149487001a00445d489fd0e22293403a80931be2008e1128ee6801f003c049963d1e25004e31d824480172e5401580050032326400984f11a660d640008027147218440a0800b004a0bec3c987ab0f4e008a012c02b000a00040138611001634cc1ae97b3216e074422d8757037e4fcc7df82b500471864704401f8eae0b4200cc00506560002009c0131be2379400ad2850009004e2cd800980560792000c0050032001401180010026011c01486170c2200540048a5914c6283452a8a0514bd005600280010052184430b8023002a004c0238e3b1c7238ac6a39597288d0026002800900020094023802d0a663822004c005000200a4308801f004a5f8c00980152b42569c02a8023008e0b64361800920ea00dc8ad81b7009a5aa416590e701624abc0614037800a0004014800920ea1b0c16c861122b60c8c0e68023002649c48ef924d2d5100b600280010052184430b8023004a004c004802d1a6637ec70082b5270254641c5402d800a00040148611003e0094bf195a700aa046c30b80230026011c16c86c3001214cc83a915b064607340168d531aa201343cc96a91a4e477c41682ca805b002483a8023056a019c82c4023800a00940008029008e0b643618009177e008c8a989c30236185c3088b950a6641d48ad832302722ec45da938102d21d3c40b401980020b6400c9153025200a4361861114d1006600080130031009600280010052024c30b8250804700545d4401b9dd63b243388ee48003001401b8053000200b4011800900362962000c03f006e00b41168001004a001430c884700120b4487b8070807f00b40118bb4805b0014308802580220024a438ed120e6087c83a40238012176c011948700223b440128009004600442ed8037045a000401696f30126521c768907304664864836402d8012521c76885db007e494c016403f8012521c0278ed08047001401b85db045a))) (q (ReplayFast.packedGroup 6 0xc002811100ca0084278807d14aa06e452c8149029a16bc16b810504321aec72e869b0eea00ac11b402d8006008400c807d047e3a62014c0030042025400c807d010a02e40148e9f2e1e08fc75a4029803202e404284f1001a04e477c8ead0b1a4b0402140258006006400680250052021401680b90066290cba3802f1d3e3a3407f84f7009a3b8c21a8ee0805b00640148085001a00b409c803f016a1484064403f805e285a016c01900520214006803f0a420324016403f803200a40428089016a3a7a019c0190052021400680b91dd2290c27a802d9ebe3a7a014c003000a009c007807d05b600b404f811900660034017803f00b600a402780210032259c15a8041008e3a1475084d70131011e001800d00fa058c27a89f71d0d01060068ea902c63a5a01fc07b010100b6001800505b6003c00c807d0b4e00b407e81190c9e042405f80d2806700140108a6314aa00ac52c80138c72004a013c0650005009608f8e110a422932011c57305b6060c0504013abb24d3a006c0210006006403e94650006003403e80671d7a003400c8060801b000c032800d1dce004600c8026801b000c010807d001a006416d804f018e3af475382f900220ad476780ad00ba3c1a008c0191981003600c8003004201f402c80bb056a3b3c0568f851e0e3af432a82191979001603b80038032521c00680050cde008400880b5017208940018013056a015c0254003800a19bc001861c802700cc00c8011001a02ec002866f004202e403a80b5044a521c33180690caa3c1a008c0110102003400889fb000a008415a83510f4e1eb438980131456001433780030c3a003400889fb06a2008401186af0dc2006408680eb0ad23fd401f802501c2276a01fc0230ad20014010800d002227ec1a887a70f5e202410982230b49008e07180118022521c002866f004201d40118ee70116010415a8ec900f2038477281151dc2083407b400580220034a438019007e022c002802100b2008c04140058102022c0498005001a521c00c80d9017203d411280751de603dc05280c1021e047474a403f800600fc023809701e2029406240978032003401f804701762964049c09d0041011e0068019008e024c0108059013a298a049c021000a003400c8097034e024c0028097003202744f5908b13b615c4058409d8022521c011409780220034a438019017a035a049c0b900ea089404980b7024a027408080c0808f026432380f9001500fe01f804701320014010800d003202d405180ab012e02bc090863f0f1d011e008800d290e0064023802100b2008c5314047801a521c00c800501ee011c06c80b901ea01d41128ef2808f001407b8011290e008407781a71dc2426c10f804681df0044a4380d78046295201fc0210032003405d8011290e00fc06280ef000a01d406b80f728923b8201fc019001a02ec0089487007e001407b81071dc201d452c41078502041a01fc019001a02ec00894870042008c52b4037807e00da06ec03f01b9010601f8040808f00fc02340f5807e03d2092c03f0255048e01f83f2824300fc10140f3807e03ca08fc03f1be1005e01f801681fb03f40bc4119807e26d208bc03f2895044601f8540821f00fc421410d81fa2232084c0fd1161041e01f8c8a816b00fc05a410181fa437207cc0fd21b503de01f83ec811700fc04540f1807e03da077c03f1465038e01f8a3881af00fc6f940c5807e37fa059c03f1c0102be01f8daa815700fc64c40a7807e3812051c03f1bf5026e01f8de4813300fc7044097807e33ba049d0950ee65b2a02ac03f01160ad402a40878032021a046c01928c9016e00c805a80bf00fc045805f1c11002e01f800a811300fc04c80190b8a15e4005407b807e022c290808c80c30864038405b800e034202cd65f00dd012e03a8ece80873ba474f917d1d19009e0558026804701d40114037817202d429980ca80030404000402988b60002013cf890001003e04b8000800701f40148001004e01f4a43803300f6176c1f6810703e217e42f5800f0086012c001805900f243a407880e312920a3c06b825504f2535c01b8ee11d8621a405182f505f23a84059815c806f087c856904d214e07bcb578627091e00da02ccecb043e4182025d035043e3ada001c00f00fa521c019802707da041c13e805b1de23bdc0778671005e3a3c00180111dc1000e000807d290e00cc01383ed001e3bc40838ef70912018402181f10126176c0018ef501f2442c0808ea10372058c02c401180320042021c00f00fa521c019802707da07c42fc807b020e3bcc81b8043021208c48314043800201ec03e9487004e00cc1f68107001e42bc0f885f9206e0a2c85584890bb60a9403c90e9209e09540f794d721525abc3138037adc21dfa007c00100fa521c019802707da07c42fc807b020e012c007803704663b3c75e8f0700f243a414782551d8a535c0f78f01233a1f44b574037801e00cc03e80270e46521c78180750189003e019807d004e045400784d70111009e03e8037004e00540044037800200dc03e80a70136010a053c01900fa521c0f8810d081a103c2f58919012602cc057810f014e131c283410f800215fc0d7847705da08449ce40af812602bc23b85530aa2144a025c72300960ad43e98dc5050237da086c07d004d042e17580008213) (q (ReplayFast.packedGroup 5 0x46481b401d80420064040801b93d600ec52f40118042006400d85210022328c03d803b1c39006e0108019011602ac01d80a68023008400c85330022018c657803b1c71003600380210032003400d802701323304531908b0a66148462c8e3b1c420404121401b802e000a006c003001a005e032806e80270194531400d800e003401085af00320c0c01386ad0132330462c8e3b020215e454b8dd7022e076406a8d0b00da3882006c0210b5e1ab400c859b002e0c0c0138099198231640808a971bae07648948d0b0236008a003c001000e009c729400780ce00840038013001a1ea47f9400d800a0084720800d01663c346e681010212313c728896f1a0d004e0028007001e390400680670166296400c835706a2313c683810105b6394408c8dcd018e16c41e480452251001e00680b314b2001c2908e331c3600462bc858d0185003600280030166019c7208021019a2c342b480651ca618e47f993b70f51001e001807d14b214cc0594001804e006c00880010b3600640068021000e013c01b8ec9003e00aa003c00300fa004c52c80130082001c009802d0042004400c802b13d60be47584013801e008400d8011000e00042cd8019001a14cc004801f006e004c16d925b216e05fc133801d033a00e410580dc803f006c003803e803700042cd801900a1004e2cd81230a66026a008c00300ca00042cd80e6800f00042cd80192782014c00180010b3600640068087258a42dc01b8ec900ca000c00389c3010e00042cd8019001a4b1485b803700fa003cb87804100fe0ad452b40078006021c000859b0032003496290b7006e4f04299805300ca017c7644001800601f4012806500420004526801900a2037c07680e7001208b40038103080a0044065925b026e1dec10580310429004600180650002039c03e80df003203b4116800700a200fc5264007800600040328021003201f49628087216e032c75a801b050d000601280290026001c00f8001000600140198019001a00440328021012a3a7c74d802f0216081c1058e85003a046475084d7016a015492d89928003000c0028025012a01f407d8001006a132c50040338006019401e81c10065007e001800500ca006404f859301c2007c01ec0311d3500ce0028019003f45b40ab40138006019400f80e50151001e001807d006600f4002800300ca0a940108019000e034402c80bb002602f201ec003006600340b1813900ca008400c807d011a00bc743821505f200f2019c139002200fa014c003004a01942788019001a01f408987f10e8600a402782db018e00b40198a590083008400c80db1d6a03a40158eb08067) (ReplayFast.packedGroup 4 0x10f7000601f40018007000200140108019196a01ac0328e4b0076391a000c0030002005c00180010026000c0008007001a00640048003002216bc0058065162d002e005811d04c2009c710800f0a66005471d400f801644a40078dd68023000c01080112116019462c401180060064004c06519810006006800700420064000866f0c72004415a800900f2006c1818bd68037006c00586ad0042006484581851532007c5f3856903ae059416d80c71cc9006e010801913d6422c4ed4009800e008400680110032006c00585af0032008c00480250f92035400e402581c2002c0128ae704c23222011c639001600040b385330a42008c004802581c200546da40238016159c1e488c106b2033c00ec01515f500460058081002214cc03d801500c500460108081003201c419d8073011e002c3e48091001f0384004400d800a001c01080190002003400e8011001e022c03886bb04320cec0398101012203cc2b3879910ba3c340b088170f221fac34c8300801f19bc01082b5001e01e400f83570091007e010801917ae08640c2901d009e2f9a007c66f00420064080800f01563224786883900ba0aca007c0050202008415a800f043200ec0c280a71a12374c02782db0792)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36131 : (runProg 6 (evenMask 217) (s36131,get4 s36131 0) p36131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h80 h82 h84 h90 h94 h104 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36131 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R Z7338 u104 104),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),(R Z4828 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,Z5249,Z1790,Z1790⟩,⟨Z2658,(R (R Z5782 u63 63) u127 127),Z2658,Z2658⟩⟩,⟨⟨(R Z189 u76 76),(R Z4008 u76 76),(R (R Z7744 u28 28) u108 108),(R Z189 u76 76)⟩,⟨(R u7 Z1139 7),Z4923,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,Z5457,Z1977,Z1977⟩,⟨(R u116 Z2922 116),(R Z6726 u104 104),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4408 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),Z5040,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2226,(R Z5573 u117 117),Z2226,Z2226⟩,⟨(R u126 Z3304 126),(R Z6870 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4707 u63 63) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1604 u127 127),(R (R Z5144 u84 84) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2401,Z5673,Z2401,Z2401⟩,⟨Z3527,(R Z7043 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3801,(R Z7589 u28 28),(R u65 Z22 65)⟩,⟨Z942,(R (R (R Z4848 u63 63) u76 76) u127 127),Z942,Z942⟩,⟨Z1822,Z5268,Z1822,Z1822⟩,⟨(R u116 (R Z2717 u84 84) 116),(R (R Z5815 u63 63) u127 127),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨Z270,Z4114,(R Z7793 u108 108),Z270⟩,⟨(R u71 Z1175 71),Z4957,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z5479,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z6756,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z461 u26 26),Z4486,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1390,(R Z5062 u84 84),Z1390,Z1390⟩,⟨Z2246,Z5602,Z2246,Z2246⟩,⟨Z3355,Z6898,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z682 80),(R Z4740 u76 76),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1654 u94 94),(R Z5173 u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2477 u16 16) u64 64),Z5708,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3610,(R Z7124 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,(R (R Z7623 u104 104) u108 108),(R u1 Z40 1)⟩,⟨Z1046,(R Z4874 u76 76),Z1046,Z1046⟩,⟨(R Z1893 u45 45),Z5298,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u62 Z2790 62),(R (R Z5856 u63 63) u127 127),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4206,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1217,Z4985,Z1217,Z1217⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z5507 u63 63) u127 127),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z3047 121),(R Z6819 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z503,Z4570,Z503,Z503⟩,⟨Z1484,(R Z5099 u84 84),Z1484,Z1484⟩,⟨Z2262,Z5633,Z2262,Z2262⟩,⟨Z3420,(R Z6961 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4765 u76 76) u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1712,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1712,Z1712⟩,⟨(R Z2556 u117 117),Z5738,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3645,(R Z7217 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,(R Z7707 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1100,(R Z4901 u76 76),Z1100,Z1100⟩,⟨Z1945,Z5424,Z1945,Z1945⟩,⟨Z2858,Z6031,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z333 71),Z4332,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1274 121),Z5007,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2162,(R (R Z5541 u63 63) u127 127),Z2162,Z2162⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6848,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z548,(R (R Z4618 u63 63) u127 127),Z548,Z548⟩,⟨Z1558,(R Z5120 u84 84),Z1558,Z1558⟩,⟨(R u62 Z2360 62),Z5654,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3456,(R Z6995 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4803 u76 76),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1752,(R Z5231 u117 117),Z1752,Z1752⟩,⟨Z2633,Z5758,Z2633,Z2633⟩,⟨Z3692,Z7265,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R Z7353 u28 28),(R u1 Z7 1)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z4833 u76 76),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1796,Z5255,Z1796,Z1796⟩,⟨(R u116 Z2694 116),(R (R Z5787 u63 63) u127 127),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4024 u76 76),(R (R Z7754 u28 28) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),Z4927,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2938 57),Z6737,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4420 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,(R (R Z5046 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2233,(R (R (R Z5583 u63 63) u117 117) u127 127),Z2233,Z2233⟩,⟨Z3318,Z6884,Z3318,Z3318⟩⟩,⟨⟨(R u109 Z641 109),Z4722,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5150 u84 84),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R Z2426 u63 63),(R (R Z5679 u63 63) u127 127),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3545,Z7052,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3808,(R (R Z7593 u28 28) u108 108),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R Z4856 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1829,Z5274,Z1829,Z1829⟩,⟨Z2740,Z5840,Z2740,Z2740⟩⟩,⟨⟨Z292,(R Z4135 u84 84),(R Z7804 u108 108),Z292⟩,⟨Z1187,(R (R Z4965 u63 63) u127 127),Z1187,Z1187⟩,⟨Z2044,(R Z5490 u117 117),Z2044,Z2044⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6761,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4511 u63 63) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1421 90),(R (R Z5069 u84 84) u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2250,Z5608,Z2250,Z2250⟩,⟨Z3373,(R Z6907 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z689 80),(R Z4745 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1672 1),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2490 80),Z5714,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3615,(R Z7141 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R (R Z7648 u28 28) u108 108),(R u65 Z63 65)⟩,⟨Z1060,(R (R Z4885 u76 76) u117 117),Z1060,Z1060⟩,⟨(R u109 Z1899 109),(R (R Z5302 u63 63) u127 127),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u126 Z2813 126),Z5860,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4218,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),Z4989,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2123 121),Z5516,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z6830,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z515,Z4582,Z515,Z515⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5103 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u109 Z2323 109),Z5638,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3427,Z6971,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),(R Z4772 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,Z5211,Z1729,Z1729⟩,⟨(R (R Z2584 u18 18) u52 52),(R (R Z5742 u63 63) u127 127),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3653,(R Z7228 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R Z7719 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1106,(R Z4906 u84 84),Z1106,Z1106⟩,⟨Z1956,Z5436,Z1956,Z1956⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6493 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4348,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),Z5014,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5547 u117 117),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u62 Z3189 62),Z6853,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4666,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1579 u63 63),(R Z5125 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2367 62),(R Z5659 u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3501,Z7003,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4811 u76 76),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1757,Z5235,Z1757,Z1757⟩,⟨(R u116 Z2640 116),Z5769,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3712,(R Z7273 u104 104),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,Z7364,(R u1 Z14 1)⟩,⟨(R (R u82 Z913 82) u84 84),(R Z4839 u76 76),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1813,Z5259,Z1813,Z1813⟩,⟨(R u116 Z2700 116),(R (R Z5801 u63 63) u127 127),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4042 u76 76),(R (R Z7763 u28 28) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),Z4932,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),Z5468,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2942 57),Z6741,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4448,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,(R Z5052 u117 117),Z1376,Z1376⟩,⟨(R Z2237 u108 108),Z5589,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3333,Z6890,Z3333,Z3333⟩⟩,⟨⟨Z657,(R (R Z4729 u63 63) u127 127),Z657,Z657⟩,⟨(R u80 Z1638 80),(R Z5154 u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2432,(R (R Z5697 u63 63) u127 127),Z2432,Z2432⟩,⟨Z3574,(R Z7097 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R Z7601 u108 108),(R u65 Z30 65)⟩,⟨Z976,(R Z4862 u76 76),Z976,Z976⟩,⟨(R Z1839 u52 52),Z5279,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u62 Z2774 62),Z5845,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z296,(R Z4178 u84 84),Z7822,Z296⟩,⟨Z1197,(R Z4975 u117 117),Z1197,Z1197⟩,⟨Z2053,Z5494,Z2053,Z2053⟩,⟨Z3018,Z6807,Z3018,Z3018⟩⟩,⟨⟨Z484,Z4532,Z484,Z484⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5090 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2254,Z5614,Z2254,Z2254⟩,⟨Z3384,(R Z6913 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z705,(R (R (R Z4750 u63 63) u76 76) u127 127),Z705,Z705⟩,⟨(R u65 Z1694 65),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z5720,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,(R Z7154 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3862,(R Z7688 u28 28),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1074 u117 117),(R (R Z4890 u76 76) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1924,(R Z5307 u117 117),Z1924,Z1924⟩,⟨(R Z2821 u117 117),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z325 71),Z4242,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1233 u84 84),Z4993,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2136,(R (R Z5520 u63 63) u127 127),Z2136,Z2136⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6839 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z531,Z4594,Z531,Z531⟩,⟨(R u62 Z1504 62),(R Z5110 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u109 Z2336 109),(R (R Z5642 u63 63) u127 127),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3439,Z6975,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z751 71),(R Z4777 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1739,(R Z5218 u117 117),Z1739,Z1739⟩,⟨(R u82 Z2596 82),(R Z5748 u117 117),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3668,(R Z7248 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z156,(R (R Z3978 u76 76) u84 84),(R Z7735 u28 28),Z156⟩,⟨(R u82 Z1114 82),(R Z4910 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1968,Z5444,Z1968,Z1968⟩,⟨Z2888,(R Z6533 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z361 71),Z4358,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5019,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2189,Z5556,Z2189,Z2189⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6858 u104 104),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z599,(R Z4679 u117 117),Z599,Z599⟩,⟨Z1584,(R Z5129 u84 84),Z1584,Z1584⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5663,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3508,(R Z7018 u108 108),Z3508,Z3508⟩⟩,⟨⟨(R u1 Z825 1),(R Z4816 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1761,Z5240,Z1761,Z1761⟩,⟨(R u116 Z2645 116),(R (R Z5773 u63 63) u127 127),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3725,(R (R Z7283 u104 104) u108 108),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,Z7577,(R u1 Z18 1)⟩,⟨Z926,(R Z4844 u76 76),Z926,Z926⟩,⟨Z1817,(R Z5264 u117 117),Z1817,Z1817⟩,⟨(R u116 Z2709 116),Z5808,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z247,Z4062,(R Z7771 u104 104),Z247⟩,⟨(R u71 Z1169 71),(R (R Z4936 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),(R (R Z5472 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z6751,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,(R (R Z4468 u63 63) u127 127),Z436,Z436⟩,⟨Z1386,(R (R Z5056 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2241,Z5596,Z2241,Z2241⟩,⟨Z3341,Z6894,Z3341,Z3341⟩⟩,⟨⟨Z677,(R Z4734 u76 76),Z677,Z677⟩,⟨(R u80 Z1649 80),(R Z5162 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2452 u127 127),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3591,(R Z7114 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R Z7613 u104 104),(R u65 Z34 65)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z4867 u63 63) u76 76) u127 127),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u116 Z1854 116),(R Z5294 u117 117),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 Z2783 62),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4194,(R (R Z7843 u104 104) u108 108),(R u7 Z306 7)⟩,⟨Z1206,Z4980,Z1206,Z1206⟩,⟨(R u57 Z2086 57),Z5500,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z6811,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,Z4554,Z493,Z493⟩,⟨Z1464,(R Z5095 u84 84),Z1464,Z1464⟩,⟨Z2258,Z5620,Z2258,Z2258⟩,⟨Z3390,Z6924,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4756 u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),(R (R Z5188 u84 84) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z5733,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,(R Z7169 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3868,(R (R Z7693 u28 28) u108 108),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1079,(R (R (R Z4897 u63 63) u76 76) u127 127),Z1079,Z1079⟩,⟨Z1935,(R (R Z5311 u63 63) u127 127),Z1935,Z1935⟩,⟨Z2848,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z329 71),Z4316,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4999,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2157,Z5532,Z2157,Z2157⟩,⟨(R u116 Z3106 116),(R (R Z6843 u28 28) u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4606 u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u62 Z1516 62),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R u109 Z2345 109) u125 125),Z5650,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3447,Z6984,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z798 80),(R Z4782 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1746,Z5222,Z1746,Z1746⟩,⟨(R u82 Z2605 82),(R (R Z5752 u63 63) u127 127),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3677,(R Z7254 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z163,(R Z3991 u76 76),(R Z7740 u28 28),Z163⟩,⟨Z1129,(R (R Z4917 u84 84) u117 117),Z1129,Z1129⟩,⟨(R Z1973 u104 104),Z5452,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u116 Z2905 116),Z6720,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4368 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,Z5027,Z1358,Z1358⟩,⟨Z2200,(R Z5568 u117 117),Z2200,Z2200⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z6864 u104 104),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z626,(R (R Z4691 u63 63) u127 127),Z626,Z626⟩,⟨Z1600,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1600,Z1600⟩,⟨(R u126 Z2390 126),(R Z5668 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3519,(R Z7033 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z4822 u76 76) u117 117),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1765,Z5244,Z1765,Z1765⟩,⟨(R u116 Z2649 116),Z5777,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3750,Z7325,Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3757,(R Z7339 u108 108),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z4829 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,Z5251,Z1791,Z1791⟩,⟨Z2659,(R Z5783 u117 117),Z2659,Z2659⟩⟩,⟨⟨(R Z190 u84 84),(R Z4012 u76 76),(R (R Z7749 u28 28) u104 104),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),Z4924,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),Z5458,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2928 u104 104),(R Z6727 u108 108),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u1 Z398 1),Z4411,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1366 u28 28),(R (R Z5041 u63 63) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2228,Z5574,Z2228,Z2228⟩,⟨(R u126 Z3305 126),(R (R Z6874 u104 104) u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4712 u117 117),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1605 u127 127),(R Z5146 u84 84),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2408,(R Z5676 u117 117),Z2408,Z2408⟩,⟨Z3528,Z7044,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3803,(R Z7590 u28 28),(R u65 Z23 65)⟩,⟨Z943,(R Z4849 u76 76),Z943,Z943⟩,⟨Z1823,Z5270,Z1823,Z1823⟩,⟨(R u116 (R Z2718 u84 84) 116),(R (R Z5816 u63 63) u127 127),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨Z288,(R (R Z4118 u63 63) u127 127),(R Z7798 u104 104),Z288⟩,⟨Z1177,Z4959,Z1177,Z1177⟩,⟨Z2033,(R (R Z5480 u63 63) u127 127),Z2033,Z2033⟩,⟨(R u121 Z2961 121),Z6757,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z462,(R Z4500 u117 117),Z462,Z462⟩,⟨Z1391,(R Z5063 u84 84),Z1391,Z1391⟩,⟨Z2247,(R Z5604 u117 117),Z2247,Z2247⟩,⟨Z3357,Z6900,Z3357,Z3357⟩⟩,⟨⟨Z683,(R Z4741 u76 76),Z683,Z683⟩,⟨Z1659,(R (R Z5174 u84 84) u117 117),Z1659,Z1659⟩,⟨(R (R Z2478 u16 16) u64 64),Z5711,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3611,(R Z7128 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,(R Z7627 u108 108),(R u1 Z42 1)⟩,⟨Z1049,(R (R (R Z4875 u63 63) u76 76) u127 127),Z1049,Z1049⟩,⟨Z1894,(R Z5299 u117 117),Z1894,Z1894⟩,⟨(R u62 Z2792 62),(R Z5857 u117 117),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4207,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,Z4986,Z1222,Z1222⟩,⟨(R u121 Z2117 121),(R (R Z5508 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z6821,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z505,(R Z4575 u117 117),Z505,Z505⟩,⟨Z1485,(R Z5100 u84 84),Z1485,Z1485⟩,⟨Z2264,Z5635,Z2264,Z2264⟩,⟨Z3422,Z6963,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1723,Z5208,Z1723,Z1723⟩,⟨Z2560,(R Z5739 u117 117),Z2560,Z2560⟩,⟨Z3647,Z7218,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,(R Z7708 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1101 u18 18),(R (R (R Z4902 u63 63) u76 76) u127 127),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z1948,Z5429,Z1948,Z1948⟩,⟨(R (R Z2872 u117 117) u127 127),Z6127,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z334,Z4334,Z334,Z334⟩,⟨(R u121 Z1276 121),(R Z5008 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z5544,Z2171,Z2171⟩,⟨(R u62 Z3181 62),Z6849,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z550,(R (R Z4619 u63 63) u127 127),Z550,Z550⟩,⟨Z1559,(R Z5121 u84 84),Z1559,Z1559⟩,⟨(R u62 Z2362 62),Z5656,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3458,(R (R Z6996 u28 28) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4804 u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1753,Z5232,Z1753,Z1753⟩,⟨(R Z2634 u52 52),Z5759,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3696,Z7266,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R Z7356 u28 28),(R u1 Z9 1)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z4835 u76 76),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1799,Z5256,Z1799,Z1799⟩,⟨(R u116 Z2695 116),(R (R Z5788 u63 63) u127 127),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4026 u76 76),(R (R Z7755 u28 28) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z4928,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),Z5464,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),(R Z6738 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4423,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,Z5048,Z1373,Z1373⟩,⟨Z2234,(R (R Z5585 u63 63) u127 127),Z2234,Z2234⟩,⟨Z3319,Z6885,Z3319,Z3319⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4726 u63 63) u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5151 u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2427 u45 45) u63 63),Z5691,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3547,Z7056,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3818,(R Z7594 u28 28),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R (R (R Z4858 u63 63) u76 76) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1831,Z5275,Z1831,Z1831⟩,⟨Z2741,(R (R Z5842 u63 63) u127 127),Z2741,Z2741⟩⟩,⟨⟨Z293,(R Z4140 u84 84),(R (R Z7808 u104 104) u108 108),Z293⟩,⟨Z1189,Z4966,Z1189,Z1189⟩,⟨Z2046,Z5491,Z2046,Z2046⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6767,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z473,(R (R Z4512 u63 63) u127 127),Z473,Z473⟩,⟨(R u90 Z1424 90),(R Z5070 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2251,Z5610,Z2251,Z2251⟩,⟨Z3375,Z6909,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z691 80),(R Z4746 u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u1 Z1675 1),(R Z5178 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z5716 u63 63) u127 127),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3616,Z7146,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3859,(R Z7651 u28 28),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1070,(R Z4887 u76 76),Z1070,Z1070⟩,⟨(R u109 Z1902 109),(R Z5303 u117 117),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u126 Z2815 126),(R (R Z5861 u63 63) u127 127),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4237 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1230 u84 84),(R (R Z4990 u63 63) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2125 121),(R Z5517 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3069 u127 127),Z6831,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z517,(R (R Z4586 u63 63) u127 127),Z517,Z517⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5105 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u109 Z2325 109),(R Z5639 u117 117),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3428,(R Z6972 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z746 71),(R Z4773 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1734,Z5212,Z1734,Z1734⟩,⟨(R (R Z2586 u18 18) u52 52),Z5744,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3661,(R Z7234 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3895 u76 76),(R (R Z7723 u104 104) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 Z1108 82),(R Z4907 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1957,Z5440,Z1957,Z1957⟩,⟨(R Z2876 u127 127),(R Z6495 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4350,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5016,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5548,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u62 Z3191 62),Z6855,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4670 u63 63) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1580,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1580,Z1580⟩,⟨(R u62 Z2368 62),Z5660,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3503,(R Z7005 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1758,Z5236,Z1758,Z1758⟩,⟨(R u116 Z2642 116),(R Z5770 u117 117),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3713,(R Z7274 u108 108),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,Z7371,(R u1 Z15 1)⟩,⟨Z917,(R Z4840 u76 76),Z917,Z917⟩,⟨Z1814,Z5261,Z1814,Z1814⟩,⟨(R u116 Z2703 116),(R Z5803 u117 117),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4046 u63 63) u76 76) u127 127),(R (R Z7765 u28 28) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R Z4933 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),(R Z5469 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2943 57),(R Z6743 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4459,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1378,(R (R (R Z5053 u63 63) u117 117) u127 127),Z1378,Z1378⟩,⟨(R Z2238 u108 108),Z5591,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3335,(R Z6891 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z669,(R (R Z4730 u63 63) u127 127),Z669,Z669⟩,⟨Z1639,(R Z5155 u84 84),Z1639,Z1639⟩,⟨Z2434,(R (R Z5701 u63 63) u127 127),Z2434,Z2434⟩,⟨Z3575,(R Z7102 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,Z7604,(R u65 Z31 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z4863 u76 76),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R Z1844 u52 52),Z5282,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u62 Z2777 62),(R (R Z5846 u63 63) u127 127),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z298,(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z7823 u104 104) u108 108),Z298⟩,⟨Z1199,Z4977,Z1199,Z1199⟩,⟨Z2054,(R Z5495 u117 117),Z2054,Z2054⟩,⟨(R u57 Z3020 57),(R Z6808 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4539 u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1447,(R Z5091 u84 84),Z1447,Z1447⟩,⟨Z2255,(R (R Z5616 u63 63) u127 127),Z2255,Z2255⟩,⟨Z3385,Z6919,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4751 u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R (R Z5183 u84 84) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2515 57),Z5723,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3620,(R Z7158 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R Z7689 u28 28),(R u65 Z68 65)⟩,⟨(R Z1075 u117 117),(R Z4891 u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1925,(R Z5308 u117 117),Z1925,Z1925⟩,⟨Z2825,(R (R Z5867 u63 63) u127 127),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),Z4244,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1234 u84 84),Z4995,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2141,Z5525,Z2141,Z2141⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6840 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z535,Z4598,Z535,Z535⟩,⟨(R u62 Z1509 62),(R (R Z5111 u84 84) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u109 Z2339 109),(R (R Z5646 u63 63) u127 127),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3441,Z6976,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z787 80),(R Z4778 u76 76),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1740,Z5219,Z1740,Z1740⟩,⟨(R u116 Z2598 116),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3670,(R Z7250 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z158,(R (R Z3979 u76 76) u84 84),(R (R Z7736 u28 28) u104 104),Z158⟩,⟨(R u82 Z1115 82),(R Z4911 u84 84),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1969,Z5445,Z1969,Z1969⟩,⟨(R (R Z2899 u52 52) u64 64),Z6713,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4362,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5020 u63 63) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2194,(R (R Z5558 u63 63) u127 127),Z2194,Z2194⟩,⟨(R u126 Z3201 126),(R Z6859 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z620,(R Z4680 u117 117),Z620,Z620⟩,⟨Z1585,(R Z5132 u84 84),Z1585,Z1585⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5665,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3509,(R Z7022 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u1 Z827 1),(R Z4819 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1762,Z5241,Z1762,Z1762⟩,⟨(R u116 Z2646 116),Z5774,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3727,(R Z7284 u104 104),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R Z7578 u28 28),(R u65 Z19 65)⟩,⟨Z938,(R (R Z4845 u76 76) u117 117),Z938,Z938⟩,⟨Z1818,Z5265,Z1818,Z1818⟩,⟨(R u116 (R Z2714 u84 84) 116),(R (R Z5810 u63 63) u127 127),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z267,Z4064,(R Z7772 u108 108),Z267⟩,⟨(R u71 Z1171 71),Z4952,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z5474,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2948 57),Z6753,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z440,Z4471,Z440,Z440⟩,⟨Z1387,(R Z5058 u84 84),Z1387,Z1387⟩,⟨Z2243,(R (R Z5597 u63 63) u127 127),Z2243,Z2243⟩,⟨Z3351,Z6895,Z3351,Z3351⟩⟩,⟨⟨(R Z678 u16 16),(R Z4736 u76 76),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1650,(R Z5163 u84 84),Z1650,Z1650⟩,⟨Z2454,Z5705,Z2454,Z2454⟩,⟨Z3593,(R Z7118 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3828,(R Z7614 u108 108),(R u1 Z36 1)⟩,⟨Z1023,(R Z4869 u76 76),Z1023,Z1023⟩,⟨(R u116 Z1860 116),Z5295,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u62 Z2786 62),(R (R Z5851 u63 63) u127 127),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4196,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1207,Z4981,Z1207,Z1207⟩,⟨(R u57 Z2091 57),(R (R Z5502 u63 63) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3033 57),(R Z6813 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z496,Z4562,Z496,Z496⟩,⟨Z1469,(R Z5096 u84 84),Z1469,Z1469⟩,⟨Z2259,Z5622,Z2259,Z2259⟩,⟨Z3412,Z6925,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4757 u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R Z5734 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,Z7175,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3873,(R Z7696 u28 28),Z88⟩,⟨Z1084,(R (R Z4898 u76 76) u117 117),Z1084,Z1084⟩,⟨Z1936,(R (R Z5312 u63 63) u127 127),Z1936,Z1936⟩,⟨(R Z2849 u63 63),(R (R Z5872 u63 63) u127 127),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4326,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5000,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2159,Z5535,Z2159,Z2159⟩,⟨(R u116 Z3115 116),(R (R Z6844 u28 28) u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4608 u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u62 Z1520 62),(R Z5115 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z5651 u63 63) u127 127),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3451,Z6985,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1749,Z5223,Z1749,Z1749⟩,⟨Z2613,Z5754,Z2613,Z2613⟩,⟨Z3689,(R Z7256 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z164,(R Z3999 u76 76),(R Z7741 u28 28),Z164⟩,⟨(R u7 Z1132 7),(R Z4919 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1974 u104 104),(R (R Z5453 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u116 Z2909 116),Z6723,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4376,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1362 u28 28),(R (R Z5028 u63 63) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2207,Z5569,Z2207,Z2207⟩,⟨(R u126 Z3301 126),(R Z6865 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z628,(R (R Z4692 u63 63) u127 127),Z628,Z628⟩,⟨(R Z1601 u127 127),(R Z5138 u84 84),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2391 126),Z5669,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3522,Z7040,Z3522,Z3522⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1773,Z5245,Z1773,Z1773⟩,⟨Z2651,(R (R Z5778 u63 63) u127 127),Z2651,Z2651⟩,⟨Z3752,(R Z7333 u28 28),Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,Z7340,(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z4831 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1793,Z5252,Z1793,Z1793⟩,⟨Z2665,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2665,Z2665⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4014 u76 76),(R (R Z7750 u28 28) u108 108),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z4925,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),Z5459,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2933 57),Z6731,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4418 u63 63) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1369,Z5042,Z1369,Z1369⟩,⟨Z2230,(R (R Z5576 u63 63) u127 127),Z2230,Z2230⟩,⟨(R u126 Z3306 126),(R Z6878 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z637,(R (R (R Z4719 u63 63) u117 117) u127 127),Z637,Z637⟩,⟨Z1606,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1606,Z1606⟩,⟨(R (R Z2422 u45 45) u63 63),Z5677,(R (R Z2422 u45 45) u63 63),(R (R Z2422 u45 45) u63 63)⟩,⟨Z3531,Z7047,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3805,(R Z7591 u28 28),(R u65 Z24 65)⟩,⟨Z958,(R Z4850 u76 76),Z958,Z958⟩,⟨Z1825,Z5271,Z1825,Z1825⟩,⟨Z2729,Z5838,Z2729,Z2729⟩⟩,⟨⟨Z289,(R (R Z4119 u63 63) u127 127),(R Z7799 u108 108),Z289⟩,⟨Z1182,Z4960,Z1182,Z1182⟩,⟨Z2041,Z5488,Z2041,Z2041⟩,⟨(R u121 Z2962 121),(R Z6759 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z464 u26 26),Z4506,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1392,(R Z5064 u84 84),Z1392,Z1392⟩,⟨Z2248,Z5606,Z2248,Z2248⟩,⟨Z3359,Z6901,Z3359,Z3359⟩⟩,⟨⟨Z685,(R Z4742 u76 76),Z685,Z685⟩,⟨(R u1 Z1663 1),(R Z5175 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u16 16) u64 64),Z5712,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3613,(R (R Z7133 u28 28) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3839,(R Z7633 u28 28),(R u1 Z44 1)⟩,⟨Z1051,(R Z4883 u76 76),Z1051,Z1051⟩,⟨(R Z1895 u45 45),Z5300,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u126 Z2809 126),(R Z5858 u117 117),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4208,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,(R Z4987 u117 117),Z1223,Z1223⟩,⟨(R u121 Z2119 121),Z5509,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),(R Z6825 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z512,(R Z4576 u117 117),Z512,Z512⟩,⟨Z1487,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1487,Z1487⟩,⟨Z2267,Z5636,Z2267,Z2267⟩,⟨Z3424,Z6965,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4769 u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1724,Z5209,Z1724,Z1724⟩,⟨(R Z2581 u52 52),Z5740,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3649,(R Z7223 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3878,(R Z7713 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1102 u18 18),(R (R (R Z4903 u63 63) u76 76) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z1949,Z5431,Z1949,Z1949⟩,⟨(R (R Z2873 u117 117) u127 127),Z6191,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4342,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z5009,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2180,Z5545,Z2180,Z2180⟩,⟨(R u62 Z3182 62),(R Z6851 u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z555,(R (R Z4620 u63 63) u127 127),Z555,Z555⟩,⟨Z1564,(R Z5122 u84 84),Z1564,Z1564⟩,⟨(R u62 Z2364 62),Z5657,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3498,(R (R Z6997 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z4807 u76 76),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1755,Z5233,Z1755,Z1755⟩,⟨(R Z2635 u52 52),(R (R Z5760 u63 63) u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3708,(R Z7267 u104 104),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,(R (R Z7357 u28 28) u104 104),(R u1 Z12 1)⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1805,(R (R Z5257 u63 63) u127 127),Z1805,Z1805⟩,⟨(R u116 Z2697 116),Z5796,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4030 u76 76),(R (R (R Z7759 u28 28) u104 104) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),Z4930,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),Z5466,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z6739,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4424,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1374,(R (R Z5050 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2235,(R (R Z5586 u63 63) u127 127),Z2235,Z2235⟩,⟨Z3326,Z6888,Z3326,Z3326⟩⟩,⟨⟨Z646,(R (R Z4727 u63 63) u127 127),Z646,Z646⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5152 u84 84),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2428 109),(R (R Z5692 u63 63) u127 127),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3550,Z7062,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3821,(R Z7596 u28 28),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),(R Z4859 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1833,(R (R Z5276 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2744,(R Z5843 u117 117),Z2744,Z2744⟩⟩,⟨⟨Z294,(R Z4154 u84 84),(R Z7811 u104 104),Z294⟩,⟨Z1193,Z4967,Z1193,Z1193⟩,⟨Z2047,Z5492,Z2047,Z2047⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6770,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 Z476 90),Z4516,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1427,(R Z5071 u84 84),Z1427,Z1427⟩,⟨Z2252,Z5611,Z2252,Z2252⟩,⟨Z3380,Z6911,Z3380,Z3380⟩⟩,⟨⟨(R u80 Z693 80),(R Z4748 u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1689 65),(R (R Z5179 u84 84) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z5718,Z2507,Z2507⟩,⟨Z3617,(R Z7147 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R Z7662 u104 104),(R u65 Z65 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z4888 u63 63) u76 76) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u109 Z1908 109),Z5304,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u126 Z2816 126),(R (R Z5862 u63 63) u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4239 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1231 u84 84),Z4991,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5518,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3071,(R Z6834 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z518,(R (R Z4587 u63 63) u127 127),Z518,Z518⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5108 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u109 Z2332 109),Z5640,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3430,Z6973,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z748 71),(R Z4774 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,Z5216,Z1735,Z1735⟩,⟨(R u116 Z2589 116),(R (R Z5746 u63 63) u127 127),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3663,(R Z7238 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,(R Z3903 u84 84),(R Z7733 u28 28),Z141⟩,⟨(R u82 Z1109 82),(R Z4908 u84 84),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1959,(R (R Z5442 u63 63) u127 127),Z1959,Z1959⟩,⟨(R (R Z2877 u117 117) u127 127),Z6497,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4352,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1317 90),(R Z5017 u117 117),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2187 u122 122),Z5549,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 Z3192 62),Z6856,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4671 u63 63) u127 127),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1581,(R Z5127 u84 84),Z1581,Z1581⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5661,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3505,Z7010,Z3505,Z3505⟩⟩,⟨⟨Z811,(R Z4814 u76 76),Z811,Z811⟩,⟨Z1759,Z5237,Z1759,Z1759⟩,⟨(R u116 Z2643 116),Z5771,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3715,(R Z7278 u104 104),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R Z7384 u108 108),(R u1 Z16 1)⟩,⟨Z919,(R Z4842 u76 76),Z919,Z919⟩,⟨Z1815,Z5262,Z1815,Z1815⟩,⟨(R u116 Z2704 116),Z5804,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4047 u63 63) u76 76) u127 127),(R Z7767 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),Z4934,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),Z5470,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),(R Z6744 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4466 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,Z5054,Z1379,Z1379⟩,⟨(R Z2239 u108 108),Z5592,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3337,Z6892,Z3337,Z3337⟩⟩,⟨⟨(R Z675 u16 16),(R (R Z4731 u63 63) u127 127),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u80 Z1640 80),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2438 109),(R Z5702 u117 117),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3579,(R Z7103 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R Z7607 u104 104),(R u65 Z32 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R Z4864 u76 76) u117 117),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u116 Z1847 116),(R (R Z5284 u63 63) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2780 62),(R Z5847 u117 117),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7824 u104 104),(R u7 Z302 7)⟩,⟨Z1200,(R (R Z4978 u63 63) u127 127),Z1200,Z1200⟩,⟨Z2055,(R (R Z5498 u63 63) u127 127),Z2055,Z2055⟩,⟨(R u57 Z3021 57),Z6809,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4540 u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1455,(R Z5092 u84 84),Z1455,Z1455⟩,⟨Z2256,Z5618,Z2256,Z2256⟩,⟨Z3386,Z6920,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4754 u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),(R (R Z5724 u63 63) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,(R Z7159 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3864,(R Z7690 u28 28),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1076,(R (R (R Z4893 u63 63) u76 76) u127 127),Z1076,Z1076⟩,⟨Z1928,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1928,Z1928⟩,⟨Z2826,(R (R Z5868 u63 63) u127 127),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4251 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),Z4997,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,Z5530,Z2145,Z2145⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6841 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z538,Z4602,Z538,Z538⟩,⟨(R u62 Z1510 62),(R Z5112 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z5648 u117 117),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3443,(R Z6978 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4780 u76 76) u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1743,Z5220,Z1743,Z1743⟩,⟨(R u116 (R u82 Z2599 82) 116),Z5750,(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩,⟨Z3671,(R (R Z7252 u28 28) u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z161,(R Z3983 u76 76),(R (R Z7737 u28 28) u108 108),Z161⟩,⟨(R u82 Z1121 82),(R Z4914 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z1971 u104 104),Z5447,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6715,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4366 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,Z5023,Z1341,Z1341⟩,⟨Z2196,Z5566,Z2196,Z2196⟩,⟨(R u126 Z3202 126),Z6860,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z621 u45 45),Z4682,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1590,(R (R Z5134 u84 84) u117 117),Z1590,Z1590⟩,⟨(R u126 Z2386 126),Z5666,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3512,(R Z7023 u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z4820 u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1763,Z5242,Z1763,Z1763⟩,⟨(R u116 Z2647 116),(R Z5775 u117 117),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3729,(R Z7289 u108 108),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,(R Z7584 u108 108),(R u65 Z20 65)⟩,⟨Z940,(R Z4846 u76 76),Z940,Z940⟩,⟨Z1819,Z5266,Z1819,Z1819⟩,⟨(R u116 (R Z2715 u84 84) 116),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨Z268,Z4100,(R Z7778 u108 108),Z268⟩,⟨(R u71 Z1172 71),Z4954,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z5475,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),(R Z6754 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z453,Z4475,Z453,Z453⟩,⟨Z1388,(R Z5059 u84 84),Z1388,Z1388⟩,⟨Z2244,Z5599,Z2244,Z2244⟩,⟨Z3352,(R Z6896 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z679 80),(R Z4738 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1651 80),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2459,(R (R Z5706 u63 63) u127 127),Z2459,Z2459⟩,⟨Z3594,Z7119,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,Z7615,(R u1 Z37 1)⟩,⟨Z1032,(R (R Z4872 u76 76) u117 117),Z1032,Z1032⟩,⟨(R (R Z1866 u104 104) u108 108),Z5296,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u62 Z2787 62),(R (R Z5852 u63 63) u127 127),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z310 7),Z4200,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1210,Z4982,Z1210,Z1210⟩,⟨(R u57 Z2093 57),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3034 57),(R Z6814 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z499,Z4564,Z499,Z499⟩,⟨Z1470,(R Z5097 u84 84),Z1470,Z1470⟩,⟨Z2260,(R (R Z5624 u63 63) u127 127),Z2260,Z2260⟩,⟨Z3413,Z6926,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4758 u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R Z5190 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z5735,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R Z7178 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,(R Z7701 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u18 18),(R (R Z4899 u76 76) u117 117),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z1937,Z5418,Z1937,Z1937⟩,⟨(R Z2850 u63 63),Z5979,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z331 71),Z4328,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5001 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2160,Z5536,Z2160,Z2160⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6845 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R Z544 u76 76),Z4610,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1553,(R Z5116 u84 84),Z1553,Z1553⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z5652 u63 63) u127 127),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3452,Z6986,Z3452,Z3452⟩⟩,⟨⟨(R u80 Z800 80),(R Z4801 u76 76),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1750,Z5229,Z1750,Z1750⟩,⟨Z2629,Z5755,Z2629,Z2629⟩,⟨Z3690,(R Z7260 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z166,(R Z4002 u76 76),(R Z7742 u28 28),Z166⟩,⟨(R u7 Z1135 7),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1975,Z5454,Z1975,Z1975⟩,⟨(R u116 Z2911 116),Z6724,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z387,Z4380,Z387,Z387⟩,⟨(R Z1363 u28 28),Z5036,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2209,Z5570,Z2209,Z2209⟩,⟨(R u126 Z3302 126),Z6866,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u109 Z629 109),Z4698,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1602 u127 127),(R Z5141 u84 84),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2393 126),Z5670,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,Z7041,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z849 65),(R Z4826 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R (R Z5246 u63 63) u127 127),Z1787,Z1787⟩,⟨Z2655,(R Z5779 u117 117),Z2655,Z2655⟩,⟨Z3753,Z7334,Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R Z7343 u28 28),(R u1 Z6 1)⟩,⟨(R u90 (R u82 Z895 82) 90),(R Z4832 u76 76),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1794,(R Z5254 u117 117),Z1794,Z1794⟩,⟨(R u116 Z2693 116),Z5786,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z194,(R Z4022 u76 76),(R Z7751 u28 28),Z194⟩,⟨(R u7 Z1145 7),Z4926,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),Z5462,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2937 57),Z6735,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4419 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,(R Z5043 u117 117),Z1370,Z1370⟩,⟨Z2232,(R (R Z5580 u63 63) u127 127),Z2232,Z2232⟩,⟨(R Z3315 u127 127),(R Z6880 u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u109 Z638 109),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5148 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2423 u45 45),Z5678,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3534,(R Z7049 u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3806,(R (R Z7592 u28 28) u104 104),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),(R Z4853 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1827,(R Z5273 u117 117),Z1827,Z1827⟩,⟨Z2735,(R Z5839 u117 117),Z2735,Z2735⟩⟩,⟨⟨Z291,(R (R Z4120 u63 63) u127 127),(R Z7803 u104 104),Z291⟩,⟨Z1183,Z4964,Z1183,Z1183⟩,⟨Z2042,Z5489,Z2042,Z2042⟩,⟨(R u121 Z2963 121),(R Z6760 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4510 u63 63) u127 127),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1393,(R Z5068 u84 84),Z1393,Z1393⟩,⟨Z2249,(R (R Z5607 u63 63) u127 127),Z2249,Z2249⟩,⟨Z3372,Z6905,Z3372,Z3372⟩⟩,⟨⟨Z687,(R Z4744 u76 76),Z687,Z687⟩,⟨(R u1 Z1666 1),(R Z5176 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2484 80),(R Z5713 u117 117),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3614,(R Z7140 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R Z7645 u28 28),(R u65 Z62 65)⟩,⟨Z1054,(R Z4884 u76 76),Z1054,Z1054⟩,⟨(R Z1897 u45 45),Z5301,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 Z2812 126),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4214,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1228,Z4988,Z1228,Z1228⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5515,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z3059 121),(R Z6829 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z514,Z4578,Z514,Z514⟩,⟨Z1490,(R Z5102 u84 84),Z1490,Z1490⟩,⟨Z2268,(R (R Z5637 u63 63) u127 127),Z2268,Z2268⟩,⟨Z3425,(R Z6967 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z742 71),(R Z4771 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,Z5210,Z1726,Z1726⟩,⟨(R (R Z2582 u18 18) u52 52),Z5741,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3651,Z7224,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3879,(R Z7714 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z1103 82),(R Z4904 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1950,Z5434,Z1950,Z1950⟩,⟨(R Z2874 u117 117),Z6245,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z337 7),Z4344,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R (R Z5011 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5546,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u62 Z3183 62),(R Z6852 u108 108),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z561,Z4654,Z561,Z561⟩,⟨(R Z1578 u63 63),(R Z5124 u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2365 62),Z5658,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3500,(R Z7000 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z4809 u76 76) u117 117),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1756,(R (R Z5234 u63 63) u127 127),Z1756,Z1756⟩,⟨(R Z2637 u52 52),Z5768,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3710,(R Z7268 u108 108),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R (R Z7358 u28 28) u108 108),(R u1 Z13 1)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z4838 u76 76),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1808,Z5258,Z1808,Z1808⟩,⟨(R u116 Z2698 116),Z5800,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4032 u76 76),(R (R Z7760 u28 28) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),Z4931,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z5467,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),Z6740,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4434,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R Z5051 u117 117),Z1375,Z1375⟩,⟨(R Z2236 u108 108),Z5588,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3328,Z6889,Z3328,Z3328⟩⟩,⟨⟨Z652,(R (R Z4728 u63 63) u127 127),Z652,Z652⟩,⟨Z1637,(R (R Z5153 u84 84) u117 117),Z1637,Z1637⟩,⟨(R u109 Z2429 109),(R Z5694 u117 117),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3572,Z7096,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3822,Z7598,(R u65 Z29 65)⟩,⟨Z969,(R Z4861 u76 76),Z969,Z969⟩,⟨Z1836,Z5278,Z1836,Z1836⟩,⟨Z2772,Z5844,Z2772,Z2772⟩⟩,⟨⟨Z295,(R Z4162 u84 84),(R Z7814 u108 108),Z295⟩,⟨Z1195,Z4973,Z1195,Z1195⟩,⟨Z2052,(R (R Z5493 u63 63) u127 127),Z2052,Z2052⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6773,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 Z483 90),Z4528,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 Z1433 90),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2253,(R Z5613 u117 117),Z2253,Z2253⟩,⟨Z3382,(R Z6912 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z703 u94 94),(R Z4749 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5180 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z5719,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3618,(R Z7153 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R Z7663 u108 108),(R u65 Z66 65)⟩,⟨(R Z1073 u117 117),(R Z4889 u76 76),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1920 u117 117),(R (R Z5306 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2818 126),(R Z5863 u117 117),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4240 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1232,Z4992,Z1232,Z1232⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5519,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6835 u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4588 u63 63) u127 127),Z519,Z519⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5109 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 Z2334 109),Z5641,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3437,Z6974,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z749 71),(R Z4775 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1738,Z5217,Z1738,Z1738⟩,⟨(R u116 (R u82 Z2590 82) 116),(R Z5747 u117 117),(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,⟨Z3665,(R Z7244 u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z155,(R (R Z3971 u63 63) u127 127),(R Z7734 u28 28),Z155⟩,⟨Z1112,(R Z4909 u84 84),Z1112,Z1112⟩,⟨Z1960,Z5443,Z1960,Z1960⟩,⟨Z2878,Z6529,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z344 7),(R Z4356 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5018,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z5550 u63 63) u127 127),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u62 Z3193 62),Z6857,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4677 u117 117),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1582,(R Z5128 u84 84),Z1582,Z1582⟩,⟨(R u126 (R u109 Z2380 109) 126),(R (R Z5662 u63 63) u127 127),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3506,(R Z7012 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z823 1),(R Z4815 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,Z5238,Z1760,Z1760⟩,⟨(R u116 Z2644 116),Z5772,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3716,(R Z7279 u108 108),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R Z7568 u28 28),(R u1 Z17 1)⟩,⟨Z922,(R Z4843 u76 76),Z922,Z922⟩,⟨Z1816,Z5263,Z1816,Z1816⟩,⟨(R u116 Z2706 116),(R (R Z5806 u63 63) u127 127),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4051 u84 84),Z7769,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),Z4935,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),Z5471,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z6745,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4467 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,(R (R Z5055 u63 63) u127 127),Z1384,Z1384⟩,⟨(R Z2240 u108 108),Z5595,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3339,Z6893,Z3339,Z3339⟩⟩,⟨⟨(R Z676 u16 16),(R (R Z4732 u63 63) u127 127),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u80 Z1642 80),(R Z5158 u84 84),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u109 Z2440 109),(R Z5703 u117 117),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3589,(R Z7108 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3826,(R Z7608 u108 108),(R u65 Z33 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4866 u76 76),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1848,Z5292,Z1848,Z1848⟩,⟨(R u62 Z2781 62),(R Z5848 u117 117),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7827 u108 108),(R u7 Z304 7)⟩,⟨Z1205,Z4979,Z1205,Z1205⟩,⟨Z2083,(R Z5499 u117 117),Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z6810,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4551 u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1461,(R Z5093 u84 84),Z1461,Z1461⟩,⟨Z2257,Z5619,Z2257,Z2257⟩,⟨Z3388,Z6921,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4755 u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),(R (R Z5187 u84 84) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z5732,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R (R Z7163 u104 104) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R Z7691 u28 28),(R u65 Z70 65)⟩,⟨Z1078,(R Z4895 u76 76),Z1078,Z1078⟩,⟨Z1931,Z5310,Z1931,Z1931⟩,⟨(R Z2847 u63 63),(R (R (R Z5870 u63 63) u117 117) u127 127),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4252 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1251 57),(R Z4998 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2151,(R (R Z5531 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u116 Z3102 116),(R Z6842 u28 28),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R Z540 u76 76),Z4604,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 Z1515 62),(R Z5113 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R u109 Z2344 109) u125 125),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3446,Z6979,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z794 80),(R Z4781 u76 76),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1744,(R (R Z5221 u63 63) u127 127),Z1744,Z1744⟩,⟨(R u116 (R u82 Z2602 82) 116),(R (R Z5751 u63 63) u127 127),(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩,⟨Z3675,(R (R Z7253 u28 28) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z162,(R Z3990 u76 76),(R Z7738 u28 28),Z162⟩,⟨(R Z1126 u94 94),(R Z4915 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1972 u104 104),(R Z5450 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6719,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4367 u63 63) u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1355,Z5026,Z1355,Z1355⟩,⟨Z2198,Z5567,Z2198,Z2198⟩,⟨(R u126 Z3207 126),Z6862,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z625 u45 45),Z4684,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1591,(R Z5136 u84 84),Z1591,Z1591⟩,⟨(R u126 Z2388 126),Z5667,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3515,Z7026,Z3515,Z3515⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4821 u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1764,(R Z5243 u117 117),Z1764,Z1764⟩,⟨(R u116 Z2648 116),Z5776,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3732,(R Z7322 u28 28),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R Z7588 u28 28),(R u65 Z21 65)⟩,⟨Z941,(R Z4847 u76 76),Z941,Z941⟩,⟨Z1820,(R (R Z5267 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u116 (R Z2716 u84 84) 116),Z5814,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z269,(R Z4108 u117 117),(R (R Z7787 u104 104) u108 108),Z269⟩,⟨(R u71 Z1174 71),Z4955,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),Z5478,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),Z6755,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z458,Z4478,Z458,Z458⟩,⟨Z1389,(R Z5060 u84 84),Z1389,Z1389⟩,⟨Z2245,Z5601,Z2245,Z2245⟩,⟨Z3353,(R Z6897 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z680 80),(R Z4739 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1652 80),(R Z5172 u84 84),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2475 u64 64),(R (R Z5707 u63 63) u127 127),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3609,(R Z7123 u104 104),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R Z7619 u108 108),(R u1 Z39 1)⟩,⟨Z1044,(R Z4873 u76 76),Z1044,Z1044⟩,⟨Z1871,(R (R Z5297 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u62 Z2789 62),Z5854,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4204,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1212,Z4984,Z1212,Z1212⟩,⟨(R u121 Z2112 121),Z5506,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3046 121),Z6815,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z500,Z4566,Z500,Z500⟩,⟨Z1472,(R (R Z5098 u84 84) u117 117),Z1472,Z1472⟩,⟨Z2261,Z5632,Z2261,Z2261⟩,⟨Z3415,(R Z6928 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4759 u76 76) u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1706,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1706,Z1706⟩,⟨(R u121 Z2548 121),(R (R Z5737 u63 63) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,Z7216,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,Z7704,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1099 u18 18),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z1939,Z5421,Z1939,Z1939⟩,⟨(R Z2851 u63 63),Z6029,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4330,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5006,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2161,(R Z5538 u117 117),Z2161,Z2161⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6847 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z545,Z4614,Z545,Z545⟩,⟨Z1554,(R Z5117 u84 84),Z1554,Z1554⟩,⟨Z2348,Z5653,Z2348,Z2348⟩,⟨Z3454,(R Z6993 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u80 Z804 80),(R Z4802 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1751,Z5230,Z1751,Z1751⟩,⟨Z2632,(R Z5757 u117 117),Z2632,Z2632⟩,⟨Z3691,(R Z7261 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4006 u76 76),(R (R Z7743 u28 28) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),Z4922,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1976 u104 104),Z5455,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u116 Z2917 116),Z6725,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4400,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R Z5038 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2213,(R (R Z5571 u63 63) u127 127),Z2213,Z2213⟩,⟨(R u126 Z3303 126),(R Z6869 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z631,(R (R Z4706 u63 63) u127 127),Z631,Z631⟩,⟨(R Z1603 u127 127),(R Z5142 u84 84),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2394 126),(R (R Z5671 u63 63) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3525,Z7042,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z851 65),(R Z4827 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z5248,Z1788,Z1788⟩,⟨Z2656,Z5780,Z2656,Z2656⟩,⟨Z3754,Z7335,Z3754,Z3754⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36131 ok36131)
