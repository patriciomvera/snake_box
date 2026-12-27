import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s36768 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195163) (lf 8560289160376162697290) (lf 57349)) (node (lf 11476983971) (lf 1026940571136852058) (lf 11476983971) (lf 11476983971)) (node (lf 1035937878814244998) (lf 1008908577555529786) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6376087639) (lf 6125039690877872898070) (lf 6376087639) (lf 6376087639))) (node (node (lf 109960827576452) (lf 3473749) (lf 109960827576452) (lf 109960827576452)) (node (lf 33538124849165) (lf 981901273039798296) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921925) (lf 1008922871206690900) (lf 44535388921925) (lf 44535388921925)) (node (lf 107598678076773038304034852) (lf 8560081968405024210970) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 14027071633) (lf 3506559) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503480342) (lf 8412670146501176623132) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709085524113) (lf 6493929528659879837704) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040960227) (lf 891813892295540772) (lf 16040960227) (lf 16040960227))) (node (node (lf 8043618172539877081226) (lf 918834388870463542) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104465954111648) (lf 8486484153190006341676) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332287234073) (lf 8191237149027105013768) (lf 53332287234073) (lf 53332287234073)) (node (lf 13872496543863466164312) (lf 8191327243009885143088) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597573) (lf 3457321) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 15436177510) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 7822338331533634011208) (lf 44535120437257) (lf 44535120437257)) (node (lf 53332287299617) (lf 828753600967917590) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112709673787525) (lf 3244383) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062944631225090188) (lf 1026943867054456856) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 9150611997831264501844) (lf 112713566560397) (lf 112713566560397)) (node (lf 57731273252903) (lf 7969732118148251156512) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1286291) (lf 9060401176) (lf 1286291) (lf 1286291)) (node (lf 9076653868811560468630) (lf 8486511165991677591580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916739) (lf 7231844327605877866504) (lf 14295916739) (lf 14295916739)) (node (lf 7315497005) (lf 828759099599880230) (lf 7315497005) (lf 7315497005))) (node (node (lf 14832378013) (lf 1116992772206690358) (lf 14832378013) (lf 14832378013)) (node (lf 15235342531) (lf 900819986804178998) (lf 15235342531) (lf 15235342531)) (node (lf 1117015867454554312) (lf 8781695088973470040072) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1711431637323710524) (lf 1071964475802632260) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 2483134469) (lf 2483134469)) (node (lf 7046750245) (lf 837764092583575576) (lf 7046750245) (lf 7046750245)) (node (lf 128107668906183) (lf 9150593976835685220424) (lf 128107668906183) (lf 128107668906183)) (node (lf 123709622460577) (lf 972878684648833046) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1302673) (lf 3408231) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 8486276978811053899804) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 8412724223781565628506) (lf 6376005711) (lf 6376005711)) (node (lf 127008828350631) (lf 1071957877122252832) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 84022336846697872777953286) (lf 900805696441352220) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 102816351084699) (lf 7527109346167288709164) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832836821) (lf 6494001586253917896712) (lf 14832836821) (lf 14832836821)) (node (lf 974931) (lf 8191237165519779430438) (lf 974931) (lf 974931))) (node (node (lf 12819112095) (lf 13422911560) (lf 12819112095) (lf 12819112095)) (node (lf 97926681115943860034904068) (lf 1008906378532274230) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 999920078253867162) (lf 8560009903114404757516) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326211) (lf 1044953873154637912) (lf 3326211) (lf 3326211)))) (node (node (node (lf 319495) (lf 3293511) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 981886979388424216) (lf 102815948431523) (lf 102815948431523)) (node (lf 8560262138234951729288) (lf 1117004865827684428) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1876195) (lf 8560226081394077073430) (lf 1876195) (lf 1876195))) (node (node (lf 3288473613) (lf 3473785) (lf 3288473613) (lf 3288473613)) (node (lf 1466531) (lf 8412553052910864777244) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 136354743648356) (lf 16040714439) (lf 16040714439)) (node (lf 8121032807) (lf 828753601907441700) (lf 8121032807) (lf 8121032807))) (node (node (lf 50031738724379) (lf 1116978478555529244) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 8486421102795223040044) (lf 12819325103) (lf 12819325103)) (node (lf 48934106603593) (lf 8560081958509419560968) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023543) (lf 999900283755282474) (lf 2023543) (lf 2023543))) (node (node (lf 10805829789) (lf 1026937272601968724) (lf 10805829789) (lf 10805829789)) (node (lf 7822338331541218279556) (lf 109963645616186) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832853205) (lf 1044936278015803404) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 8191327254005001420868) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548869) (lf 3391773) (lf 8781695132953935151192) (lf 548869)) (node (lf 15235113123) (lf 1117012563415990362) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 8265123232001670463546) (lf 44535120453701) (lf 44535120453701)) (node (lf 123710025195727) (lf 7969714098252183502870) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 352267) (lf 3408215) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 14227767320) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 1117009263874195540) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307766132933) (lf 936849887898239002) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1812127763) (lf 85770966892568) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 981870486714236956) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008921229322190992) (lf 7674521149379438624776) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 15906463915) (lf 8560145024297365651492) (lf 15906463915) (lf 15906463915))) (node (node (lf 33537051025421) (lf 100064618528822) (lf 33537051025421) (lf 33537051025421)) (node (lf 140749837828256) (lf 123156845821996) (lf 140749837828256) (lf 140749837828256)) (node (lf 103972048106303450790821912) (lf 7969885227341442498568) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905775456473) (lf 909831590682116158) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1597575) (lf 3260715) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 774704900767711256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 112163608428616) (lf 57730333810761) (lf 57730333810761)) (node (lf 123710025212121) (lf 8191102048734865047574) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 95118293049477) (lf 3375457) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 1035953265466703896) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301325) (lf 1026940568519524438) (lf 121510062301325) (lf 121510062301325)) (node (lf 108203214755541699262988326) (lf 828753601639006240) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14295474309) (lf 123154631229464) (lf 14295474309) (lf 14295474309)) (node (lf 2039993) (lf 125354795368476) (lf 2039993) (lf 2039993)) (node (lf 981901281160872082) (lf 8191075019440519381000) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 15906676941) (lf 855785095410728998) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214846491) (lf 102263641784378) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 8043699250522946633782) (lf 1613893) (lf 1613893)) (node (lf 12765570287955625000986) (lf 7231799293808627335180) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 17181802716) (lf 999907981276201030) (lf 17181802716) (lf 17181802716)))) (node (node (node (lf 1122437) (lf 3309885) (lf 1122437) (lf 1122437)) (node (lf 3288637449) (lf 1008900880973791256) (lf 3288637449) (lf 3288637449)) (node (lf 128107132035269) (lf 126457259802696) (lf 128107132035269) (lf 128107132035269)) (node (lf 8302034753247350751392) (lf 7305766419586253045782) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1433739) (lf 3342703) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 7527091322972686172188) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 8486529214475047567450) (lf 7449731147) (lf 7449731147)) (node (lf 135805189808295) (lf 8191237162221244547104) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 819742003734659206) (lf 954848888546885643) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 102816283967642) (lf 8264979109117012951084) (lf 102816283967642) (lf 102816283967642)) (node (lf 52232775721031) (lf 7674593206973476683784) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 8560181054193896308774) (lf 679987) (lf 679987))) (node (node (lf 14966579355) (lf 981896878281670732) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 8412697182392592056374) (lf 117111747289283) (lf 117111747289283)) (node (lf 1810525) (lf 8191093036038052151308) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 1071984267011932264) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3195211) (lf 1368199) (lf 1368199)) (node (lf 11745452195) (lf 954873077803057176) (lf 11745452195) (lf 11745452195)) (node (lf 99739700883462732043010058) (lf 119860458373196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15504007363) (lf 6125039693076896153626) (lf 15504007363) (lf 15504007363))) (node (node (lf 5435957257) (lf 3219847) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 109961632350236) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395921) (lf 999883787524096026) (lf 53331750395921) (lf 53331750395921)) (node (lf 7047258185) (lf 7969741127546529169444) (lf 7047258185) (lf 7047258185))) (node (node (lf 102815008792731) (lf 918828887084204043) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309487) (lf 8043735273822407524396) (lf 105015911309487) (lf 105015911309487)) (node (lf 66526963769431) (lf 909828288926007304) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 972878686393663536) (lf 8121147447) (lf 8121147447))) (node (node (lf 123705863938193) (lf 14228217940) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172896167501956) (lf 8412634134196832010298) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15101305037) (lf 7969885229540465754124) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 7969903275824812474438) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286739) (lf 3211553) (lf 286739) (lf 286739)) (node (lf 6778363941) (lf 15033171979) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852103) (lf 9150566947541339553850) (lf 48933703852103) (lf 48933703852103)) (node (lf 123160269373598) (lf 6272631657866327261206) (lf 123160269373598) (lf 123160269373598))) (node (node (lf 1400971) (lf 3227993) (lf 1400971) (lf 1400971)) (node (lf 130303739125925) (lf 125351037157400) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 119860995244116) (lf 59928820162573) (lf 59928820162573)) (node (lf 1062977070778040516) (lf 8191210137324945391642) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1269907) (lf 100064618266648) (lf 1269907) (lf 1269907)) (node (lf 105015642742935) (lf 10469687324) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839167571) (lf 828747002958528520) (lf 5839167571) (lf 5839167571)) (node (lf 130857723248842) (lf 8560181053094384680996) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 85837127663781805736280076) (lf 1008906381149601846) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5570601027) (lf 9150611975841031946284) (lf 5570601027) (lf 5570601027)) (node (lf 136904298930389) (lf 7969930263337716285448) (lf 136904298930389) (lf 136904298930389)) (node (lf 1153058410315186392) (lf 1044939579503476798) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 1335443) (lf 3457325) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 954848888546885656) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485877828) (lf 9150539933640156676168) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 123710025179297) (lf 7305703369191469744150) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 6346382602072256233604) (lf 3514795) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 16643981336) (lf 4228243499) (lf 4228243499)) (node (lf 8117504253868195217548) (lf 1026943867054456918) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 135805726957799) (lf 8560036935707285307424) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1237015) (lf 1105944) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 6863008545114027376684) (lf 34638576050203) (lf 34638576050203)) (node (lf 12544308438262711230546) (lf 828752500516749320) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 7449927759) (lf 936849888703545382) (lf 7449927759) (lf 7449927759))) (node (node (lf 2080595991) (lf 12482723851) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 9150503894947532996662) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610379350219) (lf 8559964867118130970636) (lf 122610379350219) (lf 122610379350219)) (node (lf 210014640521278) (lf 999910180299456586) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 1333122667527847972) (lf 918834384642424856) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 128106595131529) (lf 8412670172889455689804) (lf 128106595131529) (lf 128106595131529)) (node (lf 9445746396616225063072) (lf 7674728322658879438870) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1695879) (lf 3424627) (lf 1695879) (lf 1695879)) (node (lf 3288719405) (lf 8412535038512355262492) (lf 3288719405) (lf 3288719405)) (node (lf 14027448523) (lf 136354072559706) (lf 14027448523) (lf 14027448523)) (node (lf 9076843046387410583718) (lf 7969930276531855818784) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 819742003734659206) (lf 981870490002604060) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1423171021246398492) (lf 9150422824656682041388) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 65427317907527) (lf 8781397851398063046664) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023603) (lf 8560226090190170095654) (lf 2023603) (lf 2023603))) (node (node (lf 1318945) (lf 13690830859) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 8486511180285328752694) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241869853) (lf 8560054939110678544396) (lf 6241869853) (lf 6241869853)) (node (lf 3227913) (lf 7969930293024530235454) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4899151881) (lf 3178833) (lf 4899151881) (lf 4899151881)) (node (lf 1417261) (lf 13422362648) (lf 1417261) (lf 1417261)) (node (lf 120410282221763) (lf 123158993305676) (lf 120410282221763) (lf 120410282221763)) (node (lf 1876069) (lf 6272631660065350516762) (lf 1876069) (lf 1876069))) (node (node (lf 9731940489) (lf 3441021) (lf 9731940489) (lf 9731940489)) (node (lf 1466533) (lf 8265060165114212745244) (lf 1466533) (lf 1466533)) (node (lf 12396644407632502259728) (lf 7231754255613330292744) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 136904835915977) (lf 7010528450110397169700) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 120409073885339) (lf 94567060389932) (lf 120409073885339) (lf 120409073885339)) (node (lf 17248542905) (lf 116559775957036) (lf 17248542905) (lf 17248542905)) (node (lf 66526426882073) (lf 1044936277747367944) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986798679) (lf 7305793455477668479024) (lf 7986798679) (lf 7986798679))) (node (node (lf 1335331) (lf 123154362794070) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 954865381355978810) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14832738461) (lf 8560226075896518934540) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 8191291226307494019142) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1106053) (lf 1106053)) (node (lf 15369281699) (lf 15301640203) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964745) (lf 125356808634426) (lf 48933166964745) (lf 48933166964745)) (node (lf 1843297) (lf 7674584207470803320854) (lf 1843297) (lf 1843297))) (node (node (lf 80999653353768227677749252) (lf 3391835) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 1008926169741606936) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 123159530176596) (lf 130306155323595) (lf 130306155323595)) (node (lf 1062977070777794724) (lf 8560262112390119358490) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 12013723795) (lf 112159246352408) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 8486484144393913319452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107619411) (lf 6051252706886319079432) (lf 6107619411) (lf 6107619411)) (node (lf 130857051963562) (lf 8560262117887677497380) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 121506840682651) (lf 1035927978913873974) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161584323) (lf 8264979114614571089974) (lf 14161584323) (lf 14161584323)) (node (lf 123159866671304) (lf 8191327221019652587528) (lf 123159866671304) (lf 123159866671304)) (node (lf 1153058409375531192) (lf 936856486981271620) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 1089541) (lf 3408183) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 1026906483658555416) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 110514274869385) (lf 1117002666804428872) (lf 110514274869385) (lf 110514274869385)) (node (lf 123709890961617) (lf 855785094336987158) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 647185) (lf 3424613) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 774704903586414620) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898083468) (lf 15301640278) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 135805324288167) (lf 936849888300892192) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 47830836387863) (lf 774704907143184412) (lf 47830836387863) (lf 47830836387863)) (node (lf 11584834533905444192282) (lf 8264961094718503436332) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 119311307530437) (lf 7969732104954111623176) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040911023) (lf 1071957877524906022) (lf 16040911023) (lf 16040911023))) (node (node (lf 6375596055) (lf 981894679258415176) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115943860034904130) (lf 8486457137089800208438) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 122610245066907) (lf 828747003226963980) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162371) (lf 999913478834339920) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 12214255640) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 128107668906121) (lf 981896874993303628) (lf 128107668906121) (lf 128107668906121)) (node (lf 6778806307) (lf 8191246163922941165590) (lf 6778806307) (lf 6778806307))) (node (node (lf 7600842271574581133446) (lf 3375481) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318457409680) (lf 7527109337371195686940) (lf 97318457409680) (lf 97318457409680)) (node (lf 13893198023) (lf 126458870415456) (lf 13893198023) (lf 13893198023)) (node (lf 66527500755045) (lf 8560262115688654241824) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 48930482233353) (lf 1026906486276390940) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228309039) (lf 918828887755554860) (lf 4228309039) (lf 4228309039)) (node (lf 103367511405016791359471638) (lf 828759097586614280) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 135255098540210) (lf 8781650069469870669862) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10625473221738958618640) (lf 981901276059746388) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125908377247941) (lf 125356540198966) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241820749) (lf 909828289194442764) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 8560181070686570725444) (lf 3178765) (lf 3178765)))) (node (node (node (lf 900799099506311300) (lf 3342673) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538124898317) (lf 1026932871938015256) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698537163) (lf 9150611993433217990732) (lf 14698537163) (lf 14698537163)) (node (lf 107598678076773038304280644) (lf 6494019610548032061466) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10805715081) (lf 3359103) (lf 10805715081) (lf 10805715081)) (node (lf 34638307581975) (lf 9150503880653881835548) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085573321) (lf 8559919828922833928200) (lf 123709085573321) (lf 123709085573321)) (node (lf 128108541542600) (lf 7305703376888051138596) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 6862900449933387776138) (lf 1026915282369413164) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416589985) (lf 1026915279752052780) (lf 12416589985) (lf 12416589985)) (node (lf 66526426865737) (lf 7305793433487435923464) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130743) (lf 7969885249331675054128) (lf 16712130743) (lf 16712130743))) (node (node (lf 11208532131) (lf 704523) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 8486457139288823463994) (lf 127007083520195) (lf 127007083520195)) (node (lf 6510338139) (lf 828747003898052630) (lf 6510338139) (lf 6510338139)) (node (lf 3326231) (lf 8560262136579375169606) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 90117) (lf 3277083) (lf 8191327260602071187536) (lf 90117)) (node (lf 12013854883) (lf 14630469639) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177416278150) (lf 1026922976333447226) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 6376054863) (lf 828750302432985110) (lf 6376054863) (lf 6376054863))) (node (node (lf 1138699) (lf 3490133) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 1008922871206674456) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162635) (lf 1026937269984608340) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108474425541) (lf 855785094605422618) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 14027202705) (lf 3539327) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957927) (lf 8486457122796149047324) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229322191048) (lf 828744803935240200) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16040960203) (lf 936849888569327652) (lf 16040960203) (lf 16040960203))) (node (node (lf 1286173) (lf 954863185621057590) (lf 1286173) (lf 1286173)) (node (lf 140750240546992) (lf 119858310889516) (lf 140750240546992) (lf 140750240546992)) (node (lf 66526963769369) (lf 8560172030501967134728) (lf 66526963769369) (lf 66526963769369)) (node (lf 1693419988264583272) (lf 8560262124484747264048) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 1138823) (lf 3162411) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 16644104312) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 918844280918343752) (lf 57730333745221) (lf 57730333745221)) (node (lf 12986944728738600517712) (lf 7231871356900223533078) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95118293082253) (lf 3277151) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 1035951066443415576) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510062301381) (lf 126458065109076) (lf 121510062301381) (lf 121510062301381)) (node (lf 61029808365607) (lf 8191093047033168429088) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 14295474323) (lf 119855827861528) (lf 14295474323) (lf 14295474323)) (node (lf 1515703) (lf 123155772080156) (lf 1515703) (lf 1515703)) (node (lf 14295916691) (lf 7305631303900850290696) (lf 14295916691) (lf 14295916691)) (node (lf 1941733) (lf 7305703377987562766374) (lf 1941733) (lf 1941733))) (node (node (lf 14832345229) (lf 918836587625283642) (lf 14832345229) (lf 14832345229)) (node (lf 14161633475) (lf 109963377180726) (lf 14161633475) (lf 14161633475)) (node (lf 1794139) (lf 6051207673089068548108) (lf 1794139) (lf 1794139)) (node (lf 2105581) (lf 909835988728627270) (lf 2105581) (lf 2105581)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 4630618117) (lf 4630618117)) (node (lf 3288653833) (lf 918828887084204056) (lf 3288653833) (lf 3288653833)) (node (lf 119310502125705) (lf 8486529204579442917448) (lf 119310502125705) (lf 119310502125705)) (node (lf 141302345441441) (lf 999900282413105174) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1433745) (lf 3457383) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 94568469331996) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 8486511200076538052698) (lf 7449747535) (lf 7449747535)) (node (lf 135805726941383) (lf 8560145022098342395936) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 84023517438318590189256710) (lf 918820094950866972) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104466155454634) (lf 7822257251347178405932) (lf 104466155454634) (lf 104466155454634)) (node (lf 14564368581) (lf 828753600028393480) (lf 14564368581) (lf 14564368581)) (node (lf 974899) (lf 7674737338654227218470) (lf 974899) (lf 974899))) (node (node (lf 14966595743) (lf 954875280248963148) (lf 14966595743) (lf 14966595743)) (node (lf 112713432342723) (lf 1026920777310191670) (lf 112713432342723) (lf 112713432342723)) (node (lf 999920078253801626) (lf 6125057699778824273932) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3350935) (lf 1071975470918910040) (lf 3350935) (lf 3350935)))) (node (node (node (lf 581639) (lf 3342663) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 1008908577555300376) (lf 11611234467) (lf 11611234467)) (node (lf 8560262142083443769480) (lf 8265123241897275113548) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369789635) (lf 8191327228716233981974) (lf 15369789635) (lf 15369789635))) (node (node (lf 5435957261) (lf 3506553) (lf 5435957261) (lf 5435957261)) (node (lf 1466515) (lf 8486340029205837201436) (lf 1466515) (lf 1466515)) (node (lf 16040845519) (lf 136354877866086) (lf 16040845519) (lf 16040845519)) (node (lf 7047274569) (lf 7010510435711887654948) (lf 7047274569) (lf 7047274569))) (node (node (lf 85231410240267290920763402) (lf 819749693805658123) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325087) (lf 112161729380396) (lf 12819325087) (lf 12819325087)) (node (lf 66526426882133) (lf 855785093397463048) (lf 66526426882133) (lf 66526426882133)) (node (lf 991351) (lf 1044936280029069354) (lf 991351) (lf 991351))) (node (node (lf 123705863954589) (lf 1035944471588290644) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412634141899923931268) (lf 7822338323837052616762) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832853197) (lf 1071957875780075532) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 8560262135479863541828) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548871) (lf 3440925) (lf 8781695136252470034526) (lf 548871)) (node (lf 8338730055520019054755) (lf 1026943869671735392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 8412697184591615311930) (lf 48933166964805) (lf 48933166964805)) (node (lf 123710025195679) (lf 8191075027137100775446) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 614411) (lf 3424599) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 1117009263874179096) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162629) (lf 8265123246295321624660) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307766132901) (lf 972878684917268506) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 3422740499) (lf 85771235328024) (lf 3422740499) (lf 3422740499)) (node (lf 105015642841255) (lf 1008892084881113116) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008921229322158224) (lf 7969669054559328321544) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16040878251) (lf 7674728330355460833316) (lf 16040878251) (lf 16040878251))) (node (node (lf 33537319477261) (lf 100061329932299) (lf 33537319477261) (lf 33537319477261)) (node (lf 1597507) (lf 9150593961442522431532) (lf 1597507) (lf 1597507)) (node (lf 103972048137830297584074776) (lf 8191246156226359771144) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141303956185305) (lf 936853188446388286) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1204363) (lf 3309867) (lf 1204363) (lf 1204363)) (node (lf 100617059360931) (lf 819740897712504856) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933703852041) (lf 954873077937373256) (lf 48933703852041) (lf 48933703852041)) (node (lf 123710025212113) (lf 8560036930209727168534) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 112710479093893) (lf 3408225) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 15301640216) (lf 4228259887) (lf 4228259887)) (node (lf 130306155323533) (lf 1035947767908483158) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407277777123) (lf 7674593220167616217120) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1745053) (lf 125353386082328) (lf 1745053) (lf 1745053)) (node (lf 1531963) (lf 9150611967044938924060) (lf 1531963) (lf 1531963)) (node (lf 1744981) (lf 8560009900915381501960) (lf 1744981) (lf 1744981)) (node (lf 15906676909) (lf 882806693175001126) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214846487) (lf 981886982408585274) (lf 2214846487) (lf 2214846487)) (node (lf 55530505150531) (lf 8265060179407863906358) (lf 55530505150531) (lf 55530505150531)) (node (lf 12765570287955624935450) (lf 7453160222693544607756) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 7449862207) (lf 1044943977549987910) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 11074084997) (lf 3309887) (lf 11074084997) (lf 11074084997)) (node (lf 7046832165) (lf 1026915279751708696) (lf 7046832165) (lf 7046832165)) (node (lf 114912455598217) (lf 136352864600136) (lf 114912455598217) (lf 114912455598217)) (node (lf 9445746397716005191840) (lf 8191210135125922136086) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1695883) (lf 3482023) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 7822239228152575868956) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 125358956118106) (lf 6375989319) (lf 6375989319)) (node (lf 9076870068535266394310) (lf 7969885240535582031904) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 86871553228934) (lf 954848892238331932) (lf 86871553228934) (lf 86871553228934)) (node (lf 4094124077) (lf 8412553061706957799468) (lf 4094124077) (lf 4094124077)) (node (lf 52232775720983) (lf 7969741112153366380552) (lf 52232775720983) (lf 52232775720983)) (node (lf 13651122103079349665842) (lf 8560199068592405823526) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12819095703) (lf 1008918476045942860) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311491) (lf 119858981978166) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510321755) (lf 8560027917512914272268) (lf 6510321755) (lf 6510321755)) (node (lf 3383707) (lf 8560172060188781084734) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 3244363) (lf 1630343) (lf 1630343)) (node (lf 12550791339) (lf 109956934729752) (lf 12550791339) (lf 12550791339)) (node (lf 12175202411205714526218) (lf 9150566957436944203852) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15504007331) (lf 828750302701420570) (lf 15504007331) (lf 15504007331))) (node (node (lf 3288604689) (lf 3375485) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 7822338307344378200092) (lf 12550824099) (lf 12550824099)) (node (lf 101553310987325458780586000) (lf 101166210785318) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121032777) (lf 8191102056431446442020) (lf 8121032777) (lf 8121032777))) (node (node (lf 120407194837147) (lf 918828891312324652) (lf 120407194837147) (lf 120407194837147)) (node (lf 860289795624386718) (lf 8265096202707324796972) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332287348761) (lf 936849886690279432) (lf 53332287348761) (lf 53332287348761)) (node (lf 974951) (lf 999900284157935664) (lf 974951) (lf 974951))) (node (node (lf 15100813469) (lf 1117009264881107028) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 8486421110491804434490) (lf 1630279) (lf 1630279)) (node (lf 15101304989) (lf 8560181039900245147660) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 8191264204709729747014) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548883) (lf 3244321) (lf 548883) (lf 548883)) (node (lf 6778298373) (lf 15033524320) (lf 6778298373) (lf 6778298373)) (node (lf 57729796874311) (lf 8412724206189379584058) (lf 57729796874311) (lf 57729796874311)) (node (lf 1008928926708908190) (lf 6493992586751244533782) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1663115) (lf 3277145) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 126450683002904) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458639373) (lf 9150566961834990714964) (lf 51132458639373) (lf 51132458639373)) (node (lf 1062977070778040484) (lf 8560181047596826542106) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1466515) (lf 100064886702104) (lf 1466515) (lf 1466515)) (node (lf 135802505322663) (lf 1116978477548617756) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107603027) (lf 7305604282303086018568) (lf 6107603027) (lf 6107603027)) (node (lf 130857723248810) (lf 7969930278730879074340) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10478164998020038606860) (lf 1008906378532012043) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 5033746499) (lf 126455380754476) (lf 5033746499) (lf 5033746499)) (node (lf 136903762026697) (lf 8191291192222633558024) (lf 136903762026697) (lf 136903762026697)) (node (lf 1153058410315186360) (lf 1071961177267748926) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1597587) (lf 3506477) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 85767678558232) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455614661) (lf 981894675970048072) (lf 114912455614661) (lf 114912455614661)) (node (lf 141302345490641) (lf 7969786155846221561878) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7526974222789667537028) (lf 3539297) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 6715389547731715719196) (lf 7449468971) (lf 7449468971)) (node (lf 8707800064226900869260) (lf 15033172054) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407277777095) (lf 8560081971703559094304) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 30238247673875) (lf 196619) (lf 30238247673875) (lf 30238247673875)) (node (lf 11584834534455804051498) (lf 7527091331768779194412) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12544308436063486623812) (lf 7010501413119470108680) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7449927727) (lf 972878685722574886) (lf 7449927727) (lf 7449927727))) (node (node (lf 4228112411) (lf 12483387450) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 8043735279319965663286) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610379350171) (lf 6051225687487578062860) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249018081) (lf 1044946176573243466) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 13221601413) (lf 13221601413)) (node (lf 1333122667527831560) (lf 981884780365135896) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 128107668971721) (lf 8486457149184428113996) (lf 128107668971721) (lf 128107668971721)) (node (lf 1859683) (lf 8191237156723686408214) (lf 1859683) (lf 1859683))) (node (node (lf 1433759) (lf 3473779) (lf 1433759) (lf 1433759)) (node (lf 1369121227842879504) (lf 8486322014807327686684) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027448519) (lf 8486529217773582450784) (lf 14027448519) (lf 14027448519)) (node (lf 9076870068535266164902) (lf 8191291205416773091360) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 18143619768329) (lf 1008892084880637963) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 109962706092076) (lf 1564735) (lf 1564735)) (node (lf 52232641372183) (lf 828755799051681800) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 8191327237512327004198) (lf 1859795) (lf 1859795))) (node (node (lf 53328528793629) (lf 1117004866834595916) (lf 53328528793629) (lf 53328528793629)) (node (lf 112713432342661) (lf 123157516910646) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510321749) (lf 8560081960708442816524) (lf 6510321749) (lf 6510321749)) (node (lf 3260681) (lf 7674737355146901635140) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79791760533807327459983364) (lf 3211601) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 1117002666804314136) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980291) (lf 9150593979034708475980) (lf 13758980291) (lf 13758980291)) (node (lf 59930162520133) (lf 6493992588950267789338) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 10805715085) (lf 3473789) (lf 10805715085) (lf 10805715085)) (node (lf 1515685) (lf 8412634117704157593628) (lf 1515685) (lf 1515685)) (node (lf 12396644407632368042000) (lf 7305541231908302716936) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 136904835899593) (lf 8560054952304818077732) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 102815008776339) (lf 94567328825388) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819243169) (lf 9150539918246993887276) (lf 12819243169) (lf 12819243169)) (node (lf 53332287332425) (lf 1071957875511640072) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986798647) (lf 7969876242132420296752) (lf 7986798647) (lf 7986798647))) (node (node (lf 2617548835) (lf 125353386082390) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 8043735281518988918842) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8265136760400524181660) (lf 8191327223218675843084) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211543) (lf 8560226107782356140102) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 15301959780) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 9150611983537613340730) (lf 57729259986953) (lf 57729259986953)) (node (lf 53332690018385) (lf 7969732112650693017622) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81000833945388945089052676) (lf 3440987) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 1035947767908483096) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082829) (lf 9150593983432754987092) (lf 114912724082829) (lf 114912724082829)) (node (lf 1892455) (lf 6125057710773940551712) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 112159514787864) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 119857237147676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839151171) (lf 6125039683181291503624) (lf 5839151171) (lf 5839151171)) (node (lf 1941613) (lf 8560289139485441769508) (lf 1941613) (lf 1941613))) (node (node (lf 10537361549) (lf 12214919222) (lf 10537361549) (lf 10537361549)) (node (lf 15235326147) (lf 9150422830154240180278) (lf 15235326147) (lf 15235326147)) (node (lf 136354476007636) (lf 8560262102494514708488) (lf 136354476007636) (lf 136354476007636)) (node (lf 893021) (lf 972885284000301124) (lf 893021) (lf 893021)))) (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 10469212184) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311039013063) (lf 8265123239698251857992) (lf 119311039013063) (lf 119311039013063)) (node (lf 123709890961569) (lf 882806692101259286) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 81605370723245044590002182) (lf 3457381) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 8043555121041219354652) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 1117018059967332438) (lf 1695823) (lf 1695823)) (node (lf 128108608413863) (lf 972878685319921696) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 47832447000599) (lf 819740903148535836) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276715) (lf 8412535047308448284716) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368595) (lf 8191093033839028895752) (lf 14564368595) (lf 14564368595)) (node (lf 131407076245678) (lf 8560145025396877279270) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6375858207) (lf 1008916276754251848) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 116560447045686) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245001371) (lf 7453178237092054122508) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 1044949475108126800) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 10994520702001000833034) (lf 1116992771199516696) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8560262142083443769540) (lf 1008918473160179788) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6913024067) (lf 7674755344256643710998) (lf 6913024067) (lf 6913024067))) (node (node (lf 1187857) (lf 3408249) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 7822257242551085383708) (lf 3959873587) (lf 3959873587)) (node (lf 14966972619) (lf 9150621011627589025888) (lf 14966972619) (lf 14966972619)) (node (lf 57731273498697) (lf 8781695102167609573408) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1261056276323049494) (lf 10470088732) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 4228309023) (lf 8043699245025388494892) (lf 4228309023) (lf 4228309023)) (node (lf 103367511432038939215052822) (lf 7305703361494888349704) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 991349) (lf 8781695105466144456742) (lf 991349) (lf 991349))) (node (node (lf 87046200935750735069642768) (lf 981901276328181844) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311429) (lf 9150611981338590085174) (lf 125907840311429) (lf 125907840311429)) (node (lf 6241820701) (lf 936849886958714892) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 7969930296323065118788) (lf 3195149) (lf 3195149)))) (node (node (node (lf 900799099506311300) (lf 3375445) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926403964941) (lf 13690830872) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698504387) (lf 126457528238156) (lf 14698504387) (lf 14698504387)) (node (lf 107598678076773038304280612) (lf 828755800259641370) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11879456905) (lf 3383707) (lf 11879456905) (lf 11879456905)) (node (lf 11437260579116744491030) (lf 954848888681562140) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709085556937) (lf 5682272789415183171592) (lf 123709085556937) (lf 123709085556937)) (node (lf 1117020816129425608) (lf 7969786163542802956324) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 8043492070650799079562) (lf 11543085067) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17248493745) (lf 11543429164) (lf 17248493745) (lf 17248493745)) (node (lf 48933972287513) (lf 7453367386077380771848) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577781943) (lf 8560181059691454447664) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476967587) (lf 1138774) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 116560715481146) (lf 127007486189767) (lf 127007486189767)) (node (lf 6510338135) (lf 7010456384819777716246) (lf 6510338135) (lf 6510338135)) (node (lf 3490073) (lf 8560289158177139441734) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155653) (lf 3326235) (lf 8560262142076933308496) (lf 155653)) (node (lf 15235080355) (lf 14630469643) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 12482953274) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6376054815) (lf 7305631311597431685142) (lf 6376054815) (lf 6376054815))) (node (node (lf 106507) (lf 3539285) (lf 106507) (lf 106507)) (node (lf 90673421238057828838834188) (lf 1026937269984591896) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921869) (lf 1035944469373567060) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108474425509) (lf 882806692369694746) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 7674638256168252833928) (lf 9059893259) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015777091751) (lf 116558702215196) (lf 105015777091751) (lf 105015777091751)) (node (lf 8265082710607389065360) (lf 7231799291609604079624) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16040960171) (lf 999900283352629284) (lf 16040960171) (lf 16040960171))) (node (node (lf 18143888236557) (lf 954863182198259723) (lf 18143888236557) (lf 18143888236557)) (node (lf 140750240546976) (lf 8412724198492798189612) (lf 140750240546976) (lf 140750240546976)) (node (lf 66526426767385) (lf 7453376393276635529224) (lf 66526426767385) (lf 66526426767385)) (node (lf 1693419988264583256) (lf 882809992917844030) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (node (lf 3691372583) (lf 16643981323) (lf 3691372583) (lf 3691372583)) (node (lf 48933166948361) (lf 8265060189303468556360) (lf 48933166948361) (lf 48933166948361)) (node (lf 12986944728738600517664) (lf 7305658333195195957270) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 112710479126669) (lf 3318163) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 15033171992) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 136353669906516) (lf 130306155323589) (lf 130306155323589)) (node (lf 61029808136231) (lf 8560027928508030550048) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1745043) (lf 119856096296984) (lf 1745043) (lf 1745043)) (node (lf 16711622839) (lf 9150593952646429409308) (lf 16711622839) (lf 16711622839)) (node (lf 14698569923) (lf 7674566185375712411656) (lf 14698569923) (lf 14698569923)) (node (lf 1941709) (lf 7969786164642314584102) (lf 1941709) (lf 1941709))) (node (node (lf 990879889489084556) (lf 918836587893719098) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235375299) (lf 9150485880549023481910) (lf 15235375299) (lf 15235375299)) (node (lf 52232909840411) (lf 6124994649384040972300) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105565) (lf 936857586492899398) (lf 2105565) (lf 2105565)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 4630814725) (lf 4630814725)) (node (lf 7046832167) (lf 954857684640038936) (lf 7046832167) (lf 7046832167)) (node (lf 128106595147913) (lf 125357748158536) (lf 128106595147913) (lf 128106595147913)) (node (lf 141302345375905) (lf 1044936278686892054) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1695889) (lf 3162479) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 9150359765465805717532) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 123159932829786) (lf 5302214727) (lf 5302214727)) (node (lf 135805726941351) (lf 7305793446681575456800) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 84023517546408279848181766) (lf 918820095219302428) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 104466155454618) (lf 837764094462738476) (lf 104466155454618) (lf 104466155454618)) (node (lf 14832804037) (lf 7231871349203642138632) (lf 14832804037) (lf 14832804037)) (node (lf 811091) (lf 7969885243834116915238) (lf 811091) (lf 811091))) (node (node (lf 10671579287) (lf 954875280517398604) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853827) (lf 12214517814) (lf 117111478853827) (lf 117111478853827)) (node (lf 990912328639266970) (lf 828752500785184780) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3449251) (lf 1044957171689521246) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122439) (lf 3457353) (lf 1122439) (lf 1122439)) (node (lf 12550774955) (lf 12482723864) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443753096) (lf 8412697194487219961932) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369789603) (lf 8560262110191096102934) (lf 15369789603) (lf 15369789603))) (node (node (lf 2214731785) (lf 3539321) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 102265050841116) (lf 12550856883) (lf 12550856883)) (node (lf 1712209) (lf 891787500862357512) (lf 1712209) (lf 1712209)) (node (lf 66527500738633) (lf 7305658340891777351716) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 85232590831888008332066826) (lf 819749699509993516) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292335) (lf 9150503889449974857772) (lf 12819292335) (lf 12819292335)) (node (lf 48934106603545) (lf 882806691161735176) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147495) (lf 855785096081817648) (lf 8121147495) (lf 8121147495))) (node (node (lf 15100813471) (lf 14228185172) (lf 15100813471) (lf 15100813471)) (node (lf 8412670170696942895236) (lf 8043699252721969889338) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832853149) (lf 7674728317161321299980) (lf 14832853149) (lf 14832853149)) (node (lf 3162383) (lf 8560289157077627813956) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 1035951068658057312) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 8486484160886587736122) (lf 57729259987013) (lf 57729259987013)) (node (lf 123160269373646) (lf 8560009908611962896406) (lf 123160269373646) (lf 123160269373646))) (node (node (lf 1155211) (lf 3490135) (lf 1155211) (lf 1155211)) (node (lf 130304007577771) (lf 119852807929880) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 8412697198885266473044) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108474179749) (lf 999900282681540634) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5570224147) (lf 94567060045848) (lf 5570224147) (lf 5570224147)) (node (lf 105015642841239) (lf 1026906483659030556) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229187940496) (lf 8191029983444245594120) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16040681643) (lf 7674737337554715590692) (lf 16040681643) (lf 16040681643))) (node (node (lf 51129505521677) (lf 981884783385329718) (lf 51129505521677) (lf 51129505521677)) (node (lf 4765294659) (lf 8486529189186280128556) (lf 4765294659) (lf 4765294659)) (node (lf 103972048137830297449857048) (lf 8560181037701221892104) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 141303956054201) (lf 972881985465417790) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1335435) (lf 3326251) (lf 1335435) (lf 1335435)) (node (lf 127005338427555) (lf 900805692213133336) (lf 127005338427555) (lf 127005338427555)) (node (lf 57729796874249) (lf 8265096218100487585864) (lf 57729796874249) (lf 57729796874249)) (node (lf 123710025179345) (lf 828755799991205910) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112711552835717) (lf 3440993) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 1117018059967332376) (lf 7449485359) (lf 7449485359)) (node (lf 130305886822541) (lf 14630469718) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108608643271) (lf 7969741125347505913888) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1745029) (lf 126452897726488) (lf 1745029) (lf 1745029)) (node (lf 34638710399003) (lf 126454307012636) (lf 34638710399003) (lf 34638710399003)) (node (lf 51133264076869) (lf 6125057697579801018376) (lf 51133264076869) (lf 51133264076869)) (node (lf 15906480301) (lf 891813892429758502) (lf 15906480301) (lf 15906480301))) (node (node (lf 4228128799) (lf 981886982677020730) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021443) (lf 8412634131997808754742) (lf 55531042021443) (lf 55531042021443)) (node (lf 12765561280206010400794) (lf 7674521151578461880332) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 210014640652382) (lf 1071965575314260038) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 7046733833) (lf 11543085080) (lf 7046733833) (lf 7046733833)) (node (lf 128107668906181) (lf 8043735291414593568844) (lf 128107668906181) (lf 128107668906181)) (node (lf 9445746397716005126304) (lf 7305793441184017317910) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1302663) (lf 3359091) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 8043600157037493141532) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 9150612001129799385178) (lf 7449731143) (lf 7449731143)) (node (lf 9076870068535266394278) (lf 8191246169420499304480) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 100065692762246) (lf 85770967367708) (lf 100065692762246) (lf 100065692762246)) (node (lf 4094124061) (lf 8486340038001930223660) (lf 4094124061) (lf 4094124061)) (node (lf 48934106488855) (lf 8191102041038283653128) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 7969930279830390702118) (lf 2023651) (lf 2023651))) (node (node (lf 14966579351) (lf 1026932874555457612) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182403) (lf 9150566945342316298294) (lf 125908377182403) (lf 125908377182403)) (node (lf 6241869909) (lf 828753600296828940) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 7969885257028256448574) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3342667) (lf 1122313) (lf 1122313)) (node (lf 12550758563) (lf 981894675969933336) (lf 12550758563) (lf 12550758563)) (node (lf 120410416455883) (lf 8412724216084984234060) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859779) (lf 8191075029336124031002) (lf 1859779) (lf 1859779))) (node (node (lf 5436088337) (lf 3391869) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 918820091662532636) (lf 12550824083) (lf 12550824083)) (node (lf 12396576851988690042896) (lf 5534653800828964536328) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 136904835916005) (lf 8560036937906308562980) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 102814874558611) (lf 954857684640038923) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819308721) (lf 8412670155297269645356) (lf 12819308721) (lf 12819308721)) (node (lf 66526426882121) (lf 972878683709308936) (lf 66526426882121) (lf 66526426882121)) (node (lf 974935) (lf 1044936280431722544) (lf 974935) (lf 974935))) (node (node (lf 15100813457) (lf 119855827861590) (lf 15100813457) (lf 15100813457)) (node (lf 56630687948871) (lf 112162668904506) (lf 56630687948871) (lf 56630687948871)) (node (lf 14832804045) (lf 8191264172823892541452) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 8781560015069509140550) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548899) (lf 3277089) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 1117015860944044039) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453641) (lf 123157785346106) (lf 44535120453641) (lf 44535120453641)) (node (lf 123160269275294) (lf 828752501456273430) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 1155085) (lf 3342681) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 704536) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939107644646129676) (lf 8412724220483030745172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1044961022799544484) (lf 8560226083593100328986) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1728659) (lf 102263641554968) (lf 1728659) (lf 1728659)) (node (lf 135801968320663) (lf 8265123215508996046876) (lf 135801968320663) (lf 135801968320663)) (node (lf 5704933443) (lf 7674539163777948139528) (lf 5704933443) (lf 5704933443)) (node (lf 130857723052202) (lf 8560226089090658467876) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10478164998020239958028) (lf 1008906381418037302) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 13356277955) (lf 136350985551916) (lf 13356277955) (lf 13356277955)) (node (lf 136904298930377) (lf 8560226073697495678984) (lf 136904298930377) (lf 136904298930377)) (node (lf 1153058410315055288) (lf 891820490707484740) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 981870486713761816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125765) (lf 1008916274136924232) (lf 119310502125765) (lf 119310502125765)) (node (lf 123710025113761) (lf 8191147084731138834454) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7527046280383705464964) (lf 3375461) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 7527046286976412385308) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898132620) (lf 1117015860944044118) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407277777063) (lf 882806692772347936) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 47830433718291) (lf 1138712) (lf 47830433718291) (lf 47830433718291)) (node (lf 11584834534455804051482) (lf 7822239236948668891180) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12544308438262509879364) (lf 7305649318299359805448) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1648378493358686254) (lf 999900283486847014) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 6375596059) (lf 1116994971229945914) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150469) (lf 8265096208204882935862) (lf 55530505150469) (lf 55530505150469)) (node (lf 121510733373595) (lf 6272586616372495335436) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105593) (lf 1071967774337515594) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1351813) (lf 3227973) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 1026920777309929496) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 116561923440716) (lf 119311039013001) (lf 119311039013001)) (node (lf 6913040483) (lf 8560172038198548529174) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695903) (lf 3506547) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 100066027552796) (lf 11879702701) (lf 11879702701)) (node (lf 14966989007) (lf 125359358771296) (lf 14966989007) (lf 14966989007)) (node (lf 9076870067985174806694) (lf 8560226086891635212320) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 48930482233367) (lf 1026906483658555399) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638576148527) (lf 9150485875051465343020) (lf 34638576148527) (lf 34638576148527)) (node (lf 103367511432038939215151174) (lf 7674611221371986198536) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 8560262118987189125158) (lf 1859763) (lf 1859763))) (node (node (lf 53328528777241) (lf 116557292945492) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377215173) (lf 9150593966940080570422) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510321741) (lf 855785093665898508) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 7969885260326791331908) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110510650499205) (lf 3244369) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055131661) (lf 954875276826345496) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698520779) (lf 8486529206778466173004) (lf 14698520779) (lf 14698520779)) (node (lf 57731139018789) (lf 828753601236353050) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11879456909) (lf 3506557) (lf 11879456909) (lf 11879456909)) (node (lf 12349489316) (lf 8486421093999130017820) (lf 12349489316) (lf 12349489316)) (node (lf 114912858317001) (lf 7453115184498247565320) (lf 114912858317001) (lf 114912858317001)) (node (lf 1117020816129425608) (lf 828759099465662500) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 120409073901723) (lf 981879286095626284) (lf 120409073901723) (lf 120409073901723)) (node (lf 17248542897) (lf 981879282807259180) (lf 17248542897) (lf 17248542897)) (node (lf 66526963769429) (lf 7969849198544423469064) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 8560172052492199690288) (lf 7986667575) (lf 7986667575))) (node (node (lf 2885984291) (lf 126452897726550) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 8265096210403906191418) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1826911) (lf 8560289126291302236172) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 8781587036667273412678) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 15436144742) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852101) (lf 126456320278586) (lf 48933703852101) (lf 48933703852101)) (node (lf 53332690018337) (lf 8560027923010472411158) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81000834017446539126980612) (lf 3490139) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 14630469656) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121509793849541) (lf 8486529211176512684116) (lf 121509793849541) (lf 121509793849541)) (node (lf 61029942616135) (lf 6493992592248802672672) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 12013756563) (lf 116557292929048) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 9150566931048665137180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839151123) (lf 6493974564656153624584) (lf 5839151123) (lf 5839151123)) (node (lf 7315693645) (lf 8781695104366632828964) (lf 7315693645) (lf 7315693645))) (node (node (lf 14832345243) (lf 12214255627) (lf 14832345243) (lf 14832345243)) (node (lf 13624729795) (lf 7527172402059630149686) (lf 13624729795) (lf 13624729795)) (node (lf 136354006204616) (lf 8781623031379431981064) (lf 136354006204616) (lf 136354006204616)) (node (lf 892989) (lf 999906881764573252) (lf 892989) (lf 892989)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 2483101701) (lf 2483101701)) (node (lf 3288653861) (lf 1116978477548142616) (lf 3288653861) (lf 3288653861)) (node (lf 128107132035271) (lf 119860189937736) (lf 128107132035271) (lf 128107132035271)) (node (lf 123709890896033) (lf 891813891356016662) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1187979) (lf 3506533) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 8264916049926136627228) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 15435874390) (lf 5436465227) (lf 5436465227)) (node (lf 131407143526599) (lf 999900283084193824) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 47832446984211) (lf 819740903416971292) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015911276699) (lf 100067101294636) (lf 105015911276699) (lf 105015911276699)) (node (lf 14295916741) (lf 8560027915313891016712) (lf 14295916741) (lf 14295916741)) (node (lf 958547) (lf 7305793449980110340134) (lf 958547) (lf 958547))) (node (node (lf 10805829787) (lf 1035937874518523976) (lf 10805829787) (lf 10805829787)) (node (lf 97926681079912863791333380) (lf 9150539923744552026166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 120410684874907) (lf 828750301761896460) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 1071971072872398928) (lf 3227907) (lf 3227907)))) (node (node (node (lf 73735) (lf 3227975) (lf 73735) (lf 73735)) (node (lf 10994520702000933650442) (lf 918836583665713176) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7969930299079227113608) (lf 1026932871938097228) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6913024035) (lf 7969930271034297679894) (lf 6913024035) (lf 6913024035))) (node (node (lf 1140957193) (lf 3424633) (lf 1140957193) (lf 1140957193)) (node (lf 1499315) (lf 8043618171436002656284) (lf 1499315) (lf 1499315)) (node (lf 16040714443) (lf 136354475212896) (lf 16040714443) (lf 16040714443)) (node (lf 7047274597) (lf 6272640672762163413028) (lf 7047274597) (lf 7047274597))) (node (node (lf 1261056275853262856) (lf 10469212171) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 11732412989545260630046) (lf 8265060173910305767468) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1777753) (lf 7674638242969750470664) (lf 1777753) (lf 1777753)) (node (lf 958565) (lf 8560081977201117233194) (lf 958565) (lf 958565))) (node (node (lf 10625756950164884652048) (lf 1008922873824018516) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182341) (lf 126456051843126) (lf 125908377182341) (lf 125908377182341)) (node (lf 6241755165) (lf 972878683977744396) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 8191291225207982391364) (lf 3244301) (lf 3244301)))) (node (node (node (lf 109960357789828) (lf 3391829) (lf 109960357789828) (lf 109960357789828)) (node (lf 26941055082509) (lf 1117004865827602456) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043708269824413548682) (lf 136353133035596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 107598678058756990325784612) (lf 8560054946807259938842) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 14026940553) (lf 3408255) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 8043735265026314502172) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 114912724066449) (lf 6051207670890045292552) (lf 114912724066449) (lf 114912724066449)) (node (lf 136355080093896) (lf 8560081973902582349860) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 8043618172539944263818) (lf 11543863340) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17248493729) (lf 1116987273641639980) (lf 17248493729) (lf 17248493729)) (node (lf 66526426865689) (lf 7674728314962298044424) (lf 66526426865689) (lf 66526426865689)) (node (lf 136356019617974) (lf 7969930285327948841008) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 12013838499) (lf 136348502523990) (lf 12013838499) (lf 12013838499)) (node (lf 927851487757353094) (lf 9150539925943575281722) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 6510338127) (lf 7969687076654419230742) (lf 6510338127) (lf 6510338127)) (node (lf 3522841) (lf 8781650087062056714310) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 8560289168072744091736) (lf 286725)) (node (lf 12013887651) (lf 14630871130) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 1116994970223034426) (lf 1646665) (lf 1646665)) (node (lf 105784551419033653416149022) (lf 7674566193072293806102) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 221195) (lf 3359063) (lf 221195) (lf 221195)) (node (lf 90673421238059478307602444) (lf 1035944469373550616) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132458688581) (lf 14227783764) (lf 51132458688581) (lf 51132458688581)) (node (lf 125909316706469) (lf 909828290133966874) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1204243) (lf 9060401163) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 9150539909450900865052) (lf 135802505339063) (lf 135802505339063)) (node (lf 941365585509941392) (lf 7305586267904576503816) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 15906660523) (lf 1044936279626416164) (lf 15906660523) (lf 15906660523))) (node (node (lf 33537319477275) (lf 954863185889493046) (lf 33537319477275) (lf 33537319477275)) (node (lf 140750240481440) (lf 8486511174787770613804) (lf 140750240481440) (lf 140750240481440)) (node (lf 103971162662587912732344344) (lf 7674737322161552801800) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1693419988130267224) (lf 891817192172601406) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 1335431) (lf 3244331) (lf 1335431) (lf 1335431)) (node (lf 6912663591) (lf 16644137080) (lf 6912663591) (lf 6912663591)) (node (lf 57729259970569) (lf 8412634141893413404744) (lf 57729259970569) (lf 57729259970569)) (node (lf 12986944727638820388896) (lf 7969741119849947774998) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 112711552868493) (lf 3342687) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 1117015860944044056) (lf 3288719403) (lf 3288719403)) (node (lf 114912724033677) (lf 1008926169741606998) (lf 114912724033677) (lf 114912724033677)) (node (lf 108203214782563847118798886) (lf 6494001599448057430048) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1286277) (lf 123154362794008) (lf 1286277) (lf 1286277)) (node (lf 16711622839) (lf 8486529180390187106332) (lf 16711622839) (lf 16711622839)) (node (lf 14698569875) (lf 7969714090555602108424) (lf 14698569875) (lf 14698569875)) (node (lf 1941677) (lf 8560081975002093977638) (lf 1941677) (lf 1941677))) (node (node (lf 1302559) (lf 954865384644313146) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 7822338321638029361206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12765570287955625001034) (lf 828744804203675660) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1941725) (lf 972886383511928902) (lf 1941725) (lf 1941725)))) (node (node (node (lf 9463472261) (lf 3178813) (lf 9463472261) (lf 9463472261)) (node (lf 7046750217) (lf 94563771711512) (lf 7046750217) (lf 7046750217)) (node (lf 119311039013061) (lf 9150611991234194735176) (lf 119311039013061) (lf 119311039013061)) (node (lf 9445746397716005191888) (lf 1071957876451164182) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1302667) (lf 3285391) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 6863008536317934354460) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 9150593986731289870426) (lf 6375989323) (lf 6375989323)) (node (lf 131407143297191) (lf 7674728328156437577760) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 84023517546408279781031942) (lf 954848888546885639) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155389082) (lf 8043618180232095678508) (lf 104466155389082) (lf 104466155389082)) (node (lf 990910679573217476) (lf 7305658325498614562824) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 811059) (lf 8191246172719034187814) (lf 811059) (lf 811059))) (node (node (lf 12819095707) (lf 112159246434380) (lf 12819095707) (lf 12819095707)) (node (lf 125907571876035) (lf 1116992771199778870) (lf 125907571876035) (lf 125907571876035)) (node (lf 999919527894007962) (lf 7453223273088327909388) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3514795) (lf 1071978769453793374) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 3162443) (lf 1237127) (lf 1237127)) (node (lf 102816082649251) (lf 1116994970222805016) (lf 102816082649251) (lf 102816082649251)) (node (lf 1663051) (lf 8486484170782192386124) (lf 1663051) (lf 1663051)) (node (lf 1892579) (lf 8560289131788860375062) (lf 1892579) (lf 1892579))) (node (node (lf 3288473609) (lf 3187075) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 9150422815860589019164) (lf 12282388643) (lf 12282388643)) (node (lf 53331750395977) (lf 765696606900404250) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121032805) (lf 7674593222366639472676) (lf 8121032805) (lf 8121032805))) (node (node (lf 85232590957989897410068490) (lf 918828887084204039) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819292319) (lf 954857684774584364) (lf 12819292319) (lf 12819292319)) (node (lf 53332287348809) (lf 891813890416492552) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147479) (lf 891813893100847152) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805813393) (lf 14227767307) (lf 10805813393) (lf 10805813393)) (node (lf 8412670172895966150788) (lf 8265060181606887161914) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101305045) (lf 8560172032700990390284) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 7674755370644922777670) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548875) (lf 3178785) (lf 548875) (lf 548875)) (node (lf 6778298403) (lf 15033491552) (lf 6778298403) (lf 6778298403)) (node (lf 40136939708425) (lf 119859250413626) (lf 40136939708425) (lf 40136939708425)) (node (lf 1008928926708908190) (lf 6125057705276382412822) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1269899) (lf 3178841) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 123151745466392) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132727140365) (lf 8486484175180238897236) (lf 51132727140365) (lf 51132727140365)) (node (lf 130307497435301) (lf 1044936278955327514) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1237139) (lf 94567328481304) (lf 1237139) (lf 1237139)) (node (lf 100617327796375) (lf 1035913683047989276) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728595) (lf 8559964864919107715080) (lf 1728595) (lf 1728595)) (node (lf 15235375275) (lf 7969885242734605287460) (lf 15235375275) (lf 15235375275))) (node (node (lf 10478164998020239958042) (lf 981884783653765174) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 5033730115) (lf 125355869110316) (lf 5033730115) (lf 5033730115)) (node (lf 123709622493385) (lf 7674755336560062316552) (lf 123709622493385) (lf 123709622493385)) (node (lf 136904835801273) (lf 999903583229689918) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1597579) (lf 3391789) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 918820090991050776) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745161) (lf 116561655005256) (lf 57730333745161) (lf 57730333745161)) (node (lf 141302345490649) (lf 828759098526138390) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 112711552966797) (lf 3490145) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 15435874328) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132676) (lf 1117012562409111638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108608643239) (lf 8191102054232423186464) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 116558702723204) (lf 196615) (lf 116558702723204) (lf 116558702723204)) (node (lf 34638576115739) (lf 136349911810076) (lf 34638576115739) (lf 34638576115739)) (node (lf 102762974726248130400632900) (lf 6493992579054663139336) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1957999) (lf 909828290939273254) (lf 1957999) (lf 1957999))) (node (node (lf 6375612447) (lf 1026922978682372154) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 112162400469046) (lf 46734412161093) (lf 46734412161093)) (node (lf 12765570287405265141786) (lf 8191029985643268849676) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 210014640652350) (lf 936859785516154954) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1155205) (lf 3547567) (lf 1155205) (lf 1155205)) (node (lf 7046832137) (lf 1116987273641295896) (lf 7046832137) (lf 7046832137)) (node (lf 119310502109321) (lf 8265096220299510841420) (lf 119310502109321) (lf 119310502109321)) (node (lf 9445746397715736690848) (lf 7453367393773962166294) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1433735) (lf 3391859) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 8264961085922410414108) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 126458467762266) (lf 7449862223) (lf 7449862223)) (node (lf 8781695141208057757862) (lf 8560181050895361425440) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 100066162565254) (lf 981870489734168604) (lf 100066162565254) (lf 100066162565254)) (node (lf 4094009373) (lf 102266124582956) (lf 4094009373) (lf 4094009373)) (node (lf 52232641470535) (lf 8560036922513145774088) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023635) (lf 8191291208715307974694) (lf 2023635) (lf 2023635))) (node (node (lf 14966841503) (lf 13691314252) (lf 14966841503) (lf 14966841503)) (node (lf 117111747322053) (lf 8412724203990356328502) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241869901) (lf 7453250294686092181516) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 8560181067388035842110) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1677795333) (lf 3490125) (lf 1677795333) (lf 1677795333)) (node (lf 6862972516324592599178) (lf 1008916274136809496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893214411) (lf 8486511192379956658252) (lf 13893214411) (lf 13893214411)) (node (lf 1859747) (lf 8560009910810986151962) (lf 1859747) (lf 1859747))) (node (node (lf 5436219409) (lf 3416479) (lf 5436219409) (lf 5436219409)) (node (lf 1515699) (lf 8043699236229295472668) (lf 1515699) (lf 1515699)) (node (lf 12396644407632502292496) (lf 828739306377019400) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 128108608659657) (lf 8781397866791225835556) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 120407060603027) (lf 954857688331354156) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819308705) (lf 8486457131592242069548) (lf 12819308705) (lf 12819308705)) (node (lf 48934106505241) (lf 999900281473581064) (lf 48934106505241) (lf 48934106505241)) (node (lf 974903) (lf 1071957878195994672) (lf 974903) (lf 974903))) (node (node (lf 1008894837821505680) (lf 119856096297046) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98530627489893313900199942) (lf 9150503897146556252218) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 14832803997) (lf 8560199054298754662412) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 7969930297422576746566) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 15301927012) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745223) (lf 9150593969139103825978) (lf 57730333745223) (lf 57730333745223)) (node (lf 122610177917086) (lf 7231862349700968775702) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 42334217805837) (lf 3359067) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 136347495612440) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 8486511196778003169364) (lf 114912724082885) (lf 114912724082885)) (node (lf 1062975421309026468) (lf 8191327230915257237530) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10403111059) (lf 109960223064088) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 8412697168098940895260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5704933395) (lf 7969687068957837836296) (lf 5704933395) (lf 5704933395)) (node (lf 129757540335786) (lf 8191327236412815376420) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 10805813403) (lf 1026920779927552054) (lf 10805813403) (lf 10805813403)) (node (lf 13624713411) (lf 8043618185729653817398) (lf 13624713411) (lf 13624713411)) (node (lf 1117015867454554312) (lf 8781587002582412951560) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1121531562716496056) (lf 909834889216999492) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 1008892084880637976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 13422477384) (lf 128106595147973) (lf 128106595147973)) (node (lf 141302345490593) (lf 8560081966206000955414) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 7527046286980775231620) (lf 3391845) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 7822194192156302082076) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 1035953265466703958) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 135805324288199) (lf 891813892027105312) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 30238650343447) (lf 136348502523928) (lf 30238650343447) (lf 30238650343447)) (node (lf 11584825526706189451290) (lf 819749695953223724) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12544308438262711230532) (lf 7674584199774221926408) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16040911055) (lf 1044936279760633894) (lf 16040911055) (lf 16040911055))) (node (node (lf 4228112407) (lf 109960223178824) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021381) (lf 8412670160794827784246) (lf 55531042021381) (lf 55531042021381)) (node (lf 122610245066955) (lf 6493947545257412608012) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105569) (lf 972891881070067792) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1613957) (lf 3342661) (lf 1613957) (lf 1613957)) (node (lf 90067113590792198824411146) (lf 1035927976698888216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035209) (lf 9150539935839179931724) (lf 128107132035209) (lf 128107132035209)) (node (lf 6778806339) (lf 7969885235038023893014) (lf 6778806339) (lf 6778806339))) (node (node (lf 1695919) (lf 3252619) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 9150404801462079504412) (lf 11879686289) (lf 11879686289)) (node (lf 16040730831) (lf 9150612004428334268512) (lf 16040730831) (lf 16040730831)) (node (lf 1908841) (lf 8191327234213792120864) (lf 1908841) (lf 1908841))) (node (node (lf 48929945346057) (lf 1026906483658555403) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341815) (lf 7822338316140471222316) (lf 4228341815) (lf 4228341815)) (node (lf 103367511432038939215151126) (lf 8560054936911655288840) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 8560289140584953397286) (lf 1728691) (lf 1728691))) (node (node (lf 53328528744465) (lf 116557561380948) (lf 53328528744465) (lf 53328528744465)) (node (lf 125907571875973) (lf 8486529194683838267446) (lf 125907571875973) (lf 125907571875973)) (node (lf 6510321693) (lf 882806691430170636) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 8191246189211708604484) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79174032212100) (lf 3260753) (lf 79174032212100) (lf 79174032212100)) (node (lf 24741897609229) (lf 1008918473160097816) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198019) (lf 125358016593996) (lf 13893198019) (lf 13893198019)) (node (lf 59930162274341) (lf 8560036932408750424090) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 14026940557) (lf 3539325) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 112160655638556) (lf 1499191) (lf 1499191)) (node (lf 123709085573325) (lf 7674476113383164837896) (lf 123709085573325) (lf 123709085573325)) (node (lf 136355080093924) (lf 7010555471708161441828) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 120409073868947) (lf 1008900883859898412) (lf 120409073868947) (lf 120409073868947)) (node (lf 17248542881) (lf 1008900880974135340) (lf 17248542881) (lf 17248542881)) (node (lf 53332287332377) (lf 8560145008904202862600) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130791) (lf 7674737344151785357360) (lf 16712130791) (lf 16712130791))) (node (node (lf 2886000675) (lf 1106006) (lf 2886000675) (lf 2886000675)) (node (lf 113812943986883) (lf 8412670162993851039802) (lf 113812943986883) (lf 113812943986883)) (node (lf 53332690034775) (lf 6125012669280108625942) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 8191327255104513048646) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 1335429) (lf 1335429)) (node (lf 15369281669) (lf 15435874315) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874309) (lf 136351925076026) (lf 57729796874309) (lf 57729796874309)) (node (lf 53332689952801) (lf 6494001593950499291158) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81000834017453136398098442) (lf 3211615) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062946280693907596) (lf 1117012562409111576) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886871749) (lf 125358553464916) (lf 130305886871749) (lf 130305886871749)) (node (lf 61029942616103) (lf 828752502127362080) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14161240211) (lf 116557561364504) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 8412724189696705167388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698586323) (lf 828750301493461000) (lf 14698586323) (lf 14698586323)) (node (lf 7315693613) (lf 828755801064947750) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805813389) (lf 12214951990) (lf 10805813389) (lf 10805813389)) (node (lf 14161600707) (lf 7822320307239519846454) (lf 14161600707) (lf 14161600707)) (node (lf 136354476007624) (lf 8560289124092278980616) (lf 136354476007624) (lf 136354476007624)) (node (lf 761917) (lf 1044942878038360132) (lf 761917) (lf 761917)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 4630585349) (lf 4630585349)) (node (lf 2617548809) (lf 819749693805658136) (lf 2617548809) (lf 2617548809)) (node (lf 114912455614601) (lf 123158724870216) (lf 114912455614601) (lf 114912455614601)) (node (lf 141302345441489) (lf 936849887629803542) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1187975) (lf 3359079) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 8412490002516081475612) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 16643981398) (lf 5436465223) (lf 5436465223)) (node (lf 131407143526567) (lf 1044936279357980704) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 47832447049751) (lf 837755301658050588) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911211163) (lf 9150404810258172526636) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510599237829) (lf 8781388844198808289288) (lf 121510599237829) (lf 121510599237829)) (node (lf 974947) (lf 7674728331454972461094) (lf 974947) (lf 974947))) (node (node (lf 10805829783) (lf 13422878792) (lf 10805829783) (lf 10805829783)) (node (lf 97926681115941660810297348) (lf 981884780365398070) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 999920078253867210) (lf 8191075021639542636556) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3318163) (lf 999917876880851032) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 3260743) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 102260353220632) (lf 11745468587) (lf 11745468587)) (node (lf 8560226109437932765320) (lf 13690912844) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15504023779) (lf 8191291199919214952470) (lf 15504023779) (lf 15504023779))) (node (node (lf 2214731789) (lf 3449251) (lf 2214731789) (lf 2214731789)) (node (lf 1532083) (lf 8264979100320919928860) (lf 1532083) (lf 1532083)) (node (lf 14966972615) (lf 126459138850916) (lf 14966972615) (lf 14966972615)) (node (lf 66527500755017) (lf 6494001601647080685604) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1269787) (lf 10470121500) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 8412634126500250615852) (lf 12819325111) (lf 12819325111)) (node (lf 53332287348821) (lf 7969786148149640167432) (lf 53332287348821) (lf 53332287348821)) (node (lf 958549) (lf 972878685991010346) (lf 958549) (lf 958549))) (node (node (lf 10625756950164884619280) (lf 1008922874092453972) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412670172896167502018) (lf 136351656640566) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101305051) (lf 999900281742016524) (lf 15101305051) (lf 15101305051)) (node (lf 3260685) (lf 8560226106682844512324) (lf 3260685) (lf 3260685)))) (node (node (node (lf 109960827576454) (lf 3424597) (lf 109960827576454) (lf 109960827576454)) (node (lf 33538393350157) (lf 116554004594712) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 981901273039814740) (lf 1679437) (lf 1679437)) (node (lf 107598678076771388835266596) (lf 828759098794573850) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11879587985) (lf 3441023) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 8265096193911231774748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709085556881) (lf 6124994647185017716744) (lf 123709085556881) (lf 123709085556881)) (node (lf 136355080077512) (lf 855785095276511268) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 8043618171440365453450) (lf 900819990092513334) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17248428193) (lf 8265123224305089069100) (lf 17248428193) (lf 17248428193)) (node (lf 66526963769417) (lf 7969876220142187741192) (lf 66526963769417) (lf 66526963769417)) (node (lf 2039929) (lf 8560226095687728234544) (lf 2039929) (lf 2039929))) (node (node (lf 15235063971) (lf 1008926172627337306) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 981886979388653626) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6510338079) (lf 8191048005539336503318) (lf 6510338079) (lf 6510338079)) (node (lf 3162395) (lf 8191291228506517274698) (lf 3162395) (lf 3162395)))))))
set_option maxRecDepth 524288 in
private def p36768 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaf416c517f837e0362880c1f90441209606080c50c2d0976412825c8fd7019488040bb8fd602ea03bc04700ca01da8bec04b20cd45ee2718616a2f3040c26a80d8a2ef442404e516180ce4402040c04d01011f9605d87e511ce45820c0c08f0301458e42c87cca20b0174045910522c51f9e05d88690fcd45d63ad9024a2e7216c434c8e910d145c604882bb01b145be07f81eea1f702ec87d8142a2db1084275516b818a035c16c516991fa1eb28b3c03b0139458e25e805d0726458a8b2c05d22c710541f8516190e213b28afd10901311fbe3f780baa2bb150c2d0515b80ba054c0a151598182455e06982d8a09f187c82751558fa221d28a9c7e50175233e47788cf0e95454602e803f084e01ca8a7c61f09e1438605d90e103bd453615f9124a1db005c05d90ed0f7520ae452882aa297019c0e6814a90ab235c42a4863909a218a884d109017543be3f380ba82c70cc405d90ef02c5413e05d84f1209e1f928a4c05d01ba026403991478fa21f728a2c5cb0a3217dc2d450d780d2435a12bc08904ad450e898825110422382898c75b226121064778840a2831fd44094829918e20a288cc065223144ae032912aa27f0c8c18d513d90f221343f147e1905622943f0510f811a03d4149910e8f871f0c43c513b857a08ca89cc783226f1e8446d88ef11d920864658820a26b030406691008f0b1d6c289857d0b9a1e123e3c7c71105435e15e90d6a267143431251318ec61e0a897c8fd113323bc44c512d887a141a0c0c1110301237646f88dc8fdb1fb405d487d91de21f2895c0fb220144a60f58386a24f1db42fd87b0a24b071c1b551238db240d2890d0df0711447e16d83570669437e07990dea23b135c06c511b89c6184a883c0f1220d209605d90ed1049208e4738822a127012c849481b91ae206a88cc0f92201445e40987d191ae1f420a7c067029d01de0788076a22b054c0ec414780be02ec87d8146907f23ec41f511381aa0daa888c04900f11f6e47487daa06f1ec447cc7a1206e23e2466c67b0e96233445a510f80a202c240cc819221b23a4412510b83d60e22884c7e511ce1f62883c08d008e02c2882c8630f8702ec3e187ee8fd31fa405d510381760fc43f4885d91ae217282fc04b20bd44060248076a1ff024c26880d8a1fb43ec05d4835906a02ea3fac8d70fe943ee3fa88d70fd120d63f587f702811efe3df8834a1bf02340cf90de8fe3239c3f850f9918e200a87bc859101d43d60d88140a1e7015484a480191d22002878c4db0c2d21664738858a1df2004876c8e90fcd43ae05d90e1a1c2203a0bec08f02f943a63f888e70f99233647d88cc903b1efc40e50e781ea0b62872c44f00f9438e04781170301438647387e4a1bf013c05850dd8182436e061836aa1b301a416490d783f208ca03ec06500f943563b187af20421e02821c04d2085434e0478180a1a3137c30b50258ec64092867c3cf107b17b42a347c98f9220f2102c203040a1d620f3c5f103cd1e1629888830f0a1f1e3e388e2a19b175c0ea8624a19705840c747cb91b21f2c47c90c98ec61ec2862c7792189431e3bc87b5218b0c9c3ca50c3a0ea00da860c6250ebe1444456887f0a6142fe0fd8051044142f63b787b0906f23ec41b50bb81ae185285cc623216f21f447788aaa16b1d6c3c250b382760bfa468c8d10e95225e405887f91be21fa403c89711f6201a858c10107111fee3e387fa913b01541104843913a22c442150af90f642b647d8896907707ac32847c58f8a20ec17f50ab8bd60692854c87b110f23ec44341e783ce02940d250a78eea15ac852c13b0aad428e162826ea1431c942f18475095d427e311850d91ba237c45645038a060314286509d8d221e9c2a3509b8ebe1584288852ea133007401983e0a12f07f40fd8348a12b019407d8076a127019422c807ca0970e74825509198fa1b6463d508da11a36442098d88a11f1ecc3cc508da10a365420b8d86a11703040628612a113137c0e6860ea10f031406a81eea10b10a42088d8c87fb01ac1fe407980ca03e403c50838012001400084bf082215341f781432103217c3fbc8c70fed41fe1ff86ad8d5a1adc3ac507d85be0bd283dc0cb01a200da83cc75d0d0241de3d088b911be23c283ac1fd03fe1d62839c06b09b20ff2838c4e301b141be08a8528a0db070c307506b8f6a1e62834c7770f2d419e07c906580ca01da831c10f025d41862f484b8a0bf019422b807aa0bb16543cc505b8e5a1ea282cc63520af135428550558dfe1be43bb8758a0a70194228807aa0a313ac42c904f91ce21c2826c2c10e75412e04984d908f94126322863d0f514106319862b0f51184604983972081183630880d50c19411e0e18635208b1354309504380ca03f42258078a083125c268847ca07f134c21f83fca07b087c10c8036a0771da42c18784a07317c43d4503791f623aa81ac75b0f0619ec819c8db116f23bc45b50318f4220c446588f2a05f1cb4816c5e90f5140ae3ab874f038a071c18d50298b9616a2813c4f90a020362812c78320471ebc810c8d9203f23ec47c501d8eb61d9c2b88784a037047c0bd50198ea61d3c36886cb059608ca80ad0151932405e2b18cb2a02b15a42ba8c86a0271d6c3b48784a0231484291803684770804161823aa01f172c2fb900d8a32169a3c0c75b0f01) (ReplayFast.packedGroup 6 0x16aa93cc88324ef238c85a5275913649ce43f8530a4e31d8c85a526f91ba14c43a090b4a4db19943318036a4d71394311524f8a3e16fa0f4c5cd249d078e0f481e301b149a646e9012a4cf074432652658e361ea2931c2650e25498689b8780a4bf09941a1525d84ca496e16f8342a4b3451492a889aa4af07441c2525591ba42d2929c7b70f51494616d83570671493e28985aca49b0b1419f9124a497022c26488b0a493023407980d883cf17c40f380d9011a0692923c5e30b89392e1ca843507f9211e35388bf108d37fe02980b29bf737ec0d88e4a9bf737fc6fd81b91d2137fe0db81b3037637fa725c1b50366392a922c7db10b5212e333871086bb0aac3f6884b06b9490e01f840f07e249068b180729ee73dcc7bc84251ee13dce20784191ee548fe02380b2a47b071408b8178a4771cb425b501b8b72406a327c0c50cce46ba324c64f0f4a192291cc2bf05b1472e04c91cb03b548de08e82df02f1414e0269052a46b04440de819702f148ce1ca91c08fc30abc0fb87e0a463038c021848d0139471639191c4a45f05e40be811f0b7d48b616c80d70a0d48ae31f87a8a453115403f5227821e48960e5814aa447073c30a522182060b6290fc72705b14676337919ca43b135430a4fe7a43a13042658fe6a43b3ffc25f8feaa43700cc0898115080a1af635e86c30eb14866087814aa42f168c30b521586f203fc86f819f009e0a5c14980b323aa17b49035213821e452a908c4fb00f5483e1d0839f0eb1482e86f804f052e482a906c089056209743f7801510c60fba0b1c0890562058a12ec08905620cc412e520b8346481a904d07f07c1481e1bf87a8a40b10ec201516d852e45b2901c37b0f51480628985a6a3ff0b7417a51fd888601ea8fdc4df080947e621b83fea3ef06140ec51f5898222c28f9c067039603628f8c68d0dfd47be01d8421091a47b603991eba28e026a8f4c1cd02a1479e3928716a3cb198434851e385820b628bfc06722fd478621f807aa3bf013c05851dd898622c28edc5ed0f5147661b180d8a2f30afc0e79178a3af073c83851d5825e044c17a51d38e7647463338716a39f188427551cd871a0fba8d2c1cb00ce46928e5c7db1021472627191aea0e30b3483851c789be100a8e2c6610e2d470e33386d0a383137c1fe51bf891a026a8dec4d307f946ee31081daa3731acc20251b789a61412254c2990f51068e07b81a3095202ca8dac83f11a946ce01a83e2a36341d411051418c3a152c0ed9141028546be166873aa35b0e5420251ab85be0d228d4c0e7085623d28d3c04b20c946661c683f0a2ef134c202516d895602d28b3c727053945961ca843707c9456e43884eaa2a71c943d4514f8d1a0f928a4c1cb029d441607b84a7016942361ca83e48fc302643f08258a10b04040f7507f87360e643ac48fb80a20a6425680b491ef06d445848f5898613b2479c78f0df90c7e027819f23310c5e18b8751063d23c6042917691df01ac83f48eb898a4412474c0e922d9239e260914e91bf02148a448d78dae4232468c1ab22b5232e25f9164919302148b348c788564212039c05d00e519f63ae867c8cff1d7433f409d810a027212cc08904b10596043816482cf021c0b343f180c60fc204cc085013111ae045846a87df018c1f743f580c60fd21f9c06307e508a603082288287017c0a1414580be05120a0c05f028111a604584688137021404d409f810a027a299c75f0a6514de3af85368a6b1d7c29a45318ebe14c23c1c75b0f051e1e3ad87868a5f1d7c297425b8112096a340c75d0d0119e63ae86788cf71d7433d48c591be2342445c8df1115207e46f881e9173237c45c48c391de23aa417c8ef105d202647788088f7b235c3de489191ae2242458c8e722a51ee647387b890cf239c462484f91ce219a422c84f10891ff642787fc915f22c4457488d91622232441c8b1110521be458886e901b22c440648bf9196230a432c8cb10c922ee46588ba914f23ec45f484d909a2322452c84d114d2256426889490f3213443c4857909a215a3e0c8a50f81228e46388a29127231c4494815918e20523ddc8e90f75214e47488528f4323dc3d048ed91ea1e82475c8ed0f41235647587a091a723cc3d0484991e21e823a5c8d50e95211e469874a86a3211c1a847c190920d4200bc7c1002d1ef63de80168f771eec00b47b98f72005a87ac10900be43d289dc0692275428e04890a2a07f01ac81f50598202416223ec09308f902de04680b6816b023405a423380d208ca11bc069046d08d60348234847301a411c426f812209ba1ffc06b07fd0546033815080ff019403f40b3811a02ca058c08d0161052e033814a80f7019403d501b811e406a0bdc08f02f505e6047817882ff023c0bf440180d61002201c06b080541ce1ce9072a0bf03f482f423b80d208ea8d2c2cd2239468e39487a8a34305640ed519f837e053a0a6c0670299467633680369063232c418519b80ce043c0a6519981e6023405980b1232f46540f7502d8f6e40b20a4c10f00ce44d40a451958f6e40ba8c9c72d095d464632187a8a31f070c31881ee880b01ac20248298e4e0a7a401c8291005212e452884aa31b1e941c1518b8bf62dd2436c84d10d946263ec87ff91ce1ffa8c3c08501c209f40208098a30b00cc1f35183811e07248bc518181fe)) (q (ReplayFast.packedGroup 6 0x246c3908edd1c21244e30c834b0eb64cc449e812b1ebe261c2e988ed110622bc48985d3011a023c4b981d1034a17944bb49738ba6024c04686270c4a17d44cb85f10bca26044c7851312e614ba4cbc5d30126023c2e18977a696263a4bac9c512ea25dc4c39343131e05840c18619018e02f40478e6b122525de4ba85d7121e0d2c3ad89c512ee1c7c46188db132e404c2b489d6932f271448789750eb6175c1a589770e3e230c46d903b0f42211416d934306ae0cd40b0892492f31cec38c4977812602448e286190196031c04789e12686280430981610bf23a324bac5d7121e0d2c3ad8093012215d44b789750ed242d446d88d91186407c38d871f0e2a265c3d7c72f0f5d25d69988edc92df024c04891c492d7230c4b2c8db0f0d24e61a5875b11c623b48099330921f2594487896f251624e42ed834d05b61da44ba89770f6e49944b7834d0bb61d6c4b589791186236c3b49024a4cb25dc2ed834d0ed21d6c2f492651186236c812d025216925d63ad8093012215d485a88db11861c6c4bc896b12ea233c329871692eb024c047850f0a26491c4ba528b8ed234cc4bb928b0a264cfc2f28974a51715d42e9928a9cf321f42984973891a12046ec490f92ca2714996934312ea023c487812b127205846fc813b12e539ae0f781d51cd527164e28e7912f94cfe049808f0a1e144c2e28974a6571e84422911e92f3024c0488978a04b15f448749798e3a47144bc4ef7811a0244395933e9cf3023404882f30e4e0a82738c58f0a8d27164e289b29a6702340478d329b6f158c5034db38eb60d5c812499786ae265a503d255109127169968329144e27146d9895f02c239cc9a18a069b6b032c0638093011e18542e14db39b6a3bdc6db82f31b6536d60648271017a0234048808f1b6a0bcc738827d05b239e26dbc08d011e09dc1398db6a4df0b641c352698192031c05e82d9226f0dac1c34ef784e24caa4e2c08d011e2714699c5eb03d606924e2c0bd00364194064802d04660d2c06580c70046023c4e2891b0be2079c179837906de0df409587a90e361ca477b8edd132a34cc5054ef7819200b4119898713c234ce1088d329dbb174c76e4ef190923b8e46e9270938b2714390834b0eb604ac7088edd125226542be926910913b763ad857511da2124441926e9c231d6c48f898713be44dc81d49c58bb2175409589de92370d2c3ad891b1302272c81d88dd139a21242e9812b1389273604980910e3e2732699c0911b6638441988ee31a66090c77b4e119de2384417c8edca69715dc9a4c5130a614d0e049808f0bc24d0a859c77521654d1e28885650a614d162ed8775027615942ab90a90a6139ce015801b025d36ce0468091011e36cc73882751ce54d0e28f85c4a36b1e9c0d246ab8d561d62673c091011e0cdc67391b4a6830844966533f843a0a8299ec2ff11ca1e0a99dc8f90f5d27368e289cca66f1da499b47c58f8a23fa99cc29505b14cde17f90b511cb1f2447253318126024438f9330a66b142c25a53338bf216a28a3c03b00e6451c4645331a38a265a7afc9870aea2652745c091011e3a2c7af83311f194cbe39787148f8f1f1c298532d8056031c0a848c5918a23fa995c0c9017a0b62939d273109149863ad9260a6530b0c10082348413081c1048758a64f22644558624a64b022415387eca64707e411a53218c2a0304284531f8c62185298ec1030a1147e61ca91f8a637042487d5319849e3cda98bc61d0c42364a98ac30d02a10a2e07a828b01694c4e0e3833f02f14c463b587ae893f17a424f87a8a61f03fc986c1c301b14c2e2708402a613134c283530785760a24982c1fb04dd4c0e01992e9202204ba980c6e518914bfe36f86d918894bf697a80d9011e0d22920d24107dd44be89785a8a5f71c64392847c8e87162c44a87d6802f21b400b43018486389a17dc2fb0e860c0297cc03b090a026a97bc5a508d14bd604882c501b14bce82592f18e4a1c4a977c2c904654bb62558508a1f7017c87d52eb80b200da974c66925cf1dec3ac40a785ae1cb4053829ea5cb0a9c0fa827304b14b8e266869d07e14b8606b80c5046a007c03d52df838a045c0a852a789b24a9a87ec1ab21fa051296ec29725b703d405a52d9870a06843d452d786be0b941a152d586ae404c81087b0a5a70afc1b552d1a5a20e2292bd01f0f5943063cf85fb258643041a99256a5a345e432850c18f3e157c86052cf83a21892966c6550cf54b2e288855f0a614b2645388b4a587144496148cd8caa2332963c5fb224e4b1631288af12014b0e2af91270a624b0643f88fea57f1ed43d452bd8bce494a95dc5e70a8d4ae60888178912f225c0c952b78a8e4ad63a98690a567147c86752b18a3e151a953c39d07fd0fa6953853687bf0f7c01083e8a55f03dc05a52ad80a61284955c39707c14aa63aa8696a54f220c47652a58f661ea2951c5f92543172c312529f82e246aa94ec87d116e19e43a2852e8b5f18042d752998bc61d8c33084750b7e4a64388529b8f6e191a94cc72f0bea1eb294bc7530d261a4402c839907c14a562fa90c8a5270f6434b529185be4a3e1328348a51b17d42e0528ba4f214c2944c6610e214a1e3db81eb07094a161a98344a507178c23a85bea4ff179493f5281901a23b293fc1710b8149f61ea909ca4f7199401b45ab8bf2) (q (ReplayFast.packedGroup 6 0x24b42cc844d00d21e3c7ac80671c4203a406680bf00d2054c795806f1d5207bc0cb819f030639d46e691bf021206c48c48164925b1ed448b8f5909ca01ac03289bd125a164c22f83a90652245c2ae87930ec21ddc99f92c3201626643508fc4933326644f18a0d13ea174c288813b215126f63bc8327130d24b64968f5900d60ca499f92ab082a3ea2496c7b500d601a4033897f125a0ca43c98777267e26f47148e590d42399a4c8c72b0f5124b609d89b6922f3d64272806b00ce01944c89367218e24b4231891712fe4cfc4db813b1cc524b69b3892d269e245a496d0c7132201a4378934f125a4cfc7a95359847e090c9ac83791df54d3e194934ea6cf26447ac933f26c94d8e9b18930a6cb01ac0328d99082a3fda9b1c06b00ce105472b81531d953d1e288852e932301ac03491d10f6a0ca43ca934f267e1ddc4938921125a4d544c8854d1e8d47463bc832523a14d864cd82271439490e1c692429e4701ac03480651a8e3b9677282491e454d7e035806900ca10442158d46a6bb4d742af8573136d4d764dd856113e14d6e11e823f1abd4d6603380651d43386c69c81531d413ab6034806700ca352c71381531d59249e493935913e216044db53598ad615bc4dd4927924e245c2b389209eb30ca47ac535790a60eea4c8c06900ce38a44c882470de2399a4c8c92d0ad626441138a0c925b24b4488535580d6019c0328d991a1a15346c5535182ae24827accf59267e4d429a9c9f5044e26229a8cfbf00d63ea40338e430a9a27da9a7c0d1019a019c9a7935102ae1854721535181a2033430a8fbea69f034406680650c2a35ba9a6cd6d02aa340a7accf59267f03440668614a65b054c75e4f599eb20ca499f52ab80ca35ba7acc931019a034430a934d00ce3d6419492ab265a266413d89f4a01701a41948f349eb30344067806b00d21a6c39d900b1eae3d1c34e8f58a017402c7fd869f1ff9402e35086a520154d363c784531f714cfe8128fb8a6633ea43528fc6a65b01ac034877723854b0e0358fa8a5571de44c348a99152429a761c2f91d8524b6113892ca55317943d450b98a2242e429750a98aae42a42974ee79dce091c69b528b80d6019c0328e3d1ace054c75b5269848608fc77a52658e56087495482f4a3a301a403382dd0639461611f8d949e0301ac0328d67047e3c028bbc06b00ca359c872c2431ecd22a644388a8a04b034405f850a9ebf116403f4edd8fa6217c20a83ef001201ca745c7530eae082a73fc1c5029539ee1c6840b07dd39ae02690e487ff13841ff4e11872e11f26dcc041056607d413b87bd104e09626d6c2ad01c21fa26d4c5b921a5339e10282328fdb017c0dc87ec947f0dbc1a14a2b874a1d62510c0bf017a0e5c02b8036941716ec8254a01855e08a2426c05707c60f9c2a18462905b0964416884d0e6906060c081a493f728fc04b8a2a93df236c45b867893d311848bb846493c3012403e49df8b26433a4edc5eb0c99275e2e992c2939b069402780b4939711d425b49598cbe25624dcc6930d220164955499f8b9617e42d349978e5a02bc14f4995878e0f5c01b4847803a46123a5c09301224742371c9c5004626cc37188470e9525d66a18f2b081e3cb2423c7b5012602444cf8a2105b6089c3b98ef714361d7432a872712ea1c544c387950e5e1be42c9884713f614444f4474b80461d2c77b86f68e971b8c064802d046627144cf8a21044e3cda371c9950dae03244d989c50196031c4cf8a210dc21b8c51389c10f6a41744fd836b142618542fd874a932b26543bb80930122289c37391c51435265636b8023138a261c51386e71dee286a4c7c777130f1ed43c948a7916a1dcc11388a70d4d008e01189b292ef221c2ab49758196032404980910e9a1ddc4bc49738bb64d1a4afc5e90f6e454a4acc6ef0d2124a6349875505e9008e0118929144d24f610886809273024c048871501960324049809123a524a63da89c50192031c05e836b05b20e0a492c093011e17942e1490f921e36b42408da8921f12142448e509217478c1c4474b86ae3e3a13dc13b1c85008e4cf932d138a243c011874b12164d0c4af892504f64af44ff427b8eb603240468091005a023c2e8816105b60d2c73d8db91bf209ec3d08845066a0be41198e74924b243c011932d138a1d2c4af82db06961d6c046808f0e361e8c49285d102c21e846738db91bf2211413a83351cfe0d4c17c8385230239d2492d32d138a008c4859343019600bc00d89ff1252249449c858f0c8227bc4dc83fd00f204ec71e8d03082a38fa49cd34312723a2c2b889ee92730324063836a92531e8c934491f85b20e22485c0231ce61d2e0958d3313be265416d87690eb624a42be890b0f4e17242f885e5139627fc28980930122471438b8a0b0ca60ecc3a5891b910614ba485cd3313be24a44ca87691b6a242a489c5d9140d242e3c289fe8047243c4e289751226008c9a1834b0eb6024c048812b12a2242c2e5903b11b6230c38f91c512b1008e4e289130eb6024c047895f004617242e985cb123e276c81d85c30b8a23644eb85f50a1e221c85340238c320d2c01189390aea246a49cc0930122384438f91c513c1246e0e8834b0eb6024c0468939115e189c272901311b6230c38d8721139a079e2f884b4804718641a580cb0192031c011808f03ce) (ReplayFast.packedGroup 6 0xa400c8ec89a6f00a400c85450bd20f8268ac06b00ca359c6b684111ad5344e9b58d1e8c67101c06880bf0c66141a482cd8d0816360a319c6d300222414319862b22a5339611e8d5a925705540d581de920b4d544fb481b80520064251854507c11a8e3d4851d894a141a008c6d3080e004431c81f38c7e042e06880bf22a6141a00bc5430d45004649586d3080e019401480190022005c6c984091b02150c1f0810b0f6e402a00bc6d31256004428e84070c5218bc00b840900ca00a400c81f31da63592351c10b201507ce03287a90216360c3c781358e461bfa085c5431fb9005e369862f0c521ea4008892b00ca1b4c6b5851d1b2a1e3c2038e53002224ac03286d31ad614746ca86a30a8635f41c680671a1201a46a480bf00b6006408585a302560bcc0598d3719ee01140f98085002e363c2dd8d150e061c240848d971b72355200bc085071a016c26284891232271c2348135002d1ef66c7848919ed1a8e3c784070b391476203806500520064209840d1afa364c2a183e11fba18bc805401192561b4c203806b00ca00a400c8d871b1618bc008841f1da635e2008c01112560194035810b1b1504362e69348821703440668616802324ac032806b1ace36343c786d31b1618c469180ed00ce341c0d580691a8e339402d89050a3a27f43b1913111b6236480f87b10f5a0ad417c84c3028e1fa4008810b021a206c46786a3045114762ae8065125601ac0338d0700d2351c6b386d31b1618c469181ab01da36343c7851d02761ef44d0806500d60c8c6b347bd80ca24ac03580671a0e15740348d471ace1b4c6c586311a4606ac0768d8d0f1e1474203859d0a8635e43b3878111b2407c44385550a36019403580691a8e1ef415b87ac8f7b019403580671a0e04d4032806b1b16241407687ad09861ef2482c06b00ca022c0438d850b76344a3dec06500d6019c68381ab00d2351c6b3805b0fd20bcc69a804503e61ef228ec05b120a24dc49087672262236480f88870f621eb42aa82b505f2130c28e883492571b4c203806b00d239441d48421084e103c49585910bce14ec955855d00d6019c31686410c7e39647668153126e24843b3878111b2221c2aa8519124616fc3d480d1017e1264283492b881e10841d4840701a202fc035806726ea18b432086390c7e39647668153123a1ea41d885070e5224aa9bac06b00d24aae98d8f431e1b0bcc11f8f0c9e03101c0358069082a10b47d58f2d229e3c02728c6d31ca224c27eec02900320f9439483e09da7150c764c3e507c21ca48054ec78a0e394e39486fe9ca3101c03580670052009400c8e510a860f941f0812f0e5240e4321863f0c5e394c0a98e59082a397a729ced3082a3b32728c06b00ce394420a8fd71c9a18c49554e519ca63f74728863102a63b1a729c62d0c82394c0a98ec8a6e7101c2cf52578f02495c46c46d38da6283a9b8c2f3267d4dbe179823f26dd4d7e03580691e8a4d7c7a1536f9e1e10ac786536da6da10ac2168ff8a6db3fbc2178ff2844b0614112536b82aa15344904f0b90be21743fb87e9001a050a4f2c40720491b4e30c86d313ca101c06880bf00d60194785850b1b0d4da62068d7c9e174da44f286d31e16101c06880bf00ca142c1798d36a6d3034405f840700ca1b4c4f2850b1ad53c2e369840701a202fc2858f0aa6cf197c34953658bda402e0128019207204ba785c9e500de0194785900b1b214576352873b1b2d3c2e03289e5041a101c037915d1afa10346ca8f0b1aba3cfc99fc6ff0dfa197c34b4f3f819e02fc37f872b05b13c2e0328069047a3522369c9e5080e1b4c785933f081e01bc8ae80d1017e01a4285823f1e7d4cfe06880bf00d601a4285823f1e853c2e203933f13ca3c2c20782f301a202fc035850b1e193c2e369840700de45744f28f0b05e64cfa785c0d1017e142c785524ba4961f329b0c6550cf11b4e3698419267e279420380d1017e01a42858f139e9a0bcc11f8f128da701bc80589e5080e034405f806b0a163fba367c6d30e9a1b3a734c1ab1cd14cfe4f2936113ca101c06880bf267e01ac4f2840701a202fc20c850b1f494d86203806f00d616842a1902526354d3e72081531d754cfe2858fb6a6373e94961c40f1f31453e0148019229d0896042803b01361f743ec87f5116208940a049e593ca10ac203806f01a203342cf861526c94aae0a98ec4a3131cbc87ec7630f5943b623a8710a1530be415a90fc93cb01bc4f2900b8afe160449b4f598b76184a4f2c06b13ca01946c484072015399e39680af09712796037841108261024511878711b621f473389e50ba614da733ce6700de104427389cf08121054203806520163d646bf500b80de167a7acc3d90dfd399e03784130822102420a840700ca366c8ae8d82941b0e4c23449e383624c6a4ddc5e10f5125fe4cc8d66928304ec1138e20927b01ac0328d67082635c2496c03f00e60ef442987ce922f1c7c49e406f9262474448b892d0f1e3d6403789e312821054210806b0a863e524a0c91700de164c496878f12fe26dc09d812b1376033405f806703de25040ea8e0293eb04ac0f749e3925a27dc4cd813b122e1e3c03380651a0501be496806f122e16643789360826704dc09990ec933310542108f9480df245c496878f00d201946a1900b01a2033430785a3122e)))) (q (q (ReplayFast.packedGroup 6 0x1ac0328d671aca347c20486411ad5042e2d08431002e1414008840700d601940d7810b1ace35942658409071a35ac31c81f30a3a249c677451d8fc6034405f806500b6009404280df00861fbc15a82af0a0e358c6a9847f0136060c0c293131a2107ce032806b1ace019c681855309960344067886307ea1a6c352873b1ae5042e21880170a0a0044203806b00ca360428e8d790216363468481d10bea07cc032806b19e635e43268d870f46123425c89ce9a131e3c0e885f5124e19344f9c7a326e1249e31f89f30f51042e032806b083e361c31f810a8a3b141400b84310022249c28e49f381a202fc255850693cb019c0328d05081234224b8c41326d124f63d187a712e21932486c065004a00643c787b30b22360c4ea812f07620ebc2f589f32346271a28ec40700ce01946828409081a342428e8d0e8b4310c400b8505080e01ac03480651a8e350c6a28409081a35246a7851d8c7218fc3c7893c88631414203806b00d214742188421084e24347968f431e921e3c81285a10c7e24f64b887a8921b1414486893d13ca344e31f86390f5127964f2893d921a10c421384210a3a005c282840700d63e947f982f31279168601280190a8204bc2f585a0927b1e3c99f490d927a10c42108017080e034405f806b121a4c6a49ec431084e147449e80cf017e01ac121823f1ef64ce4788493d8a0a10c4210851d080e1e3c79f893d12e3034405f8ec6927b01ac689486584fa0272218c51d002e1414203806b1f2a10c47e9842d1fb21e3c432893d1d8a18ec32187a900d601a479e8f3f04863dc249ec06b00ce39340a9893090cb01ac7e9842d1fb21f0e3c793728863101c06880bf0a1601ac00b851d00d23cf412380170a3a01ac0338e4d0a0a1904762815309ca3e542ae8fd908621e3c432893711c21e1a28ec071002e103c008851d0aa6248228ec06900ce38ec71182f3047e385a00bc505080e00a400c80170a860f8200bc51d0a0a101c2a180168f1b1f0c2774017802e1e342ce422582a60394112451d927a101c4b8850501a202fc285851d245524f6282854300ca101c0348d15127a35ac798841b1f76453c11f8f02927b004468a840712e214142fa8415127a36146aa864d0f1616726aacfdd1aaa1ea268ac06b1a2a3e926c2c02900320f8400b86431aab1e2c2d04d1580ca01ac7808d6692e3101c282853f0f4a3552319c6331ace10947ca46338832102c6b245058c66009400c8d150a091b4e3b390b48c57009400c812e8a0b18cc3d384070c56034405f85050f4a4d92112c109044918ae319801100d625c46c08d850da618ac9b7935e8da736046c2840700ca1b4c9ae84190822152420589d50a8a35f2369c0690da610547894d85819a02fc0d081ee9b03009400c8d158bd6179c0974d1384863dda319c6330022019c6898d15083236046c282431c65361600889271a2936060348067124e389a68ac01100d601a40338d811e8a34547124d818c66344c03580671b02090c7184d81802218cc0358d811a2a3de26c0c2431a2534de1218f689a270044035806700ca344c6c489271a15349e6af82451b35344e008806b00ce01946898d071a2b152c4fb4d138a9227da319c011080e034405f806b00ce019431989711a2a359c6818d6d08163594285851d2092344a68ac971080e034405f806b00ce142c68a8fa71c7a152c9a84d1592e2101c033840f083239047cd85530a3a41249a7892092e301ac68a8971083210547db49719f4e10ac7d2463380220dec31949278aa627da483c9071faa10bc7ec4907884a109c7fc46a3881e106c20c8fe28c6717d41bc864b0c65127e20c849e8c67101c812836d0c661a8c49386d380ce01946938d911a16187c2a989f08d47132c034806700b6105420c8ed11e9a39747e880e502a6154c48390a88c67101c812806b0c56249c9b18fee8c5717d4035806700ca348c6c493171a0e152c4f8449f882a106c8024011880e1b4c00886330f6e127c20a840f083218ac35189711f6e0de43284971880e105420784190c561edc06880cf017e364c283462b9a6e3f843158fda8d4718cc24f86d300221edc351810b880e042a486c7250a0d1a8e20c841500d23d341218f7c893f1b4c00886330f6e01ac351935f093e10ac7868fa4893f4d7c035936d080e019c02d802900323e9c72b8fef084203a47ea8d3705e61944787803d0f521a241bc83e31ef211fc24f872d095a0aa47f48de9097a2432351c633002201ac35180691e8a3e9c11f89708a3b034405f851c8d4718cc21286d300221a8c31587b7080e034406780bf00d6141c6c08d851ee6364e82d82d89b0b01ac03482431e79360605f840701a2141c36980110c661a8c31587b7094a1ea240dc2cf04863c8a351c7b7080e034405f806b1fee10942158fd71fe2206c351497185e63c3a319c0110da6101c03580650c66235c68a89711b124d7c6c38d8d083a35e43db806500d60bcc69a8d3700ce341c6c3805b0052006432887a90d120de41f18d5b08fe127c256872d01de0aa46c28cf3097a0104486c27d121a23c24b8cd1500ca101c0348d811a9636442048d7f1a6e0bcc69c87b70ca20de46c7490d921a04e44b84d8f847a357a6c0c06b00ca235c2038411081636546be87b71b01362e3e591309b0334dc01480190f521a2439283e29aab) (ReplayFast.packedGroup 6 0x4ebe527856b16f94eb60478091068d15fe2c185690afe29aa9d5d3ab0ae2161461a53ab94de15b454742ed85d60bb401b53a9896e03dc28553a78c0243f29d2c22f27471b4436693a189c20ff2944c72925114e7e2fd85691a894c5e28c9316a73b17ec866539b9136222c85353999116226a97fc5f925fd4e5e2ea85cb18c94e563bd866b0eb14e4e30085f919694e469c88cc70ba22c929c8c5cb0bae2c729c7cc6d0b9e33029c6c60119614e2e3aa8342a71344cc85a53878baa2c82778c75b1de14e169c28af90baa2c929c2c5dd0bae31ca9c1d3830baa175c579538398da177458f53818bf2226c47f85ab250b43240af9284a6ff32547688b6aa6fb427c3c3537b8e3e230a48dc91b11794de62f5817b06914c869908780a6ef17342ec8c64a6eb0ecc94e53738b9a17642e98c62917322e49665351a6a222f29b7c5fb0f59448e32a8765224549ee34c869307b649ea2dec5bd0eb1221609d88850ffa056a9b6c051016d3c3e2f28f0e94570e8c51553698ac615d4658536585ca0d7c1a250318a1e14c2437d0310509125604b88ed10de12529b1d36326ca2bac2ea8afea6cb175c2ee8c4ea6c717642e985db15e14d7e02880b2960f2c1c2ee8c56a6bb1344323535581ee02ca819d0330f0d4d464418536a69f149c0bb85c0a69715f4517534599ae157c65d53258686071c0bd5077a0ee19ea990c8db1132403a98fc7770da94c6e091803684f717ec13d53178c02169a980c76d0c0240da286c6250a1a1e0297fc5fb19514bee50785fb13ed40863b39020a5db057c0d252d589fa0362965c5352557220c45e50a9a15223fa94cc579187d4a261e88958a4ef0c6c92bc1c5022e05ea857d00f215e3d2291fc1010a1548ae0af8344a4374a040ca51ef8bf217ec63f50258aee40928e5c5690afe30aa46bc513133d231e46b88c6a37f03bc3f251a3837a0e1a8d0c2d7054546462868786a2db1f2c85a515d8daa1b3437883fca29f04c42ab514189fa432e1e984b8a153237489850719186236c898505d91b61e0281dc45308761b3a2b9c5730aea157c61c50258ae6157c53550218ad2281a0c0c5eb0301406e3b792d4a017037c8e54fe98e4a4a627eec1af2281058e0d9816284bb06cc12e4de981d237a24f7c6d913dd3b760748edc9b5b02146d64fd981ca46827ebc4d526413896270921a91d703a447545598ece156270bc4e51c4935560468e169a130d346aa49718e4e3422432c04110c9241e20d89708d471a8c4834fd18b9a4d2a4e5c5e313953df607b92ec9ef71b649804f7981c646fa7bbc51126893dce0e1931e8b5f14642d745ab8b9616aa7b8c0e323dd239e07688e691bf00ec46f4f5fa11e1832738c5e71ce13c462f28f108607080c1814d25897a3492690c1c91a413d660e4890c9ccf17c47334f4d837e052a73fc1171cfd3d262e992ca9e8b03dc8b648c981ba23227a1c7b320b93cfe3ad903a9e7b1c8c9444da9839236a2789c1c92035068e02781a29e2305c42e14f0f82e217043ab83489e1b1e9c3d18ef89e07138c16380d89e03137c7254ef98b1e191a3c9c1eb13b50c1637687930f221b3436582c9060a137c72586951dcb07e41194ed38b761c62768c6dd04221c7c96642bd857a08e2181c303046d3b360fc82369d93198439186929d8f4bec3894ec58eae0c7272cc2df0689394e27181cf0c2528060fb8a009ca3173472845598ac614442ac4e518bb617645774e4d955629ec1d98a889c63040c07f86489c4b10541fa4e238ef6197c36548d7893e235a463c49f1b2a231c6cd449f893e4db2621cc4725fe310a6d4c11f1b51385e03280f120e137a6215862109e136e6078923e9b2f01248314d93956a2afc1d98ab69b0b07ec1104d5d8a3e17026adc1c9257135562e890ca9aa71d6483f8d478cd600da6a2c76324ad34d61ca91bc9a4b0e3c24084688f170d241b543ff8d660ffa251c68d00b2088437f82910f16344c3d484a30a0504d677282430269348e07c8f5e9a43136c7ac4d158e4a19b423987109a13099414e4d0580a602c267bc5650ad615c464d4cf3871a12fc2468043246223c43ee813910ba0fba677d25303dd27c638e867893df1d9432a89ef0f0527764f889dd0ad227524f8c5750ac627c2672c71d206927962e685130a5d273e3d69021216924f66a78d61047a34f2493c5a30c1d24362dd817a903718b430a425784ae20ac99247c390fa14ba31fc5290eb1168639490388a3b0d4c6c54505892e141a218c1b90aa6050a1fac3f50842109c7f943f59fa610b47ec431f8bc612d2154c7670aaa223493b41f3903601ac7918135847e3be2085cce51a69016e14780b0802f122404d4011880e034405f80110a1610c400b806b00ca016c6b38d65081235aa02dc0170862016c00887c30a09016e035806500b635e46c3841f1b19016e4b88d8308123652008c431002e141400880cd00d6019c032805b0c32168408581f3026a35e46918d070c8206e46c3831f098233cc04280e3091a0de46ad82a90f1904d66c0840700ce01941fa8d051a42154c320919112e2243409a8d8287eb01941fa8641081a34ac3c7863f1b02101c3d485f512790fd61c684090996034406780cd00ca016c4f28d250372154c18f8cf706f2357428e886307ea1a6c8ae451d810a0aa407087ee83e7042c21880170a0a)) (q (ReplayFast.packedGroup 6 0x52fe2a99240a97b14ec3ac54bb91b652e643e8f46a96f0c8c18b54b5a4c609949c552638e4e498aa59c3d512b13b7625f8edca87302bca1c54258bca50923c9c7b70f254a4e39492929aab073c6aa486581c221924e5c7251395521e2f29486a92b1caca4a52b18bc24ac2981c10f1e99483601a9302894711242514cf380be33ca099c05f02653c2e0d9920c844b017c112483580be20d21aec1ad06b912ce02f8f0a860b1ddc18244b189661e9c25854b1884200fc039524182a63b7420a87f711a2004c002924093c7021c4f154af8096430a9bdc75d26f552b616b82d501b152ae2e78848a953015c84c812ea94f163c32543af8bb20ebaa52c05707c1528e160930e8f971f2c3c351a18bf242f2051c0a323415286a4282d8a93f023404984b6a8cb1a8c6bf94651b3552768038ff708363662a4dc0f10169526633183cd0d2130963aa874d06351b163628758984330842e985d91849525e3bd86d0a043175481054958cca085c34953d985d2434a663d39327b2331aa49c03702da4ec2a48cf191b3608fc7aa487f90fe235a974c2dd25d14ebe9d78b8aa91f023c0488348a91b3e147ce87ab1f4151ce0499472a917073c1a25489a0e61b3aa43c16f2865521615d82c10e25520e4dc8f3ca9030aec137547f809a01f2a3ec2f31f8151ee1a99174a8f301643484f7980863de2a3bc36f1cb151d60e390d2a8e70e5c01b547181ae09ba006c143001a22c2a37c3a308f9489618e9225063151b61648234a8d74a642e2496b8eb625aaa34c34b223d519e23884aea8cb10346c453ab824240f2173c77b05ce1d62143c721050d49a61ca94549ab3356469892691dc115fe2bf93aaa8c70c7408dc11b0eb1515ea2b8fb8a8c31a4c331866528bf048401b545585c20b8c01b42e785ce517a882c05322093566a2a8d58a8bf0ba401b545d9a1e154c6c6545b859608d2811c7632045273e3b189cea7df1d0429751efa3de4fbaa2cc16f0b89515e7de87ab1f155156124823d1a85514e6b88f6d04863cdaa28c5f52151513e10e82a2a89b02bc0f3544b8eae0c629f7cc810c02322a9e9d3ef153218045475025a04a4f4a6accf2124d23562a24c77d0eb1511602b944507c1511e0b585c4a88b0b7483f544397e218045f954418bd64a92a1fc113022a1d62a0bc763282d50f60e18614a87750c479082471ab150e62f8923aa86f17942df4cdb844e336a980c5cf260150d60f180d901460602a19c5270b8150c6122824f1a85244e3ad8563122542a685490fca3b30d848ec542f8e4e50b62f59252a857028c16b829ea853099410e82df24b60bd463fc36d12e116162c285630afa2a32540c4df08c529fe2b88a888b0b2a042b88c7e8af332945588565197d15b62b694290af2161453f54298ada30bc2be8a6a8adb158c2b68c2e8af715ec2b1857d148d15ee5b3857114891586a1485610af6159461b542999122a2c2b78c308ac329cc2b08a96a84f2dcc5be8565149d50960b885c4a8471d3c2a35421872a100236dc6db19c5429630090a4a827144ca09541f82763902a0ec77b0d99429628c90a489df44f4277541b8bea1922a0ccf811ea6090c6cc53d7a7ae2352a0bc76d0ede2f1aa0ac329070944be43488728f5b1db43008519225e1eb2a09c511195913fe27f84f701b1504655085711961503e2b48583152140863ad9020a7372f6c556939b1975351e3348d46a4570d4c91585a8a72b4e5401b540d82e20d12a05c571150550263008b76a80f173428994058c024a12a01c05907c600d411054018e9216a29ffc513250b236c46c8899203e4a142d453fd86b203b43f2516d8ec645b2819d0330cf53b8e8938ee311fd25de4bb88d8a4b315a492c53fba27a13aa12bc2a704ad4fe644388d8a7ef089c71553f5998a173464c52c5a58a1ec2993c5cb0ad64c9c80753f380aa44029f8c5f90bf632b28c5c5f923154fbe2fc85fb15194fb62e985cb192122ce2e985cb19191ff63fe88b2a7d7089c35353e987ee0e9a96ac4f525a94f9e01a8528a7cb2edc542813b19054e6e28c85f7273645129f1d20f08094aae9558680a7c30b2c67353d3a7a630ac2b58a68a7ab4f5461a856514dd408e81190b4a4b31d9c92c43058cbe0c12454c8a90c454e669cc900ea7bf1e1455253dd9922174c64885750ec62a7485a88db10fa4d1c65653db8cc6166c4f453d98bf632ba999c7c70f0d226e2fc85d30ec615d492a889b11fe4ccc864815f06a6396273cc5131cf14f5e85685a8a7ab15842bd8a8ea7a7159c2c08a7e87d31d7c1f453d18b321e6243fc89b10fe27929e7c5190bee429a9e6c3d70d294f2e3a785c4a793176463853c783f21b428b4c7a30711426e4619168875f0ebc84d53c589ca17d431153c3859608ca9e0c7b910a20ef29dfc65f0d2936de3b38db6a7734dcc9dc509fa13e42d29dec01f006a0f829dcd3b90baa172c62653b9989e173c64552e78cbe4b9a610cc210baa30b2999c51326654cd62e985cd198d11b626a846d095d4a6626d8614a397023404980bd01964cd22b9d2990ae6472c9dc53bb85da0d0a94cd3bd25324eea649c5cb19254ef66408c9b0ada30b29ddcc410ac232d269bcf331a6e35b29dccc890ace30c29dbc14b062d281e3ad8a06a767019403580bf01a24eca9dac3170ef94ece284845ea7630d141a3809105d9) (q (ReplayFast.packedGroup 6 0x15d451e560385ea580602a812eabff292cafec72114f157ee38e8a42abf315f42c18c949d77093c1248f189c0f381c30d8e0a9a3f3aec68f81571c05548e32a9522a22b039488a5513aa22544aafbc5f1095d4b8e1c692e2abeb12fc310841109e157ce02c83e6a28f03748a355f189da21cc434846aaa331204a8c55ef81d210ac278915500e557b689e84eca1f743ec25995eb80260fba783d5e91e0e3cdc11f8d70abd357a412382411a6157a6770824d1a85579e1a481c70685514ea1d9452abcb48a41254d3f8482091c69f52759d36091c68c4ec39c1a3b0c7584edf849a090468d4d2f8a2649d42d34d2d8c2636d406c493d823a05e2125c93d04963b7c696893d04963b7c6974d4181fa01fa125c93d049609341208d409a5b091469655e3a58227926c1c4150812360aaf0c0fb00fd577e4dc83de8b6312742d8954aabbb176c2ee8c5292271d9c48955d38a22158c2984a1b92de286a1ecc72907b14ad61ea92b51ce10f662f683d9293d286e50d86e72ba5576e39387a8a3a71e8c8e955d98e4e1d2aaebc72d207157563a887550d950fd636b841b07e9574e51386d7137a46ac4e2898f0dc53b7e123824f049a3b7aae8c5190b51573e39491cb07a2527aae6d1ab0dc525e606580c9012602444bc55cb830a076aae4c54307c946ae048808f235549ee394927aab8f1d4417a55c58e521a42ae1c5dd118554ce0198525248e54cc2df55c1a76209849dd53b1806e05dc9d855bf86ee3962adec26512e256ee15080f5016556e683e80552b3156de1a785d7118556d68798388ab6713748d755b181d2490aad7c859111d56b60b89364a2c7458ca7655ab83d6192aad4c85910a1414682894ecab4f129c6ff54b181d252c2ad2c1cf0c95568e64b8583150d56862ba857d1545567e2be8a90ab3b1c9cacdc6670e255666132826d0441565e2f6950ea7d71dcc9f55595837a45baac9c1111eb1564616490d9040708cc10182f4ab1f0b24673558da87e00daac5c319063a072ca31814aab13491c6ad85beab0f4a7482e430b8eb21b54102830aa367007c8d9430b85920c2c1195585809e02daac1d13b21ae560617082f4aaff1cac10e9366aafb1cac349557b81f207baabcc5ed07b2151aa51c4e329453c4623a8f1091cb0d5c3b486e1299e2394898557789c6136c425548b8392522aa67c227299d3c9e2f885eb0bca318a49ec93d1e4e090c11f8efc9e4f3bb41248f26aaeb017402f80631a0d55ce30f81dcaae3017407382a7017555be1778348aadb17e487e55098bbe17ac0bd549b8bde5422023c047293555ae02892aeaad3015c2a3433386ae0b6c19945bd8b7a0d22ab3c7290d3150ce0889432aacb3e1c3508f28a8971d3ca254e7d8112021c73e5563835a03b43f74f6d89a6100a77acef51e0e3db411e8f369deb3bd412582411e413bd677a82451dc1558632381010c95557e3af85db1185470e8e1873aaab7556caaec6e10dce337aaadcce10dba338a374c6e919c1538601e8072a69b4d340ac81531c81357e17983889a0334040ac81531c6534066af8d0099fb33f40ac94e09abf05546af4cfd9a72055467e5559805e0f8aaabc03b013155560848142aaa704240b24209841209baaa8c4db0b763842aa7c1c7067e48baaa6c87909e1552e26d8e10aa9306ac0a994caaa8f168c0bd5545872a0ff2169c2a705a537f610490a29a2f0dac061850699f733ec68b81531bf9550e15590e0aa831ea425281030a0d54fe2a685869a6b10cc69a553d872613141f853b3807601ca67dc15902aa33ea0efd3b303bd2e863b48767174154ee06080d50a0d54e62a68a6aaa630074a98553785b60cd2a9ad17124b554ce0e48178862307340a7430986220c241c0553180660f8aa97c1850082026aa96cf2d05f23e1a914c0fd245146ee07691baaa5708041618232aa533b9402580c320c9549e26c839d0809473e20891ce91e711344795525899e130c31154e38e46538aa91c6d90d51548623a9246aa3f0b2c11c535d8c124d742df551da3b2496c8b88382aa371edc98e52a18bee4a82a8cc4bd09d93b8e2b48ee2aa2f14442b19332918b23143d8551589b611f2a88d511149215d4522551396e62e2c2bb8a4eaa23160c2be8b6aa84f15eca13489f8c0e0594400889eaa1f1c9495f550d98260d5c5e7550b8bda12e2a84d0110a8d541e1b38380aa0b11ec2df55038d8e1182a80c34d118553fe3ad834d0bba41c2a7ec32323fd53ee02c94729087210c2d454bb8ac652ec93854f98d4a1a7c7d547c58ede1f1485e54f7837a05e2a7ac0ef09d953ce0cd817aa9e3132c73d54ef897e153473d52f3873a4bcc3338404a9db13141c983eea9d710cc91951ed884a12248f654e98c3a06bc7ec54e7822e3d62a72c3770f51538e33087129abb17846ae54e182a6386a4d7c72b135d537e33392629c6b090c71a54dd8eda1f14893481da98e3efa114c81d0451536e71c85531f0d53662ea88c2a65b390c9968d6ea9af3e4c3528f86a9ab119c38854d3a1ee0fc2a68c1612289533e16d82fca99b14442aa54cb81ca07649d9d11700e51266035806508be12649d94fdf881e3f7aa64ca0f0bf617e44f654c580225312a63c5fb124153162fd89b6a98717ec4c453898ba615d49c453ff8bf24ffaa60cd430d4a359a964d2c90d511f1e28887c70f01) (ReplayFast.packedGroup 6 0x3682126cd3f1aa2093477747c78f8e352493a8d3b0c3e3b9a69dceeb048e34ea6a4cedf049a09046a6861f1a911f1e3e38ea51e36187c78a47c78f8e461411f8eb10c3e3d5a8c2cd2b0c3e367a3e3d1851ea11dd63ba86e70ac61f1a993c3b313e14c3632f86ef27994a663d284b8a3030154a7e50178f0e056c3fd88e29d1f3e447b183311d1d3f3616e832307060e148c083189e83176c9394cf799ee3d042be858319013bcead095a29ba3024c26d930c9b9717dc99342739de6374c6e582731ba13d0667b8f4119693d3e27d90609e8333dc2bb8c889e4f31a438e8cca995732ac2fd8cc29b3b4fc46624d898bf2336253ec2e527b129d653a8a770aea29f268fd0870c29329ea2d87129917034c11a4c139b3236743d58d7493ff58242108d88919f199c33086f490df1de4401ce7f0635181639685068b2f137c9114559a69a347a24ac34f0e4212522aac34f0e42025c2ee886e875f1cac34b42fb8e9a1d3c93e413f8a32501209ec12b2caa1d443a78cb3075e4a649a4874f0ea2595465983af25321d842b1851124e2236480f8887027a42f42ab83570c0904f63a787512caa0ebc94c85f5027a0d5c60a413d875e17943a785c102be16fc659856324e2236441b87512caa04f494c8559027e1d34811872f0b2e155411182fb0c0b04ec5314555a9124a245f385d90aa9165e2b190230e5e49c446d884105b60ce412a94e28ab3304c9468aa0875f32cc09e877b0ea2156464a8cc126d21804938916d075e54322acd6550ab204fc6598a0f0e9a165c2e6937313fe1ca4ae283cb27561a4a2cbc74d0aab52ec1d483b18e461a4209fc74f0ea25954659813d0aaa0ec466292990bca04fc36b913111b6210460a928d0c0a29221d8c5a30c1a0ec22aac7770ae6158c3778c9487631b5c89888d9203e180486490fd0a32221c3a8874f0d561ae43bb87610d3642941d885550aae165c81d8459099a0be42268f411a9a56c47a7413f8dae44c446c88870ea21d3c35c8cb3027a59543bb8761027e4a6430683af0dde15cc2cb8cc507631464300916d0aae0be47a943af992a501c660413f8dae44c446c8837203e236c43e8cb3027a59543b08c1505b60d5c946813f266e362c2a9860115421adc3bb86ef0e56165c7e68fa706e21ea42f28f2719160ebc61d413d8ec204f446d86e70f0504fe17f854b217904f6b2a81830eb61d84420887d07624fe465382db06ae32cc2b1851124e24cdc8b69023119e236409f813d0c02196441b82fd056e593c199911f04b2200c0b24ca7acaa4fe465387510e9e4a6460a4ca7a02e502c6538e798b9a39e2a05d01724e25954a0586011989502e28888d9110e1d843a8855702762a6453185cd25094fe63b08c812816322c5418571203a4fe4852540b99021d443a7929926932fd4541928d86ae0b6c627c13b0ae24cda1d8d6552cb20ec462796530ab33204645940b0ec249c446c8887214a2a0a1d8d65910fa2104b2a874f2692158cb27937b0b920ec42ac8be70c0a4dca2acc87d2692593c9bd83b10ac62104b2a874d2ca61562302d46906ae057c946916c8ab31734604833306ae0954811872f25e10ec62e687510e9e4a6428885632caa060c3b0869b0a660ec41d68a990ac649c447187fb11b2221c288813b02ba056c2ac855701ca132c30294d303b9593e3cf95d2a693596443e8c5b2cb61e7c392964f194e405c9a4565ba6f61734b298ca6acb31b9c38f9659190217641d990172539596689888d90e3e21f4b2a87612cae2a0c2b88211206a1d143a38887106e1d843a7813b214a0bfc2ab8c8b06ae17d493f8bf4acaf158cb2856558ef62f4ab29c7252c9f1d3ca90928302d6593ab28c511076617642975299a4fe4a64a12564faaee185294cd48b25314cd639382650e2d326e23a91e699274cd46498c9aac9b1e943d184af096e592e07b80b0a89b1cb4a2656498eaa1d3418c54f3898206ec45851fd822253ca87dc0eb21f547d66fc81851b4d3d7602491fc9dfb130407184850b4a059440290f910da1f7c234800901353bce7798f5d04ee3bf2779c27d04ea3bca7bdc0ed23e9310e6218f7b1895591e39d84dd0e2d52fe07294beac8b11bcb21c725109559060fc92eaac7f1a6c1f945b38b6605eab1bc47f08d5586e28396370a161cb49294205840a08d2026c04d20c94b8615d961aa1f70ab43f444b3897e06ac0aa84110a9a12cc00790fa8967055420884b28d77111435d92e1080558f626e82c12c2912ce0d5854d0965466625f8409233158ee3308696ac170e54b0556398206480c39682d8ac6f141c2f4850aac6b1c9c151511d82064472b19c4e31ee558c62d188248d931b0436487588d8b1afc362504f835e413ab17c43d237958b626182b90fd158ae26686a507e14476160911cac530394b13c15900e512ce25983eeac4b21e4473562390f213aab10c07300120fc2b0fc409239958762a983f2ac370a2416c5619839605428bfc0ff22fd585e25e838f08d5046e08c811aa09f1304827400d90ea21c43fa800cac2b019407d80d8ac2706b415588b09037135c40d503fa41e40fa975d07f25d5584606180c50e7520b607784f085670acc416560f8872020203dc43900f5583614991048d571ac4355560b886e0ffab04d6091afe10547ed56098812103c6c8560783f247fab02ca31146e))))) (q (q (q (ReplayFast.packedGroup 6 0x59ac64056a98a7a41bab53d33509ba498ab52c1d515cd595680a8cdd197e157c652545d99aa17ec65c42af83ee0abc12c4e69818a5952700d45d1b3d37de6fb81a9036238026fbce691bed5a8e393866f04c61c4a414c265105110a6778842920e145068a0864c94ff158c53f5667acce2bdc2eb8c70a2731d6c89c56a18dde388a922d5a7248a48c2781c0911e0523de04388f6ad3f152caaa433d838e0cf449e561b8206478c26b961aad3b030406a850aa78b42849e29282ad3706bc0dc8e0cad33017c0308e2aab1b0194024958cad2f1b6c37a8fc0ad2b3f24a7c8f36960f2c1c2ed85d915f15a4e336847b0e315a461a78b42ad1f147c293812ea37f130c8df568d8f6e0e0a840d0812aa95a2e3ac811525d55a2604482a70fd15a1e081850aad0b15fc620856b14e545ce506917329d95a0e13294e2a6a317641d99351264d5a062bf8a971872160465a4d058ea21d543664c79896a34142574b91ad0231e43908b90ad031c7c38e8b64acff1c7c38e8b62acfb11d4b21567ba6921b52b3cd5790ea64a4a814c76b0bf21ec219ac84111320cd43a49028acef0f448f256758aea0432aacc01b2ab159ce3b286e10f0559c63779366acdf137423e566d97da1c7460c566b8e72212ab34d6691025210e4219536a6e705842e89372a2cb01643469164acd31fd4aaa56678baa17745915311a03e4c4215ac75504090ac615a82b11e3d58f65dd88e51945586608c9618ac3f4d542e2561d86ae449ab04c3572179555e0d49556a6eb1c749ba4f5b807e3d6a40dc1cf103557d6265961c896703b4259536f81da57d26c1c76d26dd34be2e68d2e8827104c6c1553388e254caa91c7652a4544560d59114aae30224ab8552f81be54ba9aec5df26b953d626194f4a5e71364979531984864c62506c4c51419572e2409616ab571edcad555a7897e587a85fc28f217d53c6049963ca76703749d954af8a9253c2927c5e1249d3ac60cf8eb09d8f065c76351e58e464792871c1c521c5519e07b95a6a41b00bc90644a383f6128aa31c065295d36de3af8db699e710246794f0b80c63c2a9bcc2e928c545763bb915c844b06ac112435d81d60d72852c76d214945062ef93788adb178ca3345618ada1582236c5e308d930ee0509140986730cc2fd8c3aa36f10cc8db50c380aa430aaabc0df2b9555560d89554a8eb08dc11a82f7054a20d2873c29321cd44be26384810c3e349489788e8a5eb09d4aab450589a214126c7cd4b1b1e34e2971c33f1fbb0444a3a4fd5838e4bd22d9c1c9022206742d94fd386ea1ea2762c1551fb9103620692e29afb1d3c76249ff93fe582420c8411081635f24ffc9ff1fa6109420e8d869fa73f4c2158d7893ff27fc7ea497f92fe3e9274ec74d0eaa3a72a0ac7b52829599622b84511ccd598e6b6905f1f6d0b261648238ab0f17541d985752b0d46462c1919121994f061a990b28cbb195432e93c0acc304ec80b54cf8ee6533ab2fc44107fd594e2fd8357206d44ce09d96528da744cc3695145a28a061c950565d8ece15d42e990b511b621f4ae9565b88ca46b423156598de2263ab2ac0c10c29347e0e18d1eaca70d5c16d94dcaca30b6c85952738ebe49ca968c7b70bd64b44943497792ee1e029ebc5d102c24f5a41dc5eb1075593e8399192a6eb17649ba4f418ebe3d02838c75b20e156ae2f595aaac7719549f555c98ae2507a7f7c13b1b4d27fe4ff8feeaac355842838646ab6322dc43e867b0f364d1aad7d3b702a14f5639095b6a04b11d4ac48527025e015c02789ca99031c5c3888c2d858e1cea541d02527aa30b4541856f1901568e02b95c8ab4354acab3c23905920d0aa8fc5fb214d534e136820a840b0c6c18e82c90409522615f82d901824b4aa2dcea91c42054c6a1541586520bd43a88794a817164484754078e461484291903d0a7a58ea81cc72520715016391963aa8030d5c5a8511b8ca61cfc3d787129ca7160c9384da98ad21b4a485c55f2ca1193e16681cf1ca6069427194011216446c72981a506be36a48e4877b0c9e0b743ac51c388a6140a485c1cf09c618548e487b71ca602fc3d487271216073c72981a52386138c30b85b905de1aaa8e1c06b00d2073c16684e32392470c3bd94018c2e05c41b55241897e49028ebc1ab03b5394e2f285eb1ca5446e0e791d7011e069469985e522354fe628f84752b114f663da9414a79b1ad4a8f539587a2559a9b9d0c911fa210444c940106694da61a7834d16a149a6035926893bb33dc4ee8936a6ab05e40bf81c90b7d35ee6be84851af5393e4878e4ea693483c1fe5337803e00c409752f7806200d49de927b07c949d609381211a8d4616265861d0a920fbcad78586a22f412c22e90ed89a211f27adc42529d2445cb144f57898e4bda78ec04f03493c6e39392be9ddf0b7497493949dd749b410e83ae9dcf04440bd4edf809e4d52763c111037a05ea758c0f31d4f013c0594e9da41e1002621c5270a4a40f2372d4550eb11b7e06b82c105763b1a36dcc430db61b9436f8cde8db71b6c6704e9b8e4a43b26d0c03504de0b1c68a4d1d8aea498268dc66f1935346668c8d1b1a3a08fc7534d1b849208f468d4d199d3a34641218e9a9aa30cfc6d44d4d80620074110407d809601f26a4c34d140d34fe93686949a771c9c13282a0849b09347ad8f1d047e) (ReplayFast.packedGroup 6 0x43a209bc0cf017e01a403380651fbe24c44e1813713fa04ec7108d03048608fc1238e2f1c2a391416c829308a611342598da71c7e38ec24689d2826f163c2ae840700d2019c0329013026e145409d8e21048e340a4e1c7b7019e02fc31886290712487c3d445158aba404c46d887d0b1e101c06780bf00d2019c0328137027638846818e45048608fc229844d1c5e38543c98e3f1c760b6414984b31b4e12344e1413791c61fec46d887d0c3201ac03389d5220604dc28a8e3d05f2392209bc1371c8606bc0ad45158c32019c03280250032145470f932c9c934a2c724837322ed440e035806900ce38847968f35026e145626585149fbf24c44fb82e98032019c03280250ab207ac3db812f0bce1ea40358069004e04ec7ef8e211a0618d411f824308ba385417483d51c670a5411048bd917a025c40681949c3f07ac09749c78aca3d1a4e1c9c3138e381c4a14cff9a3234040ac815519fa08f467f430180d2019c1808e329c2701a40338e13047e387a874c2f304953ffe0848ffea15704ac2cd50098b4611f228ac10d0c0e228442e91cd07de14542994fff8b4605927fcce0712753a5603480651d291b4e2b486d29fef02bc39682a29fe743a4aaa4fe18e3a561a7efc06b00ce38f472085491c853f0e0d781da9df30b7ca064e4980d601a40338e489db71ddc3ca4ed5804a0064a20812e9c9354b47244ecf8bce3be2323c5e70c8d3ace2ca806e9d3301a403294188cbb3a6c3a992828cb7196c32e4e95847a3a4e1248d4a9d031d5c41a8e7d84da0d22104c75906820822737c7670ed2262272ec34b069a2b1272dd04d0e25104e2098d951fbe3fca72bc7550ea21d5c36893e12ba9385e3888717058e0822598c0d706d5104e70b84131b192b1e598834f158d393e1e895c48f231bcc1ea85930f221e8c3d292b69c131d343a7859324f9381e2ed95d29c0b19940fc86929bdb3f147d584cb1f563afc7dd8e45297e35c26e9c5731f811ba637486e70dd63112374c6e9189536ee26184cf09923ffa53ec3e507c21ca49b3400f801e01f2414d1e52b311b062dd82908d7702140458dba8d5f16dc26d946e852329f41a190d28263023c815890f1dcd027e7598dd3030a3a02007c2f32a52012c83280c326461dec07e80db018a02f489a807721e620a488c809f0262003c20381f900da019436086bb0de21bbc35786b522020bc418d890f0616563480883a307160a446d5c8250c910a4613886b50d5e1a6c30796550e220a446d596631ed238147fb8ded1fc138160dc8fc31f4e0ab467b46c18096419407e8829001e1b0422d4829809607e4007952920ca030c99182f121e6373c88080c5017a44d403b8e050ef601943338829121e5634a1a920c9c0b012ca94906501864c8c22c82f10ef6199c3ac853b137a166a6cec6011b3937b68cc885b10ba1f6c43a92312a3237b26f5c4cd07e5373e39189589b831d743af8ca09b6f12f424284eb227a02726d5c089010a022c6e742e985d23da267bc063099a440a575c5f515d618747034aeb9cba187c704490f8eb220d62938525006d027e6e09529009641940619323013e1bc44de46bf87464ba20a3c6e718f9027e179809e823f243c72781471b55027ea94804b20ca030c991877b0d3603f406d80c5018202f403b90f322fa003c20381f900ca1afc08f90930d761bbc35786b5220209c416e831b02220c2c01b90110716483429283a303065994971829f0f46369c30b89db013d047ea9482dd2a52012c83280c326461dec05e80650636047c0888d46823f012c832952901864c8c3bd80fd018a030405e917d001e07e40328759023e4044ac683f90a4a0e8c22d86cb25c6434c412859b23a6450235fd5290096419406193230ef603f405e807722fa003c0fc8065106a1ad436386bf08b60b743629011287e04bc855859a906b1b04a94804b20ca030c991877b0d3603f406d807722fa003c20380652d42440413882dd106a0e2c33492e9241a1b2c29083a30306399c0d290930bd6369c04fc09f121e393c0a3c48d1cb5027e04f8cf71cba051c5754cf799ee29d2575c7dd0fc6217443c83f109d6395c3108e04906b54a4025906501864c8c3bd80bd03f2199cac646c1aa52012c83280c326461dec05e81f90d820fe4ac644b38e5a3d3a007d52908a2003c16e95290096419406193230ef6286c0329641062b199ca1f430f95d62be45768e511b6d0ba67b3854d1c5d051e25f84c3097a3fb20a0c4c309e1003e22784392086051c18783150282003c8028ff30a9a044474a80771be206140908a3282830554a3e400f862a04440838147061e06aca9482f7089e10e420381410fea204c0078ff91d261884aab80771bd5003e08381ab05ee05043fc886301da045408882e903f212fc41a869b07e60fc42a6800f09661b1480490f3055a3e0a41ad3291cfa51d218ad52900960c5483244b3835612fc259883502123a6218ac1f900ca02f40618e6f2d5d0c3ea9480651d9e4584087830f062a02f4b204ecf85e63912737c77b2645370608791350295051e21c91191d9e410c76a84bf089e3b6402581f900ca43cca94906500ee3acc17b80bd0186036c6e09323010a1decb57810705d2043c08881151c1a39bc362854d03623b6c1568146ad5f0bc497556778de659dab56c6510386191ab55c6612cd7)) (q (ReplayFast.packedGroup 6 0x4aec3469055126227dc014855d218e0ba44cd449980521ed44d487a70bce3b52241c38d07750c062b8966083e71444939419d843a1cac49441878e5240b209bc5f50a39047e38e94aa8217009400c812f01a31edc88540b3890212346f74029802200a44df406b8bea56aa014c137141e00a42e4810b01a215a43b38da911b6238c44c88af016601ac2f685ef0bc2246448489230bee496480792a1213e061c241902080d702cc068810b026e283c6d488db10fa1d9c2b480290b9201ac032891d0b36270c7a340b381a2042c09b8a0f016636a447187fb11b621f42b48029023e06742cd81f3131a260c2f28ff883e7019c09d8e4109660c020ceca0f0bde17844a7898d03aa04ec0ad411f9b52238c45788d9110e15a42fb8519219a429cb2e893b0bde260a068c10b016600a409b8a0f01a203340338937134215ac09d811f1412183c2fb8e630a82166a08fc5e10bca18aa085c9fd016600a42e48137141e009400c810b023e24842c18e5322da236c471835310fa22bc312819d0bc21794097419d83a2283c2c1819d0bde150428a8910833b009400c812f033a39640f996751306406c4d341f3931a406c4d5411f826e283c0f9811f298d07ce09b8029019a02fc0f785e52991047e09b8a0f0b06042c05980291312532428a85e10b35042e01481370b92283c06880cd00ce019430a89210b06394c47188af02165324967932c8217033405f806700ca17842f2859b03de1562059c137141e01a40338323062e0d4c05989fd1242160c97d916c8167033409b80d10646019c0348615062e0d4c0148a0f017e01940858937016617ec2f781ef2659042e033832300d20c5c1a981371dc6283a059c9eb13ae27f2014c137005207cc06880cd017e019c032812b03de185449892fb265900a60f9849905e61f1c09b80cd017e042c226845313ea15741918a0f01a2033c06680bf00d2019401280190c2a18f40148d5d025602cc0bc8d3b05b2256a014c0cd01a2185450780bf00ce00a400c94c908fa27b449881d50256253449d8943016604ec08f463d819a034430a8323141e4284a6489ed0e4a1ea425c83710c7a24dc49089231cde1e0c48a85190b960b7c942463d819a075409591fd1cb218f24adcd19126207544ad410b817e04dc06681f305e604ac0f78499141e0344067806900ce019430a89dd0892142495896392992042c68c8e9926d6343471a8e2893bb0c8c03389dd2986531c575813b0a2a160c4fe49dd80d201944f689dd1e2e366411f8f5293db01a40328ea31a5208fc75749dd80d6019c3108e5f26d63fc24ecc34f227112660f9813709311f1e0f981370dae1266034806521d2276403580650032009c1bc92030932117c1ea8e33141e0344066806900ca18543e349d981a202fc035806508c2118c1e7850883e707cc31549c38752117427294c7213d26a606780bf13521ea24dac0cd23fe41f4969838493534ce41c4449981a2033c05f8453088e3df424c82d924761422488c93b03aa24424b0c7f71db9245648a901b122124fe80f96088c7b258449d901b127d07ce31e89b503e604dc50780d1019a27742cd861513525324ad694c293533a641bc8fbe8c7b07cc0e88137141e270c4d489eb0aee283c06880cd0b3618544fe863d0bf60de474c49a9826e283c0f981d1136a270c3b78f3f0b0623644718887115e4a8c2cd89d9299226a44f649d980d201940b88ef928ee0dcc69b49c38ede24dc48e94c7271126d60f981d1026e283c4da89c3123a531c3b19388938726d409b8a0f00d2019c2c189c3134e27648b6901b06a652dc4c149d9938604dc50785fb13a9270e09b8a0f136a07cc0e889c30ec64e24a6185f500d2019c1918d7d246a274e2e094c8938704dc50789b503e607443b49389026e4bea4dac1f303a204dc507893713d626d42bb85d313860c8c4d0876f06ae4b142fd89fc938704dc31ec9eb141e24dc2bb80d1019a166c30a89fd0bf63efa01ec03d2a911456259851483e707cc09b859b0c7926be3d582fc93471c9c389481d86e21ea231ec137141e0344066806513ba185431e82f3103a145475684b326b2530c6cc481d926e2474b2e89208c7b019c0328559103907ce09b8a0f00d2019c0328323062e0d4c85585591242275c48e4137826e0c8c3db81f31b02576a0f9c7b7019e02fc03480650032009c16c8d59026a08840f987a8826f04dc4cd41f38f6e01ac034806528a60e24346863b0c7a117209ac06900ca00640138d5928a61a2c110410b80d601a4032813502163c8a09bc9310f6e07cc2fa81370aba163c31886290f52268c51149a98276155c28c851113b1268e80988db10fa033c05f916d20360d4c1c382d9051a1cb492d89a3134e26a4b2b89ae826f04dc4fb451580d2019c03282f31a32340474a8cfc8967019c032837906da3ab417993591a160be46ba4137826e01a40338065027614542b88a2283e704dc3db806b00ce019425995ab138627f409d862b0bce192c1bc830103e634342a48d0683e701a403382f303e6384c2a482431c510c0603380650602342a4e1c06900ce01944fb8571027614566858e2705e64d62259c137144627dc2c78025003204ec259851508a61e4c097451580d601a403380651c56380411f82f31c3912ce06780bf00d2019436b86e10dce287450b957f05b2) (q (ReplayFast.packedGroup 6 0x2bf27fcc51f0eb13fbe4a182e69fc352e447e4fdfa3de43f21b4c319063a0da48f9499b8042266a7eac6151f3307242e2431f8ef64e8ca4b8521072a4aea050c5e3063e16fc050883490070b9440183449efb134c9a44f41839e0362490c6e7124137be4a68def01b13cfe088817e9e470b941af927726c93c3e7878cb30ae22a92787c5830ad22a52490c77f1242556a775c3c3095d248665c892115562ca47758ccb0ba21464300901d11b622642d4815f02c24d9460c4f03825a049401b4eef8a223d02775c77b05ba4604b4786670eb13b561af83849d67177c328864b0c162532757c5710ac62a12490c77f2ab6248450d81eb0f6e1dec16e832329fa46041c283890242342c1af836702960c7411793f3121e0a4c0c0492192423352713c22f292d24864908cb90256597464f4d1d8baa174c62849219242286caae83231a3a41f26edc2ab29e5347602a877b05ca0d7c9b292d7063604440fd92571a1a243a622c8351a0d2d4e087831c95d317b49fc49c186ce0362491c5fb0ad2273a490c77f19aa556c333877b16520b748c087592d1e306465c8ddb1995145637485148deb04440974515a262238c45788db0dea248c6228e2f0eb62d4c4908c2f02562ba41a785150e4a2702490ce270ec624546148725205a30fc2e98d1d11364a7461e83a912413ab6239964c9d330d4c88d49899b36524475d913b1f0524de23d93348deb24dc574913111b61d6c71786f50a2a0994053872705be496caf3835306c2262463fd17508de4cba4e0c8c32abe175c61789c1187d145628a95c318511bd67178265174631143ce8e9924b61bd462483612246089c11c820d18fe3cda4e0c7b723b524de71789c1126d3a8e4e189f69d33099474c94de926f24dc1328e998e5e51ec92d493785be049c947816d126d0cd61a68357234217e40b0833511f93a560e090db03dd3a062ef92529cdf0d3c9bd4e5f86964dea61ac47b0e2130ce61985f90c0230d2729c0af0be20692717ce2f18951f1609d82db06ae1f148594e3b86ae407c41f8e3b217920e609d94dc8f8b20e43e288411c7717d471d95369c9304ec30087c49c77057c6ae4e3582c217449954e338f6e44a2717cba317c229c49468c369c53176483849218f3e42849e289210ea6135c74d4e278afa29c26a3c1eb1a66351cad5406b80d6362a491c92318891ce639b873901b1387e04b8fee9bb7058492c4c278f4e0a8a498cfab1bc23f147dd8e4500ca3e7a28ac5151262309a6ebc5a522e533d606687188f7b376c3de84850902375a3decf97091a376200cc0190f7a12042468cf49bb7376c7d784891f312e76611813b17391f866f0803b01ba1f82709c6e91f8138063a987572cf537be0f68650802300447404dd180223c0a098c0110261243e008890e906b004441a4d818022430a6bdc0112d1535d600894069aa700447ea4d4780224b4269fc0111a7d310e0088c429a5b00447754d298022374268cc01125ed34360088d469a17004493a46e580221b92683c0111ddd340600890fe99fb00449754cf1802253ea575c0112239288e00895c085cf00441734a1d80224ec250bc01124d9283e0088d2c94130044a9a49fd8022526a4fbc011277527d600894ac93e30044a8e49ed8022528a4f5c01129252776008946093ab0044a3949d380224eaa4e1c01123b126fe008931a936f0044a2a44ff802213fa4dac011286926ae00892d485db004417649a9802249ea4d3c0111aa526560088994934300448b8499b802248324c6c011261d262600892fc9307004492441e38022078a4b2c01122f1256e0089182929f004481e40d9802203624a6c011204d00de008803692870044808493b8022406249bc0cd24c524c638e8c2892531d9c2b1925492471c7c5a949218e4a11d42f193a92141247691785c29237130427549198e5a4afa3a0c5d907663f8439f8741123627c248ad37520b918ae2be862a912f173444b810c922317d493349098be2543a3e3c72d015e0a8231ec03127cd18ae9ba89648a3b17d43c945158e3a3112259c26527164cd224cc17d067e5482174c4e30c2905f6392847519361c5433391c882374a0c7888753023504d6008817124fe049c740411b8bc611d464d954f0b85042e00888352a0a00da067c759019b00448ce406f824e01ba05fd6852d0101be0088f0f24fe098441a4069879220f2033c33f02f901962a9924480530044093945e804f08bca0e40258236052a00ccd7b19e1004600c80cd00520044012832923a2505483e859123aa042c9699286804b00a403785f50a3a12cc0088019282a0bd483e85930eae475401292350342274a012c029002212cc3da89b50711004601483290022009c01289b6804f00a48e8802500520ba401385951d66532401487b52cb2248406780cd017e01a4033806526a6516c0f785e50f521c9c16c8134804f00a4b2c806926a63cca012c0290f6a033405f806700ca00640138025126212643ca906b0ab21d3c09581ef0bce4aec3468f1b0441126601280290b22164c28a4025804a283c01485fb00dd009601280191c3e126228ec0290a2b01bca628a0e85d30ba42ae802900de12cc50780cd017e019c03294c70ab215dc2b581ef02562752259c32900510ba601483290aba00a43da80250032423c3ca874f0ea21d3424c81eb025e) (ReplayFast.packedGroup 6 0x4c769f285d9175a317409d8a78a6372f4c2e98bbaa61f22cc64a52ff86ae594297ec3c51e054bee2a392f78a423c0a7b4c2451ed14baeb2e8c04a2fb45f4ada52e983d617ac08881a4a5c71b9c60c4b6395ee0d3c5b152db960a0d3c5b84b4b8f3e4ffa58fcb1f069e2e12570d2db15c20d3c5a552db86960d3455f52d596da0d3c5805031a0621d62969c10d19514b469688ae506962b0a968c34d069e2d3a51cca39069e292a967d40f28214b160928521129d30be2e68c2e8a6714cc29b52b985264b6a299c5330bb2144462f52b78f26111cad552b58dce32e2951c14f229206fc1c252a18a3218049eb5183977615f452c4ed594361b5c76a5011843e4c3276ace5707f226da632d1830bba319253fd5d319711f0e53f87c3190d39467a38b10989b2f4c2ba8bba861f394418785dd0ba231325a6c5cb15e12bd65a695dd15e90c3e3cf8e5120220c3a701ced51c054a2e5d685dd15a149fe1a68e34a4fb2c04ae98b0ca4f707543134ebd9d7a2c142eb8c989d7b174c2ed8b229d731d9c3b48bc29d6b1d9c3b48bc49c0731542ee8b049b7b3af475c8dbd1d6a3adc0328e02a0771b3c81d86cd1a6a508a87fd2ff21fd45e672c925b02d209ac06c51038ab245e286dc17521b6170c3ab948aa1b705d42e24a918db22a4274bd37718a2173c6464be997ee17645f44d899d2e440a655cd891955347668e90db18d949e6593834f1719440e8818b00969b57745814ac1a4f22b041a68b4ca4f30d3c1a58ae2a4ef2f442ba8bb8954357e45505275838e4ae25d3cba7175617645da4ba78baa174c5d3526d85ea049c4db4e978bb617645794a5183ca3a5a4fdc9fb14a1499e93382f495ff15f457f5269980215c453152679a9a580249dd3c7127549661b1925a8cff1d1433f43db87b6277292acb270bba31d2924c5dd270d45de8bb829ca4771cbcab643dd87ba0f3401b522f8e5a476a8ecd1d115ee173c58d51d18bba17446345199975e177456a4d87904a19326bcc3cd120f0b8478143f587ea241c6bc841f1b0d460e58b85cf15e531962e88c64a29f49a472b50ab967a0d3c56a4ed58bb6176457b4c978bbe587a612c10f1849321695791b498a70f2cae24c3d85420a7407a8ea6924350fc09749138dc2328a47cc5d511f2360a375c6630a42427234cc8350b7d14e639592528a5f314c63785d9192d0c7e18f8c990baa315218fc5d3279108d649086d7046a14bc2f3831f23a64ad41ea858f1ce21e8c29089e92232194428087ea863f08d4297892114361b5c32f872323ca0c7ca4c86990a720b9a18fc65f14361b5c39191e52966526418f822f23a114be11a89210a5e1bac38d87a30e521cac3708ca3197a2e4c63d891306960d3c60e8b2d064607ac76a46eb8a5e474c4908a1b0dae1d8c3708ca3197a321485a88db10fa381c596812713ba086409091988a5f248439189210dd61b5c9b3821f0432197c348877b25120b7450d890f075255fc3b1852f18aa2a246438b7119221c842b88601203a14642e78a0706964a145fd452f8ec6504c855927913ca14bc617c5d918d11bae3bd89210dae4d9c10c82dd1436197c10f890f0d220ea43758c2f187a30dc2e694baa27f0e1432589650ca142ae2b187c38afa2a5211ac9210dae1f0c8e991d9064648bc3e186e119b208d402590ab0efe32f42fd90650b3639a47df42fb8e56513a11ac7c323a6248436b82350aba42ac1ea82fb08ca118426982dd27c508d649082350f86474c494c3d523e523fe331913e8d2b45641c342058e9a1d543a98205021e052c06981cb230508d63e1923b046a1b8466c8ca306461d8c3708cbd0a2224a42fd853111fe1ec443d8353110e453c18b42358f8648bc0fc823501ae1a548e9877f0dae166cb2d46958d2a0bcc917523b8dc2328c2e98cd8a45f248490fc6d71d911a563e191d312421a541e8920d2c0e08d234ac7c323a624843bf86d70d2a07e411a80c301ae14249ed95c48d2b4e5434a8665046a483606180d70a11474e37586e118911f0e49086d723a61f0c8ecc3d523c91f0e49091d3202a286c90683d7078e0ea4944865f0ef61b5c173850f23b21b343978ec918864ee43e151d98ef6248432f91d3241a0f5c50d83c7045e50fc01b51d39242286c16e91d323b2086410f894325cd474e16e89210cbe1dec50d86d723a6086410f890f25ce483483f96a8a41b24848f9c6d723c9476632f877b14361b5c9df83dd079a4e947f751d38cbe1dec34993bf0e5251128e8c65f07ba3fba858d31d216214228ced2070c993a5e305864c8d3300741ee86990dae526450d86910ea61d346c04df39be63a5c0c28ed6994f4ca4653519994361b5c4ca8a170d21460e33282352c9145e69e98fbe97eb2fc42b48bf48f8749c44e788db0f8647ba8bbd35f053d45c6a7e8125129d1a6650d86d70d321a4c1ee8a16a27f1994781446d88da1852757ceaf2b3e320a642d13f190a15c4543513f8afa158c5494af58bb22bd289ec3b307d144a6007846098a7174c2ea8c5295432a842ba8a84937f0f144df511d8e3a5362885c03500420882881c5dd18a143fe9c68cc0a1d3357426d9020a1b7176464a50c3a6060c5a855c6e11de5147628e916ca0bb0b7419194fd27e60c6281ed4fd23020882813c2dd227d408628f85e12033587c08885c4a027486418e50118b9e)))) (q (q (ReplayFast.packedGroup 6 0x3efa851c0ff2941396e163826e945b0bcc5164ba3a3ca1c8c3308323238a41ccaef895f092e231c5d14a2d863a104c72d94990ac21564709819d0432198439191e521b20e241c087b724ea428c8e294e320e64ab4aef84dd1936125c9118a2ca1b30c743918661260e52148e282d920e6040c86bc8c714e1384e72d831d082615847094fa79bce4134b23866d20f5396e18e84130b39379e389871501260332209c32920d6261c4c789bd0e9a01542098599025e257c31d90991e3647946a644138f6a0ca49ec8fdb2832444c98387271cb50c76179831d0826167437f868b043a086446786fd1f4e15846f3871320ab09bc851968d2935379e35a8d3688270c747d383290f6a0e0c0e08413218e1e543a787510e9a1ddc889836b20aa46bc162868b0e25104e3da831d1f4e0ca41c18de70d16104a6f3c3290b3218ec78d8de69f4f0de407f930706fe3e9c37f86f90eee526486b87949f4f08747d350d786fe0dcc07f85990f1218ec81387a91e36435c39191e30df2199c98f90730e313e9e8f194e2863b0c747ed86fd119e3e9c1798fdb0ac216741c090d91a6d3f6e19487b507110c76983831d0dfe1bf4467821f29c61ac4490431d86521ed418e90c70f2a1d3c3a8874d2832087482a431d865252643da87891fb60c74a0c4fdb8f12087410d86f90cce24826bfcfe31fb610b46bf4efb86523ba6ae389869d2744ec97783869a733a4c9ad8d3904863bea749cf251d263ba2842c0571241363e0388d8e99db0ff46769086a09341248424df38ea2499a516d3d3118e37cc516520fa7421b0c90754c9848e3cb47548e211e6a3cc42a99240a1c3037c8704225891a089213bcee11b9a09dc78f54c79f1e390c17c8f34a98b0ca48354fa786463e9a18ec32923020b7418e831b266e0884376946ca9871edca0c54bf869a4a828a0c7b706c64502a5bd0d721b20e0aa2acfe31b3651942108f6d2009508e1f08503072a231a9cad1810dea4d927e7c033004204ba76ccd9b1fc6519421090050a065a74a1191bd029e515476c93951cca3f3c80354ad884246f48024d178f6e19443258e9d2a76135468b8386a0630bbc8184a419a920d3c52054ab8d6e4d22a51c9ff14e1526e06180d303dd52668cd82dd289d525e16e90138ef60c641b382dd0ef6404a8abd15703dd524e35b920f20f64d22a44c6ff043a488474e80d7030e5a1aa3ece9d0c820e226f8d58f222645726f3c2f124cd104e2cc863b29c90fd61fa84129bcb3794210842d1bcd37966f884271bc924163518904a8f71edc1bc954128c313543255233a53648cc46352c3abca0b241c349c5864646ac4e2493b8ea61d3c49d522d9b363aee75d8f829d3b040c916464786461edc8e38e9d0c8e1df4a5e4d6b8efa41d2676c4df253531265588b2f197e2e545ef8c7d00e2025c09d8cec933332ec3008ccc92ff32fc3008cd08b0325fc4cc92c31ad515be2b785810ace2a5a2b7caa70ade32d261fc4a523b5247e06b891e97c3154c7d64ba3987e29c45d18c3722662f8248fc0c5210e247a4a0cc4914e22e8c4a08c36a7e346ac16f9461297935969f88d64a8eb0ca4a7e82dd0ef20d941b39323202551ce3aa83a6a8c319a43358f02a83f29cc61c919b283e2e927d3d38f0ef650fa615cfa71f352e7e5348b9f027630aaa2fc72d19dd367654b8cb503aa2c4a6b2cd9d196526664cc84091ac9444e06b91129663073c5989222a8ab137c1fe93950c1d513e17a944580aa418a939c3d50dde0bcc9df4fa79ada103c7d350c18a22430493953b18d1a4ec2a1ad19b13c2343aa11d087247d50762a19264a8330e24a448384a6a319549a8541199221744582540f8baa173c2ee8b14a80f501c2ee85cf1575501e55a85d116b54ffe594816119954fe62e885cf15e1330e59085d119854f9e0bb8348a61f158c48a430f8f360c3a459d30f1166173466053e181d201ca9edc21d1dee499417a83c707ae26da9ebc2eb04c24f261a495e71dcd314e629894f135143c62dd81c921e14f1e4ca83aea58b0f64b3c92c52af128ce51b856914654e8e1ea93a2a77726dc17a53b19af20bd29d5d0d92a56496a9d4c5d712d5277677b872b13b94e961a98bfb1df23242949d19b1cc9277609389dc91ff4a4c1ec88fe969b2d3457753a3824a04b469651ed9dee1caca4c94951e05294606e91ec924b177c52845158efe145209ac925026901be492806e8e8315d43a0414181de050297ac0dd25e934660168d18a39f03b48e7537781da4dda920c0e5248126a662989a890771edc41d40278cd6009a033c1c700cd38263798e08a72f0e64b5453958bc654ca629c66318a51aee04386ba9b831d6c6e04a09861a5862437c9c314110c9e193886ea04b178c81244958bba12529c7c2dd2c05003602f800ca37f0ab48df49f1a35627c28f6c04323d9227e0da889e99e7038c6794d19803e34629c6c0eb2c253dee0d78f7a9dfb06d477e4a1da75a28729c5c7272b794e1e2f19588a39f12fc8e75377835e55ca6bac96f1ae934b677b8d2c94474eb451149f7a75a27da9b5c9d324d94d9e02b91d4a6bf4d7c1a69690a6bf2b6c1a58ab69ff70d345594e018e9e38027f2c3a70e9e1b427e7c15327a5367e7f28ffb081e367a7e5cfcf1aee103c7e55359a72e4e3a9a9d6551f814ce683f932f80ae0f9a995d2fd1ce1) (q (ReplayFast.packedGroup 6 0x8161658205025a0bd417087550ea21d5ca7e907d024a0f34764849f13aa14fc70b87a31db23c1a29fc5430a8a04b417a82e10e4e4af437189b91745127e102907d29fa0f3477d8ec91c5e1ba417a87570596127c95d857e893f0814a7e849f004641f41e68efb1c5e0bd417087550ea21d5c2cf895f0f6e51f476c83f520e614fc985840328e21c6229fc7b70d9a50640f281ed0e71127e102907d29fa0f3477d8ec91c5e1ba41658727257a24942bf43cd85960f3437f896f276250121e6c2cb05ea0b843aa87510eae41f4a7e87b5282a3b642c885430a82501478d92bf0df2008c78183cd20e61acc38c826f1bfa526c9ec43cd8eaa1d5c1d38703263d081616583cd0a7e0814351802319ea160402c854328061ba46a6910b044236144af87251a36033438b8829017e29ac308849e8d470b2c29f82050b020164614449f893e366a2c0c54320d5081629f82cb079a466c8f285810dd21ac40118d4d221608144af87b7296e04b47818d011b0a033441486a30dda4ac44678e2f212e496477348cf87ea3a74a2946ed8a7635aa351c7b70bce4794374893b0a8e51f41fa8b9d0d4108168f2910b0b3e02fc10292b11b36199c535812d0d46361441446b18e4e4af449280bf1f81160629f91e505960f348cd87b52816261c835898f2b2e52dc281874d025a150478d8d85221620a41fa89408a7f0f3416585810d1a1bfc37c8a2d0dda14fc78d458185960f348cd86b10046160437f88cf0dfa35d4391821908263c0c1d384730eee4af437f86fd08261c8c467859f017e140c4ff8a7114d215623bbd52b279a538a2c0c2cb079a1ac437686f90f6a1c8c95f85e7123e100cacb8503296e466c2c089408ddb1ed4a5b86670eee28b437693f10b22442c48f915d28323a541c180ff23c51ac61658727043a1bfc37c92bf0a8228b21e6c2cb23023b6c7e686b10a8630a4709896f079a45c2709d1810dd24fcca0182211b0a525c4af87251a3619bca108a6b0e2e18444634c298596150c0928727043a085495e86e9137233c405f85032ab20f8c6cd80cd072a127c99a902114d51ac61658edb1f9a46048f286e91fa6442c9f9949708023fbc4af87b71c2602dca3e83f50d6230a27f7c59f04093f4e16e918105961c9c10a92bd124a081433395d913363fba7e6c2dd0dfe1bf46ba92e69db70b7486387790a8214ec3ac90751e36198481e4ed9ab06563c1c1431d863a350a676cced0ca1008e8d580229c271edc95d874f0a421d4c95885e705e20494096958b1f9a07e41b3907b0c2e55840c38220973b1ac45ce8e449be314546254d7b85b2514a680d10f22411bae99f86e91afe366c21090048db718344ff90d88adf01641f142058db604b41788219040a1bac2b74205840a42743a789432b160324991456fab9a3c0a05fc56f017d33d610c8c2b879a3c0a371c2f505c253f483e86e31e0630aca0a86fd033a1b6c71794210792140c4634c2ba83a167c37c8efa97471d5ca7e94150a8e1bfcaac914e94e7526c1c046dba98a1b6c9588a6b0ade5152535c0bf186618348034925924a167a273c4e714f526e62a289b8945b1ed476d49b98792472c781457f9db215be2bf856e931317b425b49258a824afa0abcf3302ae3882319c633185520a683993a10e311a8628a8a728d3b1a7434f86a11f591a76796869d1e711ac67dd8f9f091a37821bac50709ae34040658cf485972784165430b9bce02446c280cd18a6520a165c2cb29fa4cdc185859d0ac20dd476484158dd226221bac30b0dfe0b2ca028375082a233c37e85610b3a421424ec6b91a711056165830b0dfe50149b3872324061274a54437586160b2c37f9405119e1bf479e86b121090c2e165933729fa0ca43da94151df60bd483e93670f1216643ab875523aa501400d80210df20dd431d81ed03ca3c6c39c830b1be241cc1c194810e310c2e3da931f061644ec1c1437585963bec1949367280a1be48ea804f004250542cc895f05ea1d543ab878920fa1ed4a7e93d91fb60afc6f886b32c361cdc1b5892508fa16043de8c28863b3cb420a8f3085970b2c1ba831d05e626e42ce939527560b7c02a812f022239641a48373105252a44af8a2c86eb0bcc165831d137215842ce939527560b7c8d5949900aa4cdc0978559022239641a495b9105234dc33087231af652a41ba92e10f521df424e964302061adc86b49b985be0ca43da93d100aa04bc4af8111295220a41a446b7a41e4c2a342d6470e250c76179831c882741cc3598f3c863b0c7434586850d1a087c10e82cb08261bf4a4c859d0ac24e5409789212756044435b8e59137229a68518d36937315842ce86d70ab234dca448fd313fe17245398a6b2a2e29a2209c2cb063a1a2c342868d043e087410c86ed194e104c1359499272a04bc490803302221e242008e5906c626e482489ff128128b65418d3693733f6c2ac92212945104e92d94e306c2591a18ec6ff0df2199c3bb805512410b2e18e8413145a167470982cb043208743308723174609bc163949b0e22257c4dc42cb863a104c7098561145a0de4191859d0dd238bc6cd8f8304863d54766952b1dca199c165949b0e32257c83983df28c9384e18e8413145a16742b08e13033a08643308723214641548f287230cc24714a7190732bbe137423a849712be41b446390d99866) (ReplayFast.packedGroup 6 0x3eda038c03d0032081437f868d05ea1d4402b812b07c20e6484c93bd13aa53f40a6907d0d061a242ac81a11d62481c17d8e16807b006410286ff0256158401e80190d1217c4346920306461ddc69c403d840a1bfc34480190256158434686fd213201c4100801906460534a1687a90bca060c0d08c330c1a00f478b407180321bfc09582050ac21a3437e807104030dec09382ef093a4822038c0190dfe04ac2b082050d121ea42f28323285a140c9de86fd0d1a0bbc9cb81a10d563a4c24f85e50c1a01c41008d8e840b081418491e486eb1994331802886130064102837507ba53f48c082dd0646087410c868b02421bf4a4b949313fe10a41bb93030296456418443778ef60c8c8138377082510a6191801925b21ea41b392190342104e2ac8a7087bb00640958375107615cc102841324ca008c9b584290f460f74afb856d20e61b6a214c019040a16841eec3dd003204ac1ba883b1842104c8cd85730dae3e6c720941f1f6e29c45cf8ba10f02156446d8eb110fa3774ae9848d1845104e4f9820508261c8c3d4403d8c1a30cc6cc8e63007a3b5a209c7a726e10f7610286fd06ea104c4ff4375840a00641ba81eb0bd61edc6a395ab064613540c389912a76141c07b81a52b5617ac0f5861702e2345a1bac0190a0617c410287290f524dc400c85030be2573cb4e936b06ea1bf2126c19f096d081637f8019025609343db8573040a0064095824d0f6e15cc37f87a30f4a0f74a3284e508520c8c3748dd2885315cc28a86a1187231045d28c310a22174c2fd88a887bb140c83984d3096e029428543758f4a1e8c2398d15096e029439c42cb89a6142a140c32327e6525a126c24d20720062126c0190256158412681eb2b5620ec26a85070dfe1ba40818d9b1abe3aea126c0190256158428186ff040b08146258515046a0c8c7e042059afe081420f84211b3508166c88427200908061b68c1280332784102832906460064100824d043237c2126c24d06ea0804165820506460064018814d0652150c76486e90d4214545d28c3902763874a1a9293049205641ee424d86ea0064170820506520b2c37f86fd04321a24341853d0a8a150c14080bf049a1d621bac201003208141ba82f3040a0c8c018814d006a007c4e283291a7e1ba471786a10a2a2e946238c3902763874a1a8249042238dc5aa836d14464f5a1bac20500320ca437f8219280909ce1a790708403081417982cb040a006419482010a8a150c1398375085246cc37484a5205a480c05f922c885309cc764437584e60b2c10280190402150c2a2853d05c20ca491988c7017e508436483750dd252421bac01905c2080416580350a8609cc46394210a7a1b241fe80c501ae525416c824a84e70b2c10280190402150c2a2853d06521bfc37e8689050202fc139428186521bfc344925284e70b84018801f138a269c126d2030939080600c80350062007c10289c506520b2c3518d3f0dd2080412680bf120a179c8de87b719da231a126cfe328ca52b46cd4201840a0ca42cf895f0d4608141948019003e27140188d3f0dd200d42cf87b70646080420085810c8218b4a9d8d9f25860db415e8aeb049a2502100c6a3040a0ca400c801f138a00c469f86e905961b8c2cf87b70a760c8c0a682e103e20a04100822d0d920fd4aba8edf0c8218b46cf969b0e4e54ec3748e9d06ea09cc1c380db06d60cac2148071149910a66ab8d8d1ac2132c12b428180320b84351866b006a1b8c105824b051a0aec16c8e9d018a0ff41fa4019840a00642bf82f305010f7670683791c6d0a061658205085227141948323024a05341ee82808aff0814179857e8c8f30645558bd9251a32e22bfc2cb040a27147818205003215fc191832905de1df483f457f859604b42bf82cb040a271497b8125003210a419189d5006e34341ca83c91cae231c281854528f6092ca9586c50e3115fe1658543003110a64e2832918561bfa00cc205138a0ca419182cb0afe04940a686b108520a0410282cb138a4bdc00c883d0e4a1b8a00cc6b1040a0ca416589c50afe049421486e90646006411b92f70dd6167c2c0953b1eda18b46cf864715d60db47e5824d8f560932323c2370495160610282cb05de0ca432383f4885304b469f4019859608144e28323065215fc092814d0d624efc140801925ee20f44af859e85031ba43508515174a30e409d8e1d286a092411f8e37227638aa00cc6b1040a0ca42bf93bf0596271497b8323024a0534375855d0b3e20a43db85e706f244ec1b69203025a0bbc7818d0d25ba1c9c38d93bf0dd2186474e88cf0c9a41cc35b85f518925a6400c8ec3049a250415c8925035a37940388281010a160487084c91e950a0673084211ca9006600c8de500e227ea00cc01919f234ac6ca8d3d16662b24140818d085125067848f3b047e35da49dc5dd1cdd249668782f91a9d1bae16585470f4e1baa414c2050596271497b86b1040a0ca42bf93bf05960c8c17786eb0f461e9c2a388291d26092a467cfe50e061b3a414c59f0c820fd4364824a8ddb0d5c16d8e488dd7081419482cb0dc64aec05f85030dd51b8e10283290596167c2a092528d6315fc351c2050652501437f458193f60be43e5457f85e6081229fcd8705b108164f0820489cf4d941af8e7f062d127e30683cd27a6400a1e6c4e71549))) (q (ReplayFast.packedGroup 6 0x173e6358b1d0b9e2be2635c5dd0ba231aa703c6ef2afd37c69a192fd256136366c692689bcf30541a68b22980330041a68b0a9bcb3ad453d8a89122a2aaa6e9c2110d4536865e38ad712e6296a6bfc2371d9a5602519ca330b0635fa6cfc94d0ca132869a28ca09b371c7462a4d998ea61c426cacbbb122a2eba6c8c71d175d2fce5f98bff261e2f926c7c2f5042a3c0a6c6c5830ad2297a6c3d145180935fe2b88b0a912f2b847578c77193e332c5c78b291832025c44b4d79aa4e116a6bac96f1af250126b5cb7d012e31826b0c71f0e423172687d3a9140e175455a4cd799ae333460d81611655291e68785830ad2291a687ca490ae22dda520ca41145130ae7aa8f19292208f48958f82937704940968c2b13761a1c0668d0e9a7b3a9470e81531a79355e1d98c6096b72d6c48a8b689a9f15846a78211021a2dc24fdd11913f64192680cd011729353e6568c911c0e2c6a69fcc7118d2403c62f4d3b97b22aac09d8cb8912f058444b4caf84ca4f2254fccaf02762a7a0f3c5f1106a11c49239437288e066c90e81e69a5718fc34b4a819502596a414c829006d345e7588edf0ca1343e384820a98a304940968c5096ab0b7c8d58b5499af335c9cd8ccc8af315e42a24d018e4231f267cc2df251e066c69d4a71a716013c69d43cd879a29c231fd07f0c7d33d6027812e99db166c9a94829906a20a2380c0cd0e0200da61acde70122033461a8036992f574c9694c85824a04b401b907f25f51a1e3438f0298c7034c9db4c51a6862e72625c73f0d451a9e32a86a69893138c6404c47ac9612ba620d4110bb6173458d4c219842176c2e88b689873144c6414c3388264d8c4614c3193fe1c7c2ba8b7097eb306438f8b4e8ac72fd42b1857518011d963b2876924ed30ae28f85e10256406252ec78514b930a65db85d91759308e5f685d917f5308655b85cd1575304e60a85d317f52e969f693f48d4346ac0968f030e4a1a825d1cf0f140d2e863e28b12939f54942fe89ce913f042444f4b9f8e3a1c7c5ae4b9d819a3fe25aac125025a2b0e97b80ce950f0f3ca85465d8bea1cbc32e4a6b87664b2c9934a698f8615e209ac5f502690f761ee8b9493ff1c7c5c449fb8a0219424f9c12d0d6d1606337858093733d649aa49a98e3e2b0a2c0c0cd0b0202446f349a7906a17024c8c641190925060b885e50a4a11ec2e249058eae51ca37cc6f919c1233e33687019b4215fa2c0c0cd0e161c040648580918f19a47f246e38dc61c7438f8b56905311ec1d34789873a0fdc64046f98e3a31f2375d5bb05391b8e5b6872118a1167e019859e8db71c948f38e5b0e211b2639290608d8b1c7cafe45339c9a14cc54446b792864caa058c0c301611ac653d871d15551aae2eb8c628d471d7483b46a187923ab48ed468ba5be45241a2468788f64082331cb95069e2cba2dcd3071f4d168613786848b3f11ec64b459dad2647240854591a1860e022c0c66d1bce41ec39d457f88e6479a2b9d46b0b8115b61fc907f22521b422b0cc9f021a332a2a2cc7d19c2338c9a88ca48a7f2c0c1a78b6e893f2a4c4eb8a86893b05a41f244298f4a0dfc0d244159ae23afc0a98e44882759fc5c7872118ed0f961b18e5887b70f6c52643e18e361a121eec71f19c10f6e38f8aaa813f027c6c98f7487973dfc7a8823d1e290e669368377842a00a2185c5f91a5d0c2672e936915cd0c165958ccd183649fc5ed42fb9c7e3e2c17c8f308567599c9689260850f150ca54420582a638aa100c34f03ef025c14340bf83ee0aca038ce11190100f6a7e907d06d500be4f08019007a242400c803d0f6a0ca4017807103d617ac0689287057e049c10080bf043a4ae4a3e81a50c9a193c1829475040a506205fc12729fa02fa100c019007a0ca403880d11a6600bc090812705f653f416e89bd2572080468686f885f70064093803d005e01c4194928701a20afc2f581eb0f6a02fc95c81a5038e1ea414a836b040b05c4a3e853e840316443da878901a217ac0f581a50f521d6414a947d221619342dc8528817f0ca494380d103d641f4a2092dd229a46d2038c019005e04ac2cc403d803200bc095859c805f006401783290f6a41aca0a90c51a8e466c0958a83007a1a2c95f85e503421834881403d805e0ca451686f920d500be00c820500e217c417d8d47005e0f2cae7936a805f006410282fb0256351c05f820100b20f940178033073200f46839696807b0c2c102820100b2006417d812b07ca0e5c1ca83991a8e02fc01e86a1118e5a74184430b8402081400c807105f604ac6a380bf233601641f28397072a0e6401e8559032e491c1858e2f2b7e40e2185c60d1aca5272184d21d293a50dc9e942fb85e6080600c80710be200f417d8d4702420804ae789a885f70064102803d00e22714100872907b5080600c812b0ac2081401e8d1929fa1052038c03d040a0064038812b21324ef410080590d0e087434783e1252e50b4017942305f60c24683830b0826052c8ac9506861700640f081a129ca329c9db430985f600641028071025600f410080590d1e50b4a119099277a33c410e814d0616471453882c70ab24c140d0819729ca396217dc2f304030064102803d1d9201c609583de807b081400c803d1a8e01c42f886ff0d1a0f2cae7926c80e300f400c8d470a0602fc0388a71079a) (q (ReplayFast.packedGroup 6 0x5341cd96550b3618fc9dc860d112e2c1c3c086f711b63994803887d13de4f949e989e5138e32a231fc77f07ae1df457c839b2caa0ea43b18b6f2ab6104c3c08b9d13de236a1cdc84707be4adc4cc8825265e26ec1cd81c921a60b7c31f499996de26641779338960f2cac93849ef960e27bc2974b9d8efe556c2098d1d1de238ac1a58b8e96df25049974b2b91b621f437386e1193a27946644b07916e4a749b0868104222dba57cc3d71f9e4cba563c6e30afa1b16aff86c52bf52ab64128e308d33275434c4a9f81c636da545c60908f2493a534d4610ca1296e39794d494831c846344a3d8e4241c2190c22f064127a62c78d9e856b1d4c15a49b9a5ae4d9499489b893bb1a5c2288692875f0ebc226957c937707ac2f589cc9373495c18b418183d60602115c22b0d0926660f594c292d72eec7148bae923b2dc44f28b828f8b0d5c8d04777818244da3b0c34f16b91cf623a8e9b0bc64cd464084e301aa24721f4c4751d363204b0884d718f10f5e3bf80711dee0fa409589dd06ea0ebc017844d089220ecb2a807107d2277477b8375075e00bc9ed8e07089a114439583d70bca480c74943d787d204ac3bf80711dee0dd41d794fd005e381c9ed812105de0f5a1f4c3e928091a0e1a2947707ca0d4c4a6941b1b150fa6038802f27460f44a7e877f07d1173ead584530f25099e1338ea280e301c401787232ce101c6a0294fd0b9e04ac3e1807087af1df431f40718b9e25bc01783c726d60f5c0908a1707a23b24391877711e6114469c916b06f64aa403845cfa9fa1dfc2e79405005e0f441f445cf8b9e41f416f896f0efe487c092812d005e285c1ea92730d2e1e8c3d3877d297a3fe464293c904ce1a0c1a9836306de367c6b28d8a8d07398472c45cf92de1dfc00c8305805e0f44a0240b78e3a1c7c599401983e602dc2e78019061237045c88b0711da220c34187550eae0c246e08b91160e23b444187a1108a1f24a0b830512d636841ab8333223e40dc99d825502be17d439785c10f4e1c4a341cae717fa301c4b98a668b9f02dc0f9801905c21d5c017932b17220c242e7875d155a2f6c65d8c1b0f8a335a2e7d38511aa23b445785cf060a38ec4dd8bc714b60acc5ea45cf95ce299c6038c17056715ac9ce41f3816e07cc39e420591ca2cca0f9c1f3003202dc017875705c24cac3b1812d1daa1e0c15988d9203e0814563834d06962af4b0e8ab8840b104c3b1899883e7006405b82e1046e0bbc09686f71e0e425477a40b780321d44a028ec91aea1a0a00cc019040a173c00e80b7021e0fa40f945cf840a0fa439e4579a26a419c3f5912b018644da1f4d4051b8e3b24a5486ef0ef908160928019840a15e43b09585029a04bc00c81f38b9e2e446e08b0706121e843e4896b14d207cc1f48c6b197525ae5458c8925fe2ef200cd30d00311d862bc8205025e00bc808873d9c06104c96887c31de115e6ac2814d040a15e439e87610b9e2e44184896b270a26e24ddca3d17422b5a4dccbdf1c76235441cc75d19c11d861028579173a1cf43b0841312d60acc4cc879f158e0d341a582db06ae2ae455e8a33107229024ccd66717450ace2098d8d18321b9c159496b805e178428f87b712d653dc4dc94a692d743a46ae802f0bc204b43db86b70b1e182c4dd822d1bdd1cf676486ef003115e60a695850af225ac1848b91060a173e5cd8ae714ce306c6038b5117de04ec10880971b450c162e7830516562c7456b8b1315f21d741ab9300860b505c182875d11aa20dc39e8bc725422f3239ec2db06ae38d454f82fe860b0c145ed8ccd13321cf41ab8161108525ae2bc92d1082647643b191390dce191a2bcc205005e49cc17a4545a9c63cf413780d71c2114ce4b58b4e840b1df42a28b9d1a9e4ce40a6812f1f9e0124102955b0af108163b19337046e0bd401786f72ab627a42ae878111b621f4125837906da191c2998d3d040a36526a7c77d0a8a2e746e34d2ba5a244e25cec12d1739225e37194bb1ac259fc5bc45459a56225c2a2802e866b2c4c6038335178d225e017812d1a561df437b80cd019e52f429093971aed15160978fcf0092015c837877d0dee556c4f4855d0eb2194c2a2955b08261d8c3c0889711b622dc43e8d4f0cf534ae3be8d2b005e3a961ea94049d3b048416e8215005233f435f94389d2b091c7924e93853a4ca469c4e779712174c5b84d2b8e46198469549778ece25da25cc9ab09711a0e34190848d6b1ad4a814e63a232118a6e3c661210a50126bbcd7713d127864fd89e0948f25bc4a794049033291c9d742af90320aba6bbd065018a03f49f1845a924b12342408dc6840b3b0c10289251aed081611f82049cc33b9c76380c124dd397623780d88a2b0b7c9e443f5a09643b41fa845f0a2934ee66f8bd91a764fda72bc1210299395602892b89c933b44a894ba98f0e236c43e8915021a2ea25dacbb5122a2eaa60ecb4f18324d0460e4d4998aa1c845b8496b8e422fb23b2c76512d51dce3b982270dba4b2476847658eca44e252ac78514a92bfe715936324c235246f38af7160a1d045944583ac0a160c57f4e45982a2b948c88a649c6f1da416d933c9c5f31ec38e8cde9c5730545f68c190e822fea70bc227299e0cb473b4ac7958e0d2c7fd4e13a7461bf48f64e0d844e30326abcb3d0e422eba635cd571911) (ReplayFast.packedGroup 6 0x8fc35c8da4813f1d8c1eb878311b6238c457809f026a081453c8af305663172102c75b27aa2ca209ad38318da2c7c51e409f813e2e12067c02300d6011c09a8205019e084a008c12702e200442b94213863e44c446d82050ec6084c38f8211206a1d1c45b89171cbe44c446c8887106e40541eb80b31c99084e9b18e6f1609033e3b1871f042240d43a2913111b622dc48b88410766084c0c1824b05062e9c9dc85cd0ba6048453b813d019e2f9c6d9901b251a51a41ab8e37099e227a067c2df024e05c400880ce8507092c3b1871f206a1d14999424b8efe15f453a4213a6c6092a102cb710efe544c3b1891516ba2ccc2e9821283bb290c55a818185662d6209ac3d7193e01ac1eb8d1d2262236c43e83d714fd027e5258abf05662de2035c7b7008e1dfc035802f0256008c092858f00320b7c83e812d13e6343413694d30a2a28fc1168eb280d71d8c44b81350302084481a874700d6027c10281dd15122eec611928d190d077619581dc840b04d489888db013e1d8c44b8211206a1d1c72f81dd8f862a2489888d9110e20dc059cbbb190e42949d290b2813f1d8c89888db112e04d410890350e8e1d14011877f0032561404f8e6f0bba315204fc2df0d1644c446c88370c3228c44a38acb1292027c2ae8afb027642cc1808da312ee0d641ad80df03ba180c875409f9462027c2b88afa80d70f5c09a81810ec644c446d8897042240d43a38653116e245c011802f105e1edc1d980b303d617ac035879f0a5a395c1028de5024e15e469e942d0b9e17d46c590a906a61cbc71982cf22b245ac96e82830c2e069412a8ed2840b14b43cf913111b220dc1eb8de512d630bc62f93c11df101ae89888db116e245c1d98763042240d43a2887d1cbe01ac2ae853080d700bc035883b2b560d4c26a8501040a2fb2059d13111b622dc48b83b30ec6225c10890350e8a380c125409f85be1a2c83e809f01663a82125c87d1cde4d2c2984181a262225c01188d9110e0f5c0c08bb7150a092c1a8855d190642949468c8d17ee3a0477c8171024e0d4c4c8851c84974b546c490708303225c01183d70302092c74b85d918523a0453c857d06a2317498e928d0a222fa44bb812702e217d44c8879286a301ac1ab820e8497011c011913111b621f444b818107ae41c41a5820f0aba08dca8b8c02846f17ac83e92531a1640c464b874f02e25094384956e841f00bc035883b2b560d4c26a850118320816719849d10dd060689888db10fa0f5c6c49071069e49f209ad13111b621f43b1818116e208145998a430afa083c10985cd16b62d64946813b0a222d0409a897684271dd45ac420f94862ad44b98b58840b1d8c2bd891483030f5c5b68b5f0bb2545c5bc4047808e1dfc011812b003204ac16f877f0efa2d54628826d0a2902de1a78b2881670de451f952b1a71011e1eb877f2ab644c446d88b7008e0f5c3bf80b31542392477940b38ec6011c89888db116e02dc0598ca31da22dc2059c023005e101c05981832262236c1eb841313de0edc1d6831f2262236c9ba8181065621f429887650e8a145c81a8211041e25a44b387b906a1060645b81810a5e2d8472f8bea83033b441028b40816f0f5c64f83d7008e34743b18023005e101c059913111b621f42988749173a0f5c16f8cdf2262236441b88db10fa2f6411382fd06a650342b040b3a262236c1eb877f00324d8c99b82df046e1a2cac280b30b062a84737951281674d8c89888e3115e238445f88db116e0f5c05980b70dc61d944f7853f0caa4dfc7689123139e364c5228b3516ae25b4109820f03aa4fac1d58627202e1ccc2748132816f4d8c89888e3115e236441b88e1117e236c43e83d70a624dd429b87450e9202dc81a821116ba364c5218b3303022d8205bd36307ae1b145cf871f016e19dc6c98b6127d6089c6e18e0f03aa1ccca918cf30c4d02ce0598c950dc62c0496a93a881674d8c89888db10fa14c4a8b85370e8a1d241c880b30eca2c7c51c92792262238c45789cf11b220dc47088bf11b61d6c12595b712ae255456893eb044e1ccc35482fd07de1eac431850d2ac6427a125d13111b220dc47088bf157e060459d40b3a262238c45788d9106e238445f86c501662bcc63a8bad18da060611393eb135e4642059c72109162afc93d8b84808f008c017839b07ae44c446d88b7008e157456380b3107656ac035850109f20d4c4dd8e33039221bc8c18357183902ce2ae8023005e0f5c3bf8019266e41f411b86f7013e092c232915922d61404437409f85be00bc3f5804901861bd434140478f6e008c017839b07ae1dfc04f81eb0dee011c15e915922d602cca1683cb024e15e4177812125ba03340c0877d27c6243c22f820b057625321e5c02f05be21bc895850108be1df49f140b3a0fa5062023c5eb03d61edc71980d1108e0d4c164804700d645b497481a52bca17d4093857905de0cfc8a0409f912e008c017839b07ae1dfc00c933705be08dc3458fcf0dee1df469d809f225645648b5840510de140422f409fad3230ac7e795852262236c45b87b70c320f5c12595e50fd6563488c913500920f2c06180db0ca60e1c37a867920660d4c3c5821122da408c387809f099e5a6c35d80b3055a1e3244bc3d70825211e71982c9049518fe04780930b850e6e3b183d70efe0ea4423877d15f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x496c92c835322ea362c88d84cf0f46247c4f880db21560bf417f82b7026617ec0ae834f162104ce099834f1492313c5bb413392a604cc51b404b87520044885936d0efe492437b907115820b7c2b985151b0a012c1fa8cab0c1a37d424490008ae71df47fc4561a262236c3ad92db1865155e5908ad316321f1457144878dce00bc24380110eb6155c10a821b0ac215cc2c786b71be246ac4c089c9128a49fc4d24573890e004410685610aae1d8c81a91310ca6236c3b187b70eb61c9c3d48e810b9201ac2b9950117ca29745f14573a262236480f8ac915de2b641ab90bd0c022bb22b0c557090e1c6c740876318d2033c62a878514f5155e00885570bce00bc2c78055044207fc8858023136e3614243820d0826448c3db913111b622dc34083a925620bcc4f093c9222e50640f281ed0e321ce463d4557890e2d8c008820d0826380c02344878dce0044106871d0aae1da43c188db116e1a041d4802f090e011c2b080cf0b1e01549588d850a2a4b422b0c011041a1c742ab87690f06236c45b8681090e011c1d98ce50ca64b6c3938e810ac201ae16f8265251e01acaf3803302f515862b0834d17f515865188adb251a2bea249cb03069a2fe2243c3a9005e1edc00885c90926121c3d4872726da442c701858f00aa27ec95882f3222e37622abc71d002208348cc80472156033c2ab455bab7214522abc71d041a44c446d88b70d020ecc5dd453fa59a4c4445a453588ce267a1d6c2eb075914be23382550e2d14b65e18ee3179d1476010806a8a370ecc29a4517acce41c2274c23520e1126633382e6891719543b943cb8dba58ea1dbc5e7294d0eb633794d28757503c5a642378e4608da1cdc5cb27f10e46336857e80d3148403443519c121e42098c75702610c063db919c85431db4b2940a1817a028214ec5651ddd0a6e076904e821718fc08542618932046a11bc0d72d55083e1a6937283bb1e9c14b8fdd034901ae99a96a708f9004603586e7002104dea458614816f574c62f401180d653f43b1801107ae02dc09b872f03ba04ac67c8e2b202a36cc5da8bbb0e822eba0eec137016e004439394fd07ae29c461e872f215217d489888db10821d8c12a870d03ba083c9278260826f02dc00882372d4653f41eb8cf902561c9c14d913111b2221c46d88990ec638ac80a829d1096119c09b8d3e853b1d8cb1e8ba9122a239463d429b8242049c61a423780221c9c61e83d7002202dcb5194fd14e244c446d884104aa02440ee823705071a1c130d13111b2407c46d875b2cce41c46f3824b2a022b543e28b1a8497303c2fc8e44846f44c446d884103ba1d8c1074213981230045cc90a514c5083e80a8afe816f004439394fd0ec6033ca178e8114e202dc39782051b66460c6ca42058ec6303c5fd81358f0a299205bc011285e02dc16b8ea7002253f41eb872724a61724a178a712262236c420875b0542095409a81dd03e72bdca808bec83bb1e746c883332cd904d600887272d4653f41eb80b72276494c2e4942f14e23a04067913111b2221c41b88db0ec61c748388fcf026a199c425904b21da545436a875105ea0de4324855d026f245409b418da262236c44c876317e2510c8068bf2826f37945dd8c91214a321a09ac3d7265e3cfc89d877f0dee04d489583f4826b22dc3888653264e2eec5fd8e17194502dea178a710e4e1edca7e9635053a097c75887771d4d027e37b845e80df1c9c13292632bce1ce4342406b80220f5c035809f19f201ba04fc3d7002229c4037c2350c8d01aea7e806b00de04ac1eb8b2919aa2aaca2e919080df01ac1eb8d1d2262236c43e809e80d70f5c63b87b700220f5c017806b00de179c095858f1a2e02dc59494ff1831033e39392bc816f00bc096907d235627cc01a93d704c2288c1b6829a80df00441eb80b70c8e34cc89888db10fa0f5c195820f0aba158416f806f026e503205bc3d72262236c43e8d89013f29fc64f406b8e3650b438d8e810f3a44c446d884107ae2f645388c1927fe447a023cc4b227100662ec83b327de2452008d4fd00321b9c1eb8019008e286c3bf86e900d6104c3b18011025607cc04f92cf270602dc503409f85be04ac33387b70bce163c4f9826d29a6145492c822d151637ba008c76307ae0064023806b0826027c68e8aa1140e0d2c1a792710ec60f5c2098d1d140e286c60c8cd5193e2ca416f8b4b093a332c2f28010813f1d8c50d83d7155631dc64f85d90afa281c938834b069e236c9718b2910fa08da035c6e7171d0066023806b019e008c0958125029a1dfc00c9585013e1d8c3ad913111b604d438f818d2b6e28cc0ee8a2f15da2b2410885fb027640d43a2897683bb56142ea913111b61d6c38f95b7116e084448b8b110bf63b8c84f8353091a249472c8f591b9106360ee8a771756316c578821102760c04737818d1b45077645b893b146e28cc5858acf0276084448b8da31c3a386c24691c31c3104d689888e3115e0494011877f025600640968d0d2b0a0b7c0a6813503ba05763bf88192262238c45788d9110e0cac01784070d361c742ea8d0f139e05745148ab315721f0409d85fb10c2155c2ad851b07e1057689888e3115e2dec1598a4c826b1dfc40c913111c61fec46c888716722d745cf8a4916ee2af409d90a5060217740ae8b7f20e23fe40c58da31b62) (ReplayFast.packedGroup 6 0xba438f87252262236480f88db113222dc768821120661d1466c83f5199d0606336866f005105f6102913111b6098433381810796397c1a5931b0ba605f21e5d2eb182906065dd8bfb06960602130c2050e3e44c446d88b70ce209847688c1d0b563362130d63d17f50816392913111c622bc47088bf11b621f4011804b0be200bc102849d04c2199c2ab82e90186029425c83a912390bfe1368e9884c3008c0258b7104c22ce45c389ff07950986017804b0ba6226c5c1826105d1081689888d9203e173c2ea82051672597459b420586ae406c10282ff231650222eacb492cba2d122e7cb6b166a2d0c80d83570bf208145b443cb8e4a17c489183cb041a1cbc83e81271a2a207409945cb8daa110436645ab8ba6397a2c1cbaf18e2317c77189232c3a0d4c39794b517d915fe392846f09ae57da2bec3f90f1115ee39685f124060bcc7fb45798f460e1a2abc7390aad15ce23789c28ac311d4a1245578e4a4bc4388826b1cb90ba62f884751d363c4486d82e882d71c9423a8e9b02d61ce4640416b8be211d40b585c288db1e1c19988da876b50ac4e1433398e24dd464c432d96d624545ae4133826627aa125c71f1ba5081686a865d0f9507ce959858f076904ce13689f680971b9c02540bf909e456a025d13111b622dc02580bf0f3a257c017813303e60cb41a6824b0ca61d54336866f0cf6083417a89c51e0632bc102424b866602fc196834d0096257c017813303e61c9489888d9203e236c44c824b0e960a0c23685f907ea464428c8a5e88db1c943a58283069a44c447188af17fe0acc530424b866602fc196834d0096257c017813303e625e4141824a866702fc196834d0096257c017813303e60ccc3aa8caf18290cce05f832d069a012c4af81330e4a11b43a5833288db257c4bc8333982a0a0e16f8282865b012c05f879d12be00bc09981f32262236c43e88b706660cb432987550cda19bc33d8b1b041a0bd44e28f032cea2c12196c333009602fc4af802f026607cc89888d9203e236c44c804b0e4a1d8c58d956d0bf21cbc3d8871124c6119c2d5832d15c90cce025895f164507ce23a85e31b6a046c05681f30ea640620f9cc9b03e6098c41a40ad815a0f4c4e54133809644c405f879f0666257c0118133069e0d342368b830bf24644526446d92be2dfc5a482df027e2dda099c79d00961c9489888d9203e236c44c88b7026611b43338b1b07ea1d1428c867b04222ae2236c79f0f3a236480f88db113221f445b88dd009611b4ab685f90e5e34542b087550cde3c0cb3a8557250a4d7a2b0d56d0e5e3454392877f07ea15842878907289104ce3cf9131157a0d2c56f82df02650cce011802f0096257c05f879f2262238c457877f08ea178c1da8579069e0d345c485731d361cbc4918b4521b60cca2b9c02f12be544c2b9457992be00bc1da913111c622bc59185791d361cbc4918b108af300bc4af877f0b0615ca2b0d56d0e5e0fd4388851308ce4d7c16f93808aaf1d14289867b04222ada236cabb1da22c621fad56d14b6267a199c5e30e4a0cca141c26524be5a9c05389c2817f0a0c01780bf0a2e012c75e83b588ea1c9428f83cf249e54840e4846c817f00bc141804b0e4a44c446d937b20e202fc1fa85570ac215e412591ab076915e689888d9106e407c3b1835705b606048d082fd0cce089c66745618ce226a45c185f923220f6a2abc7251712284c0be83b584ca4974053835318fe270a05fc04b076a158408d817d2262236c9bd85571b660d5c05f84cf1b15155e2ab8e9b0e5e248c602417d8af2305208dc26524ba05f408d4579830223943338cd88ac3012c89888e3115e2f4c2b0866f0ae615746f88c4c8ae709842ab45619d361cbc4918bc48aaf11d43a99386876b012c2f18db520e244c446d937b0ce20ed44ff85570aba4acc61845578bc611d483887252262238c45789cf017e2fd486d826106670fa464d81f31d3609b441a8c3b0e7109863a9866d0cde4f1413083d3143902fe89888d9106e236c42087631b660d5c19982db11ca02fc17e45178a2e172c2e88b228a2f33142eb8b1a890f121c2e585d11579121e5bf85d715750fd65e58ad517a617e48c88a58876b44c446d937b16790bfe5bf8b472c3a2dd2141c95f0095084e28f81f39d364a0c3979450830344c446d88411b660ccc397825525e1012e373804a80d701ac1a4847b02ee00da025c75d0ce2012c109913111b60604008820d0f3a1d8c81a88d9203e05743cf81f2842719c4008820d090e0bfc338804b090e44c447188af15ee31c435882b318bd0606373867100220834025848708261d8c81a87830e8a23644718887115e0ed41098283069e06045214283945e0a0c56443b5802208343388413090e0bfeb3380468507547c57642138ec22bc2025c6e70096121c17f8011041a1c7489888db11c622bc46c8887203e22643b18ce50ca60854891815d05061774a7f907113661a1c6c682131b0e303a141d13111b2407c0088215076a576414143b592f21a1c2ab42ff8e3a0044106913111b622dc34083b311b2407c3b18ce50096057458294ff17f5057639382df24be099474c4133962a04fc585404b890e1c7428b8011041a1c7489888db116e1a0424391230ec6339432b8659076a0ecc2b080551b0a0bcc329804b11b220dc80f874725a2)) (q (ReplayFast.packedGroup 6 0x27423f8543123910a60808ea9035e0c7e79a862d1cd1079e70293c282df21c46f440a3897e03a4275887510ba1f44b104071863e01c4051416b864615ea0aec47500b501c60389289005d01c603880a39d7a2e94051827102ba05ac2e4895300320c8c8ff91811b6a353438040719d7a2e940ae8c130b923af45d286832b9e1ca40b580a304e205bc66c86e111ca4c6c85485f5290e01c48c0821903ce253a0b7cba50d0605ac2e98913273e321a0b5c5cf063e242475e40a3974a3af40b5831f1cee02bc39685c908ea05bc4e5944d1b6a22cc26b92a90e16326c64080a304c60164622416b863e39dc75e85c90c2e11d4a268db51166135c05789cb02de1cb4954870b1936098c051805912ce0f0c01740a38e5a11d4b35944d015e3fdc051842912b605aa385c7550e9a19bc3858cfd0f8d22ce05789cb02de11d43968e9b2d461c543a987550e9a097ca90894519fa58d230bcebd063e39dc49d86171926006445947018e0207ec68d46178c2e39da4b4c3292cb200ba30bc31f0c2e2e924b3c83528b200da4abc2351b1505be0b785272a4125560e6921c92a7327c2e98cd4929320d417349458be251344ad85be9277251449d49478de600ba4a2c093017a032c699944d28720f44285493b8e5608741ba869707a200ba49bd48522ed1a8eaad86a2924b1c9c92f82650eaa1a1246bc2df20fa45f4345945306e61052371c5f911ae296c84d4325abc6468218dc3250ef200bcb2c86e30635141624b8505236654c4510491f9f8e2f84723491d8d1a0f7a48cc2f32bc9245e2dd9514922b13547a048cd83aa175c313464f9aaa193a45fca172b891b56408880102120594273c5a30c190d7e96b826d05ca0d7c36a84e6900706342df435f8ef60d7c19188028da7075436945d586be0c8c2ea489fa2b2468a273c32309cd225e397873e910f08741eb487f86ae533a190c7570e9e0c82423cd631e52091c7c8483b9b4e0be46e64829a8022cfa3fdc15329611f163d192988f8707449ec44b5811a024c25a417382e60f923e0cd691ade1694688473d8ad24c821f4c5e30e4a1cf41f4457f9c0e00ba11bd28f0eaa4cd202dd1c5046e4c12028c3d1280a198494487291902471479e80c509ea15fc258805100b50a66ab5829920811ee6adc930687eb236c46c8899203e0fd23d9c6b326150386070968884574ca41158ca68f2312f424088e88f1b1fc442c8553099657ac2184789807e01cca5880e51d5508f678b8f81047a3d4a3bbccff1a711dd63d9902e8ee7030491b476980ba018c6b34765899e13347d4476189ae1cea3a5c453096112e63a784b88e8f14ec9cb845c8e833cb42658f348e7f08d48ba470f8afa20a215ac74d05691b8e2c990c68dab4ca4a3683428b5716ac1c246658de626f210bc72b0cca085c34b46178bc62462237c4fb0bd2163c76796ad08de185a362c5e713d11aeea93924e8d731c8ca1646ab8cc21a12354d0cd165d1a0e39786798cc23a6a33bc1f9194d19763368937195d196618b93030709180e3ae911c8bab26e43bd8f228b9f33742e98ca48b5745bc1c145619cce51341d4846710fd0c6e16e8561063608548ff459d9e9242dc15945839a36104a2b0c2dd0ac215ee16e91ff024e048488092248ac34cdc18dc31b28da2d4c912431b86360c6464592188aaf167401b432785ca0d7c19393648a532e2c52781d5158911de23b83c527d113de1e1943888df1c94062846f09ee31e225cc7530eae562a236cfe11b050f2e028964a879317b462389888737503c1cd43ab8eba23321cdc3ab07361aaa1c8c73925e10bfead4848283bb085417f8f0281a335e48c940a58bd6034494381eb014a077492943338e4e1afc425432dab3a1c5c39b946e85ff17b41c883c908e60a3c25b42e3937e27f2130c72508e60f0cafb42058256012a055c5f10156432a0c6cc490e2105762b0875305d102ce39285f1293e50e4239839880331b9c02580b3285e0062052c1eb0f6e3a0414a8d5e8033012c095877f2caa1e1c46c901f0166029400c871d0b05006605987270efe0294008859b0f0e236480f88db10fa22dc10d8215041a00bc025867120661a04329874502ba0ea4102818d003211b446c901f11b62264b2e83f518b108163bf85e51b6a20d40c085f51cd23f5c854906508ca1cbc22e86f7186a0b8c356418d8efe1e1c46c901f11b6226433893b90c1a47bc7ef90071b161cbc37b884b08ce169c0c68357176506062f29487021502ce3bf80a50022012c33880b30302008c8858055136e36141a48171093a08840ff812b1a9a00bc0998361129a14a43c991b12a2a185c3be87370e3106060f587b705e65062059cf0f009604ac052878711b621f405980190666597462f417d85e61562059c67100960294008820d08261e1c46c8887106e40cc3a3817d065602cc544417d814a0044106867108261e1c46d88d9203e40cc39f8bfb02fa0c7c72f417d865a2cd4b0e8b66814b1dfc02580a5232a04acb2a919502561cb42f8802f080e166c0be96650f520604903837d132e54ac69b4181815e09c40c1857b233635b46ee855911bd05f62bd8fc0814b257c025812b202a1c9489888d9203e236c45b8023009617c401782050e3e05f424e818104c2155c06180a509fa30ec25a84b9024211cc1d489d502660bfc33c42618096) (q (ReplayFast.packedGroup 6 0xa6a029cf2f01e2350c04e8f311e6a14140298f2a8a0b1e44439841f90d2572a029cf2f01e63aa40d780f51e4203c46a1809d1e62014c78f82a7083e23aa029c05301ea03c46ac828f1b0a1a34a29431f81ea3c8404e8f31098201e418f882c883f1a6cb08431f81e63aa40788d4300c6027479884c100f2036c4388611063d019e79a841f00ce3cbc2828dcd0c2303d430845059e6a107c0338f2f0a0a350c07d86118c223c82282c0671e5e184479080ff0a09184615682a70b9f254c79c4505813a3cc4260807901b6128caa687d689df061473a44a380da01e4060861680cf027479884c100f20304213887510e61f4443487db00ce3c8407a80ff01f61a0c6e64067813a3cc415582ad054e3ca479c8f1f094637340338f2b2c164c6426b8d4280cf34947bc85a30b4a060c0338e7489af03141ca843907f9128e16780f128a63ce404e8f312c16572c795442780f2027479880db09d612146e680f5105a3c8220fc09d1e623cd4260800b1b9a03c407a80f31e42106c6a1805d1d52027479884c100f2036c438831f883e23dc18f945a883f017443a88710fa23dec0018072883701e404e882d1e61002e04e8f311e6a130403c80db018a02140058e2100be06e445887ef10e22294275847f091a12147958f2f2096168c303854b0293392c799400b813a3cc479a84c101b6031406180bd00163aa407c917f1a863c8402e814907ff23dc18fce7f1ce9052603c809d1e62036c43884eb02824c642468f392c163caa080cd43007601747908085013a3cc4260807901b6030c2428a9f09d609c413a88711ab23c7c47b94f3260a39d419f8f288017021404e8f311e6a13040e88101109e3dec00581491e5e1214235414980ba350c04e90732a4e110c222864902923cdc83482351429040603c809d1e62036c06287cd10e213ac24684851e563cbc72590731e6610e46a1803b2c4d01e604e8f31018a101c03c8f33083a104479595451e5903de4868f2e80f3027479880c5020201e479b841f01ed01e608084070f6604040628f3900f203de7258f2a80f301e479a809d1e62130c06d84211a8603ec07880f91e423734754848d01ee187c2774079813a3cc42618101080e036c06280c11e0241cc7958f2f07fa10840458481006600846a1807901f603c40a58ea91e42373471080f7055a017c0d591088203101c04e8f31063a3cb4204947f1e5503de43290931dc1027606d810301ee040407e8f211b9a3aa46a180850076017418f8f390e16027412480731dc2101c308881b263234dc1ff8f2d12ea135c34684a30fb63c7c28282a71e5e131487743ff863e3ce40818f2101fa350c07b8dcd0e16027498c803b01b601cc20387b2813b0c7c79c80fd1a86040475480f71b9a040c79080db0f9a1f3c3e8884f0fb6173c203861110363ccc4598f35013a34d479584271e6e1acc1ff92a707163cbc24484c708d502762038d4300ba00ec0428f2d12ea1d0420d854300ae4e340708f371e523c7c04e8ee110ca461c23f8183030a42649898e74813b2474346847f1b0a09c404e48b39a86206c799803b0c5a22cc79689750836015c79b91c308fe219404e8ee104e209d43468d851e3d22ce40d8f33080e3c0479587b3084e3cda40dc425085e10647958f372c163cb2308c1af10363cd47998425083222cc79545cf82023aa42e78610916753ac796461191663ccc3e787db0f9a216418f8f3901fa350c07b8dcd02023aa40818f2101b603044a289091e5a00bc30884491e5652bc79a890d25ea254a486c183030a39d4088890c8c231f3c3ed87d11a86017423086110e1a3c7cb4492f50e8206142dd8e7492d73d6473a4967a28e256e13a89538e1a3c7a484c31f1e7203f4081839d121203f40818952928b03f40818f2f128a3cb40178953887a514a4a2c8b31e661f3442c831f1e7203f46a1805d01ee373404281011d52040c79084c529da54f49c685490d363ca48e48f3492130ffca2948b382023aa418f8f39103622cc21d802e903706bc0d68f3510363ca2459cf2d0fa62054385831f1e7203f46a1805d02023aa407b8dcd02063c8406d80c1116613143a089091e5d244e6908e74921318b469091f71ce922ce3e68085271a3ca440d8f350f1a1f1e90c8e208e1703f408084cd818213fa214d21328b50c7e2668f33063e040475481af01ee373407e8d43099e040c79084cd1e6610a402e8dad0fa2093c79b845301821a0c4ba8d592c5e3db41cf82f10d591a0e6a18617a76613fe90c945a899b10a479581031e420ab407e8d4300ba03dc6e6803b010a040475480db084a58a43e684cd1e6a133c0d788b0899b036c07e80f71b9a040475484291e56350c01d84252c521f4c40a8159099a076673a818503520762266c7cf0fb61f342148f2b02063c8415680fd1a86017407b8dcd007602140808ea901b613349c688b11e5206ac710811709fe122479785bb29ce438c0c192f5067e3c7a27fc09d013609d40c193131e3d133606080c3017a13342648f2d1e5e282c2dd84ff211510a60818f21055a03f46a1805d01ee373401d808502023aa406d8d351e5a13342148f33083258a43e688b10b9f06a40d5857b9cea39fc71044299a6a3cb426681031e420ab407e8d4300ba03dc6e6808501b6111c21490ef0fb6356426bc03b26321a34ad1910b04e2) (ReplayFast.packedGroup 6 0x350c03c93b3017f03846e64053a5be0b9491a4015813a3cc40808f2d097e03dc6e680531e6602fc6a180f31d5203d4790801500f20964b14800302de0624794416f80ba4e340b74259813a3cc40808f2d097e03dc6e680531e6603cc754862101ea3c8403c87d710f220b20c4c0c5104a488c2ef87b70ca104060808f2b017e03dc6e680f5018a0e541fe843728a504060298f33017e350c07b8dcd01e63aa40ac809d1e62188407a8f21002a01e41d480670f121f5c43c81410f223ce4797839d20e647ec359846481ef02fc6a180530182062412c8f2b020202f40628015018603dc754898d1e4202fc6a180531e6601e404e8f312766451c3e687d704ea213c43c8f1f23523ce438695cb1e5d096608080bd018a005406180f71d52263479080bf1a8601e412c914704e209f413a8ee11e3e01646c2868d2631096e25e8f2e831348640ab4101817a031400a80c301ee3aa44c68f21017e350c042805d0bea01e404e8f3101b633ac23f8485091e12442468f2f1e560e5c48b8e7502023ce426182ad04b24ecc3e6886711621cd40d9876b206e09fc0c488de84b302fc6a1805304b1040623f8015013a3cc42428f2f091a3cac1cb89171cea16c405e80c5018603dc754898d1e4202fc6a1805300f21c343818f1f054e09d4080825b104e1f449d9825982ae030490c41018662539479440f7817e350c01d80531e66005403c809d1e621884b1481590f9e1f4c3eb87db102a21e4aab8e7502023cac07b847f090a0c7a07bc079013a3cc406d80c1013613ac25e80f6820302fc6a180531e6600ec03c96290fae21e43e787db013a3cc4310801501823de43c880f6817f014c799801500f2027479880db018203c407c8dcd1d5218840808f2b091a09640c181851cea24347738f2f0b4612f405f8d2484b303c46e6809d1e620404795848d00a63ccc07c8ea90c4201e406d8f790fc621e427941018202135c796410181e2373407c8ea900a63ccc00a809d1e620404795825908fe121479783972a96245c2d18e75030a06a42828165020e04248a58e208a0b201443c936e84b3027479884bf01f23aa40298f33002a01e406091cf10ea21cc42e88690fb6096400483ef0a9a1f1a12cc0f11b9a03e412c8ea8894706142d18ee71ce9040607c8ea901e2373403c809d1e62036c2468043239e21d4439885d10aa1f6ca7784830136388429581831b2d014e00a80531e5a04046e684a30ade14147954259ac620962282c09d1e621234282456f9cd6128a282c0f91d52027479884bf00f2036c0608e69104a18642d184eb10e6200443487db04b228340028f2f0b7624349098e751bee0592251c10100a63cb400a80c503b23dcc75441d99b9a350c01d809d1e6212fc03c80db03a2141421487dd102621ac43a818b1e560764275955708fe121420dce75063f554479741d9813a3cc406d86192116168c12c84851e5e16ec0ec425981b6030404d8a0d01ed062e25f848d09d9040600a805301e203cc21480671e5603d4a29844d005d019e0788d431e5a01e406d803f00e61f5c3e88879013a3cc40798ea901ea3c8425f806300f2036ca8c84f11e5e18646908e75010e06a487d96890b9d014e00a80c500a6019c6e680f101c303d4a294067818a00547808f2b00f2027479880db091a019c79080ff01f6350c08088f51e724134795809d1e62123404a801500f2036c35e80e11e5e12f427586191cd1040643a87d1094503862db86af0d92422a033c015018a014c167802f0886514a029c4412956471a00ac09d1e62031479a80150c3e186c7548f3301f203fc6a18f2100a63cb498c84410f66100c70086ac80a7030406180c5013a3cc479a861f1d52260c6e680f91a8603fc790861b1e66014c797806708fe1234795839726323564346844d0add019e0298f2f0182030c062809d1e62187c75489831b9a021407c8d4300ba03fc790807900ce09d478f870d1e7217fc8df40678182030c062809d1e62187c75489831b9a03e46a184c100f2036caf688c880a70274798861f1d52030406180c5130637342608393013a3cc4242807901b657c200ac09d1e623cd403c80671e5a014c6e6818b1d5203e407f8d431e4200ec00a8f2f02020b4454f401581f2350c07f8f21063e027479884c100f2036c00a84eb10e61f6c4ad88c8802b03fc790808500c6027479884c100f2036c060848d0e1a3cac78f82a7002a443441590ef0fda06d47108e75022e052a00ac275054e018c12c92e503e200547708cf1083603840da81b91cea045c710441b90ba0fbc2a98279a60638820c5c08500c60274798807905360c7c04e8f31098201e40c58d4301f63c8415582a71e523c7c20d887510e62174434870d1e5e0e4c24294ed1eae11a42a98e750b46388419f90e2831706bc18f872f013a3cc4260807901b60314675803b0a0a1f7443a88a109d611fc242848f092212347978f2b1c221c342d18f1f0562181c3b6933b04f2062c04c450580da074403c80c10fa2185a18fcf39063e3c8407d80ff1d52018c03c809d1e62141447388750e6601e4060885d2bea1f1a282cea9010a0274798807901823dec3e68682863f0214031809d1e62130403c80db055a050443888b111ee06e42bd405380ce3cb40318f3500f2027479880f501e63c84754831f1e5e022c0298f39055a)))) (q (q (ReplayFast.packedGroup 6 0xfc424195a7077a1dc42958655025e4c0cad881971c42230473a81b1237e1a9a06dc05d0066041c08781111c42055c73a81b1237e3ce4b2f8f2d071a12fc1f884832b4e0ef43b8865b0d4e56c4460409d8d5a100204cc049004901e626184c11e7227b479a40078002001c033c7eb1a8500960009064802b000403f400783a201b40ac945b1e66043c2148f35000e00540a6814b1cfe404c06a8e75235a549c2018f2b1e5e10ec2d2912f1e610056003806d03a2056479984291e6a516c7968741002a0094033944f0a56150c7958975007e072c7948e75010e06bc08780e500ba396417a820d00f2443c8ac93071b9a09c4158818522bd01e61c6803f010e06bc072805d00da3c84155938d0fd2214442e943b09060efc1f783f10e3a153c2a8814d07560bdc197835c80cf072c087812b250e014e0a6859b0ef20c62012c06d03a213fa00ac06d03a239fca2d400b8eaa1d442a19084800f01b40e8945b05ba466a000c0c1002a002c0038dcd01e2019c0038dcd01e2350c07a8f2100023cd40058ea9013a3cc403c80411e3e00941478d588083017404482a7053500960038dcd01e2350c02e80f51e42000479a800b1d5206bc04e8f310c3e130400a87550ea21d5c06d80c3040e09bc104833b1cea3ca40439542800f000479a800b1d520274798861f098201e406d800709d621dc40a9377001600947544007813a3cc42468f2b000e027479880c508fe12147088f2e8017005417880f901fe3562003c5a3000e002c73a80411b9a061475480f901fe014c02a8d5880a700542d18007001600046ae81830eaa1d444904041800200543ab85a30016171c05e804f08f626da005c015000e060c3b94007813a3cc40008f350982005406d80071b9a02140058ea901f203fc6a18f2100ba00ec02980411c4203ecaa98e7501ee03cc04c8f291bb61f6207dc03b00ba021487c87df01760b4404c40f3802a065c19e405380023cd400a81b5037206ec73a8e211e520c3496f404182323d32005c0071b9a027479880011e6a130400a807901b603040e8861f035e002c79480531c42038479580f30c0e229440b81db28b6055402040f380023cd406285530a96052479640e1891a4fec7bc400b80023cd404e8f31000e3734005937680cf0624a2d400b80023cd40d7809d1e62187c04284c100f2036c407881710f213ac3d584851e723cbc38682b1001622c40318f2c800f027479880011e6a130400a80db018203c407a80f31a863c84754805d000e014c79482ab26ee0ffc407405382324c52003c09d1e62000479a80f31d52187c07a8f2101e2350c03c80db018a3884a2d91d71026203c40b87d10f1a21e43c480e11e5a050479591f90d663ce2000c01500f2014c75481d900023cac0038d43020200fca65882501f63734029804f002a000479580070202019c03c809d1a861e243e6884f1e6202f42d18d251e5e0e744db40fb80023cac03c809d00a6001c0808d430f121f3442782571d52005479880c1030a243473a8f2f023a05ec2d18d24800f095c0298ea9002a03040788dcd000e0004795809d1e6203c46e68257002a014c75481d91ef21f643ff80fb14120cf44128e211ffe39d207dc0fb00a60e0212bc0011e56014c03c809d1e62060c12b80fb01e23c846e6848d1ef21f8c43c94f51e72193c1c0425783060004795801500a63aa40ec80791a8604040fec03f299505be0b280bf82123882000c0bf1a860004020ce6b1e65009600a80c10306001e0c292371ce9000605f8d4301e2373407d8f21002a014c75481d900f2027479880db018218840128183030a243473a8f2f01ee24f425e8a9f06560d04000800704ae3c7a012c025017e350c0788dcd002a014c75481d9013a3cc48dd881710f205bc0208395072e3cb47978485239d05be04e8f31004a014c754801503b246ec40887db0c4202fc6a180f11b9a03ec79080db2016026c0b78485072e3cba0ecc1ad03563ca45048e20808303c46e680150ea21d5c05e80411dc2044ca31402580a63aa400a87550ea203040aa80251c4102fe0298ea9013a3cc406280c100da04040fe8e2103560764799862104b23cb41ca83fd086e03843e987d7102a21e47ec827d1e5e243405f427d813a3cc425e842684b3153492041d980da014c7548f011e5a076407a806d002a0bc46ac41fd802a03040c4c11905ba0542080c4cd00a700543aa8751018a030407c8d4300a600947b9815680a7014c79580bd018a030c4c68f210182260c6e680f91a8600543a8875700f2027479893b30f9a208c08084851e5e0e5c0898057006e36041038ee125ca3c7a0b7c015018602f4138827d04ea3b8478f81fd00b20bb4137410180f24ecc3e787db002a030c8a3886504e209d47708f1f03fa0b7c1374053817a0314061898d1e4203044c18dcd01f2350c00a87510eae01e404e8f3101b61234029914704e209f4770811300aa36048d8838b0ce224b2029c0531cea030406180c51306373404e8f31091a021407c8d4300ba02f44c68f21002a1d543a88079004a38840ab81b1237e58cc79c40538182030c06289831b9a0274798848d017a263479080f91a86005403c80f71192451c3ec8053109e18c48458d210b460402029c05302ad03de00a87550ea21d5c061827104ea03da080cd251e5d03de1048f1e81c3) (q (ReplayFast.packedGroup 6 0x39c0348f3308fe14ac00380f51d52055c79592b108160e348c281171e6a13d430781a7039e07240e683171cea3884084854d02861fcc3fc8853112a0ee400c858882af03d475480e71e6614ac00384971e5e0e4c0ab90431a8610648c2816392aa3cd20acc4190231055e24b8f2f01ea3aa40738f3308fe14ac0008e2102ae105c79b841920a6350a0abc54d0726001c8c294ed22e63cd442f85a309aa184c3fb81c902ab555473a40f581ce019461f80f48233458c9d940f59e66001c79592b1208e3b1c9818f351cea38842a59081295d039e23f852b000e48a42a18d431e5600fc07a81191e5a25d424188570fae4ecc0398dcd01ce482c79041198876134c91f40f59e5648a46a1800101ea3aa208bd1bd1e5a102c61b854d0a92388479a81cd208901963d1847f0a5600040328ea9022e3ccc08c9043079e125c6a18f2f02aa0b2c7964155800e000420c8393230a415c79a41199e6617b40038f2b293e20f4958874f0ea61d5c08a84b9029a388408c80fb1a86012422b843f117e3cdc3cb8f2d0da215340a4ca9302832a4454b40fb880e3ccc23f852b007e58a43e687cf0fe2214c1dd801311a2152c07d41199e66001c6a08f7d1e5a18cca9c41178a56000491485431a863cac07ac0e501ea045c1658974822f039407a803f000e01cc3e7885309060eec796838b237903d601f8007080e10ec0398f2d0f9e214c24140658f4617b423f852b000e019420383cf1e56527c9818e2101ea1154229843b1a863cdc796803f0906214442c878d081a3cd41278f3913da3c8207ac0072566411c079d3d31e6901962f6800700ca150c24b8f331e5e416429e85bf1e6a3b1c73a85a5153229b42b38a8c80cb1e8c91f84d1049a421a003c0071d52045c6a180f501e6373408b8d4301ba017404280651e62001c75480010c8204640f7918f034e07040df8f351e523884017840708a610ec2238f371e5a1d047958553071a0fbc42e87e905560ac479092e12bd104660038ea900ca3cc432080f31b9a045c6a1803b01ba00040c181190a16140c25d84d309a211fc7968f2f01360e4c3ec884f08d504660328f31088e3cac21d8f2d071a114c79b8407000e3aa408b8d4326323c8408c81971ce9046650d8f2d01e6373408b8d4301ba02140328f31000e3aa41b981e11e522bac0d98f390d3a0ae467b4117800e040688c8ea881f7183479a40f3800e3aa40cf80651e62001c754800101e607bc75884fb005d03ce03b8d4300ba019479894671e56001c75481a7037a070c0e08e751e6a3ca4043920b1d623c8423f849b01ce0aac797838f098e1f9c7ab406581e603ec03280071d52000408081ef0bd23a9a080c0f300ca001c75481c1242a4632079c065000e3aa486f8001000e3aa403280fb01e6079408087b7095233bc14b8d58820336e4a2f910681e7019403b80f31e5a001c754800101f607bc0df8e2103863cd42a981bd1cea021c0e08f29034e421ca4d84bf00c601942728d43063a03a4758921508fe3c848df82ab1e721fa439d885d2c7d03ee032800701f3067c75440f380ca01dc0178065000e3aa486f819f1d62000407981bf232d03ce03280071d52067c6a181570882514c8878f0680cb019479580f901f6035408c8d4302ae392c6e680071d5203ec0de8e7503863cd4796811909ca0c7407c8e210aa6045c79781c11e5203cc063807901c604047948e750e1a3c2c78f411980ca3cac026c0010099045e2428dd681f703e471080f300ca3cac6e680071d52000407d8f3302ae350c82991111e6e101c21c811706e63ca208bcf2d0a9a286c03c805f01c602140db81171e6a27b479c869d2c5a21746f541179e5a038c30d810129e23cbc242905082031eac79c40fb800e3aa40328f2b01e613941b9854300ae03ec31d8631250e0c0409791d50d1e0a546a640fb81e6001c754837f01f2388400080651e5639ac6a183731e5206dc02f8dcd01c607bc0c1819725b239d408480fb1e6a130477e81631e5e1c2478f40fb81c602140008f011e5a12fc0b18f1f057637446948f391e5e0ae488492f881f3001c07bd3031d5103ce00080651e5601346a180071d5203cc79b802f089a03d6981815681e700040328f2b009a50ea032c00100ca101c21080db80fe350a032cdcd091a0ea427280071d52026406d806506e603ca032c0071d5201e46a1805d091a038c04283731e5203d413892310fc61f6c43c88e90c3203dc8b781a7038606fc8778f351c42055c158806505123cb47838441005d03de0038ea906fe09c491887d91e5201e407b82b1051a4b6207bcf2901c6021445881b7036615ea07ac0071d520dcc79480791a8601740718085000203d40c18f790fb2213c16c9159054a0aec45894f3036e06cc79a95cb1c4239d479781170d824b7a07ac0071d520dcc79480791a86017424680e3010a000407a887310e221a416c82a5116253cc0db81b31e6a572c7108e7529ce3cba07ac8e90c32455a079cf29011e024404993ad1cea3c7c25883311349036e04c8d431b9a3c8407888550132350c7908dcd01b603c624687dd10d621d446494f504ea3ce478f870d2c2e3cba06dcf211a8601742468043010a001c754885d2632093c6ac824900aa036c0788f2d260601747108157088203cc8df87b31e7103ce09c8c3681e3001c754838d097e) (ReplayFast.packedGroup 6 0x7266a1820903dd059e1d4800303fa00040b38e21039a458422e84df0c29059e0b381bb8132350a0b3cf3100063ccc31080ed03fa101c00394b10fa61f5c40a887923ae060c0c584f28177060c0c540539e6e0fac6a1800710ba1f449d980731b9a0024a298f0711961a7416090e680073cc4000816700ce000c7958ea901da07f4203800729621f5c43c8053031602ec79a861f123502ee05d81ba8317000423f848d1d4e373205dc0151f9e001c79594b10f9a21640fe859b0176569c796965923f502ee0d58f2b03fa02ec0c5824d1b99062e00394b10fae21e40768407031606147968e7509be072430a424d802a39cc7e780071e5652c43ea87bf01da000402791df136e09c493282f5217e443c78f82d31e4102ee00394b10f9a1ffc00a8a31146e3dc46e6804f025e1bd40838e7502ca09348574053800e000c79594b10fae21e43e988150f9a1ffc3f88ea901da07f4203801503063dc46e6819b1cea06a40ed861f1e6a484c71095552aa62a24a8c90ae80073aa40fe8015089e113412c80031c42043c78382f1244e014a001c1fd086a3cb425f844f0ed2350c22680ed080e001c0d5826f0fa64ecc0398dcd0006514c78380bb054a439a137c183102a445212cc1fd086a3cb425f844f0ed2350c22680571d5203b42038015000204bc37a8107022a043c73a8df71c42021c92085531e6a18342d1825921f205940c28dcd1bfe128492342599a86001c3e980bb054a4ecc6e6945304af439c78341679e6207f42038015000e00040b38f2b00ae113c21a844d1a863cb412b918f025e418c79a81071c42154c4b0843084af3cdc50d8f311a8603a40038183033e373401d93b30f9e1f6c04d92f908fe3cbc1cb936b1099059e0b391191a85059e003800100ba03a4a5887cd0fe21ffc104918f03de3cd40d381bf037a07042608e211cea0f947949555021243d447b835514c617dc0b34209800e060c0cf8208849b213cae542099ee23732103c61d0e8658a20fec1fd002a2a0c79941fd802a16620ecd0631c4105be00384a7092e37340ac8f2e824743dca76409d822a044c1ca809c80cb39cc02b80652119039e3ef80e500ba021c23f80011dc23464a9782492c1637347908f39094e4ab416c8dbb054a02ea032c395136e253c17a4015800e019479880e71e6603cc0ec801514dd045e2a58122802b045c7968015072a019479880e71e6603cc30d8123a3823cd200ac0151a86019479880e71e6603cc08b8f2d1e564ac4091800729621f5c43c879102dd0056079801483b3000420e842b1e5602060408d42836b001c76e82590fee3aa4aaa8ec71ce9045e0738f3300ca3cc420880f3039630da079c0e71e660194798852b080e03cc0da8f2b256207f479681cb022e07646e641fd800e11146a194b10fae21e409187911e5e549c82586b308fe3ce426188e883b3039c0da92b11e5603cc2038f3300ca3cc4295800703b23cb42228d4329621f4c44981230b0d07660da8f2b080e039c79980651e6214ac00383eb2b4e117442f88930b0e188430d8ea91e6a070c0cf957a836b03cc20380e71e660194798852b000e0f3c1e28451086e350c79681491b9a3ac4754862103962a3a0a4c00727661f4c3eb881510f205242a4854d1e6a38849818ea90c42555c8e78e75090a245c7974149800e4ecc3e988930f9a1fc40ac85871e5e188430d8ea91e6a4c0c48b81551c41045ead38043091a0bfa079c0e71e6601947988007022e06d41ea81d9087203cc0a483fb03fa188430d8ea9287a3cd20fecf0f154d052679b8f33000e596c540814901aa3cd490c854b1c4103ce83480f315021aea0ecc0e71e66001c7968a95039715242a68f350377484c71041b59e663cc40038f2b2562116c8258f2f090229dc091c6210c363aa479a81c309be183a08bc0e7256603ca073c0651e6214ac00085430a763cac08b80e708fe048c03341b395561b6455841238246001c074803f29621f3c3eb885310f2120c1dd83c11e5a0e2c1c784411e5e3cdc049952711ea19d479c8ee11c4a1b0c6c0411780ca3cc40d9847f022d06ce0328f310a863cac091852b000e000403f8d43007e52c43e7885309060eec796838f02df41cc7974123800210242108f2d1eba350a08bc5431e5600042468dcd02563a9a073c5431e560194798852b000e039c20381231e5a0e340b780991a8600fc08b94b082df150c7958407000212346e68eb1009e3a9c7548183033639d40b790651a8505be0d4800703f9048e2a18f2b0a76001c00084430882350c79b94b114361f343ff81b3091a12046e68f2f1d62013c753904b073a549c75481830336048c2d184991cea35748f481a902dd06ce0038a7a81cf01940738f30822f4d5c3e740e7800e0f32032c0e700ca4ac4079406580ca14ec2a080f3022e493a032c0650313000407d40f3800e18340794157a2963cd2073c0650002039c07dc4d10a11039e073844b1a86101c0328001236e3cb42a18f330a563cbc07d8f3509aa142208bcf99243903ee1c980070a9246140ac8ea901eb3ac46e640e78a06019603280e701ea3cb461f84d300d217b40008f2b107a4ac43a787530eae1e547be903f080a58bc6a192891e6e40ec50d80fb2112469479a944b022d03ee3a787951c4235f40ab80fb1d51055e8238f35022f331c00c90fe81eb))) (q (ReplayFast.packedGroup 6 0x3cb41c6805d0a12015410681fd080e001c9d987cf0fb603740028f2b008600540388ceb08fe451c04d892d04e20d3c338871f1b0a3c7c13a8251103e212202ec0dd000e0004770850908fe451c108892c802f07f46e68003001a134402e8017003a00c40fe8407000e0014001800d09a20004284847f228e09c48f2822080bb01b400a80ba802f101c6e6800727661f3c3ed80011dc2142423f914710ca09c413b8f2122b22682006c00303fa0054000800d021e458400b8f3308a6017405dc0fb025d01760028f2b000200348b08d43007e3cbc0fe8407000e060c02e8dcd2766037424491ea80bb0034087914b1e6a3cbc00180070346066c73a85c30b4a2a7200bc0051e56000400691611a8600fc0fe8407002e01746e680bb2c5203e407a40bb80ba3734000800d22c2350c0028f2b1e5e0e3c3e687d3109e205405d81cd037e071479a8ea91cea53a47ab818308fe3a9a05dc05d1b9a005400680bb002e0004001800d22c200142ae81fd08c2134c02e8dcd1a863cac0c1819f1d523d6c30a8f348177013c831405d802e3cdc0008015001a458400281fd1a863cac797838f080e001c52880dd0912060c4968675288a3b8200bc001001a45846a180051e563cbc1c7800303fa101c003843d1e5a131400b8dcd2766122408c87cd0a92213c79a846909aa073449340179e5e07f4001843d1e5a13140028f2b000200348b08d43007e01740458407011a005c0c1819f03363aa473a80e52c523d6c0d487cd1e6a22c426a81cd054a036200bc04f002a418c006cf2f000a3cac00181fd080e001c0008e21002e114c21e84571e663cb46a1854d007e003408c94ed1b9a217c4318ea70fee1f5c23f95552c5245cc73a8ea90b4606f48fe40179c423cbc05d8f33002e012407dc0551e0d02ee00181fd080e001c914843b1a863cb407d811929da373442f94531e0e1fdc05d910e81f7000c0fe843b1e5a48a46a180051e56101c2a98f3509aa03ec0c18109287a3aa2084c03f2a9103ee00184d503fa10ec79684c5000a3cac914838f080e000407a87cd109e58dc28440179c42000c0fe8015002e152c2a68f351e5a135421f80fb0aba3f3cb2a9069080903ee6a1855d1e5e00147958003002a001c0c18a511b9a068c0cd96551ebe4f2c3cb40179c423cbc0028f2b000607f4203800701f610fc79694ed10b6217c3ed87f72aaa39d40848183032e066c7548dcd0086037c00b4109800e07f42038003087e3cb4a76885f0fee555473a80150de903ee7108f2f03fa101c00a80071a86003407a87cd0fe2555437a8e7481eb350c00393b328a63c1c8878dcc801b0014795803f03fa101c003818314a237340cf819b1d5239d47f99628800b000c0fe8407000e111c22584331e66350c79680051c4215340068f2f023253b46e6885f28ce1fdc05dc19b02a900366a18f2d1e6638842a6816f031100160018001000a125c07d4005802a043c02b812f03fa000c9818ea908663cb4797844b1a86111c79984070306058c2a4812329d1000e79880031e6600143108ea92606388479880031e6600143108ea902123cd40068f2b03fa101c00380bb1e5a15340b284511a8606d476e85a30fee555473a85bb1e5e45cc08c847f01e905960018f33017607f479880050c42398c75440bb9e6200140018f330c423aa408481651e6900160068f2b1e6207f400293031c4202ec25f84bd1e5a3cbc21b8439012601e4a2940bb82123cd400280031e6602ec2a68f2d02cb137ca1e40bb800a042479a800d1e563cc40fe84070002059479680bb036e06c47948e750222065c76392350b663d642d1907d29ca3cbc47d917302cf12146e6416582123cd40e1800d1e56015c79881fd000e00041ca84370872137c79b8d43143603a406c82a513c639d4088923504ce00da05dc0031e663cc40fe8407000e420c00987cd01764f846a140bba23200160068f2b00063ccc79881fd080e001c0008ea901da001421c91611e5a38842a684bf0356004c407892a802721643f883ef0026050a002cf311d520034795805700063ccc0fe84071a8600140b280bb1b99059607680011d4e11fc2508f2f097a13ac43a88730fa221a4b148009801211aa002cd431e623aa40848f35001a3cac0018f3303fa101c0038183028a37340cd8e75035246ec00286d51c410516076800700764ecc3e787d30fb6205404d92f92aae11fc20d40058306350c0848f3500063ccc79881fd080e001c0cd8e75035246ec4098811102a1f444009629000a05942d190891e5a072c76e410980063ccc79881fd000204240c181451c4245846a181c902ce3aa20e4c14504f1059e20394e92c4a205a0a2c0031e66152c0f78f3082133cc40018f330c3600347958057002a001c8318e210a962a3a05dc015000e1bd42778a36801b000c7998f3103fa101c003800102ce3cd430d84c103923aa40068e2122c2350ca588f5b0fae060c43c818b11d100360d780ed0982186c003854b0176181c2d1800d1cea0424b4f8ec50ff2060c43c818b09d5003600381110412062c0bd84eb038e21d40068f290fea0d640a242098306066c0708dcc817703b400388a3114a21dc40b84eb0176475a0e4c1671e6a000c7998f31039238842a581ef8c36001c54741c9800206fc8b081c882cf059c75491190002059c75481c31e62) (q (ReplayFast.packedGroup 6 0x101c21c84371a863cdc074804310e222c415282572875005e0878e21022239d40d8808700be00ac1ca80251e66000c30c8007000201142038439086e10cc6a18f371e6203749d980170f9a06143f88ea92d3e3cd40e184df1c4a036479c82a523b901160878e21022239d40d881150226041c0128f3300061864003811702861fd43fb88130fa6555c75491111a864ecc215842f00833cc479b84d311dd00960178045000200143f58d430082373401d80dd004a001c203843b086a01cc7988f2b0fae1f440c5887901e223d479091e31e7101160208dcd004a00043f58d43000e09c40228f3100ba101c21a9147091a3caa02ec05d1e5e41cc012405d808a3cc41388001000600143f58d430082373401d80250c3212f454f8013080e10b47958f370a86027403240458002000c01284d30876181468940418002000c00291df1d4e1cb40208d131e6101060018001000a3a9c2f491df004a1394020858f0a86593a020c0030002001475385e923be1fac6a180411e56004c2608f350c5e416a020c041000a013c0128395086a0194a10809d14f901060018001000a3a9c2f491df0e5a00943f58d43221e0a3c03184a91e423c7c6898f350c863cc42608ea900260104795842d0a86459479b40258002000c3f58d430c32001c7968025008a3cc418e84bf01d2004c795854300ba11fc05184eb0d3621d43e88053276653846e68ee1095a17a434692a50df5018e314862f095101760098f2b01d200140018619000e00046ff94a51b9a0e5c9d98f2f0fae1214b114045804a0114795800528ce37342a18057000618b479a86411d5218e400382870dea04bc24b8e7528663cbc0c285a51469011600186411d5218b479a81af00021fac6a180e51e5a1864003840f007e077a012cf2d0002000c3f58d43000e16540128f310c82111c31684531d523cac3a08f3701ca490c8f281b2804b000c20380010fd6350c30c84bf01d2004c795844d00a621d42784015a7b60b62009c00500061864003818b296245544744005800618640038183000a3734027819f03363aa473a81a900263cac00a8f3101da076c40987d1296200946a1401580263cac0028dcd033e3aa40cd8e750352000c0c18619000e000400a8d43007e03940ed88130fa201cc203842512ea3ccc26985070956344a00ac0051b9a013c00091e1000a3734027800300023cb490880131e560e349148f3300c600146e6819f1d52066c73a81a9010e013c0c18003000202d400a8f4505260a2c8208ee11e3e3cd402281f5295e216c3dd9161017d005630c800700023c8407581db10262174a578f350532135428384571de9004e0028dcd033e3aa40cd8e750352013c0c180030002004c25380b9002a410c6a140159e5a186400380e503b6204c40a87d1002a3b84a70824908323c847998f451a25005688284a72c1a0a3c14c8f211e3e1d04ab84013800a37340cf8ea9033639d40d48183000618640038f3101da076c40b8879002a3cb425f8013063a13c2009cf31002a3cb425f80051b9a067c75480030c32001c0c180ed000239ac79984110025005600080152c1e350a00ac0051b9a067c754819b1cea06a40018619000e060c79880ed03b6205c43c88130fa217ac000806d002a538477088fb254a010c72a9453086e47c2021c47f0942096c275401580da0e540028dcd033e3aa40cd8e750352000c30c800703063cc407681db102a013c046840700ba10b42158f371e66150c31794a522ca027472980e7006d001600181830c32001479580151a86010c754807f1cea023c04d8f310176101c18e842b072a3ccc9b595a28177037400393b3028a1f4c79a88151f85026e03f8e7500863aa400a8d43000a3cac001809b1e66150c2238d13094a0f7c344868f1e0d026e04780dd030618640038001013602e4796841927661f3c3e987db102a076ca7481ad1e6a3ca426a8d5312ca3c7c97a8f20817310cc984409b8076037423f84a5013641043ef8f35102a53a203fc043012a000c2f592ec80bb17ac32889db1e020c72021c1eb0005005e0d8803b01ba001c216805d276611fc24287cd0fae3cbc3ff88792aa6168c70884bb09e1005608080171e62000c0028f2b002a00047358f3303061864003960f1e5a104425f80138026458471040138356475c2a68013101d005e00290431e55005607190431e61001600280dd01be04046a140058306000c30c8001000a3ccc00b8e21002a48a47ae807f1e623cb420384bf01c1005602183a90306186400380011a863dc479886411d5200548eb4017800a3ccc02183a90006060c30c80070002043c8a58f3522c2350c7b88f310c823aa40d781db002b204c40887d10fb64ecc8a8809b12ea3cdc23f84d32259003673a80030c32001c21293b30fa62054aab80f6800b000c2ae8d468007001c00081fd080e000c0028f2b001a00540c1801708fe126c6e6804300ba350c914843f22c23ccc7968e210a9a02e404d87dd0fb21fd43c6955512263cd205cc1fd0006001c20380150306005c23f800d093637340028f2b008601746a1843f1e5a48a4799800122c238842a680b901be39ec754885f032e1fdc0aa405da76603748f54017800606240064015801a000c000801509363a9a00ac00100ce3734001800d09a2001479581fd080e000400b86d7087a) (ReplayFast.packedGroup 6 0x164caf94053ac561a941148860809b02a414f40459ae6090c7b74043a98235ca020cd7f000100964a38efa802f385469881531d3d004e1738ce6801b1e8c8b4923907090026ab28f90800f349c6a540059faa1832000c003000a00940048f2b001a3cb40098e21021e0004798818b000e365c6a1805d19ea3732003d2b1260619240e690d0800300347968009004a001400184d30002001c2f385470e9e1d5c290903f269258bc20380f4800f004c71080091e56009479980051b2e350c2128017009a3aa2000c00d1e5a134c00083fd001a3cb40048025000a000c1cf92bb1f9d00063e78853001a3cb40048f2b004a00140018001080e10fc27d843d1a863a9c79b908f007e3734003838b073a0fe4797848921220ef2003c00d1e5a10f479b8a1b087e004c710810f000e1d5c3a88d811e0d001e0068f2d0002001400184fb1d4e373421e8f3714361f4c40a84d30026388430c800726063aa4aab8e75247a010496f91fb0ef60da2020c0131c42000c08781c52a12009498187b70c95004e0068f2d004a3ccc00280030c32001c00080430066044c08a81111cea010404c80131e62011407a87cd0fa61fc440a95552d3e045c79a84fb0c6a3a9c75495571b990116269843d11dd004e04c8d430086003479680091e56004c2618e251e71010608a81130066003479680091e5600947998407083a108c020404380123cac0128f330002010c203842501b5010e0218e75008a06ec75480091e5600947998005000618640038001002e1f4c40a95571b9a023402791df1d4e04bc03489071b1d01160048f2b000a000c00080531e6a18dc31a8f31031644646a1805d008a3732029c0431cea0094799800700025a7c3fb87d300ce01360048f2b000a000c003800129624ecc7988dcd0c8a01168ef902f1d4d010e0048025000a010c7639235256200ea021c0431e6a0094799854b001a3cb40048f2b000a000c30c800700023aa432480451a8600fc00b82070fa6224c2c3852b007604bc0bf902500aa0042022c04923c1010e0048025000a000c7898d5b257600ee097805520f9005e01f9628801b002479580251e6600140018619000e102c006852b0bce151c08a80171c421534a9f888f10b21fc43c694ed2aaa3cd44b58f2e802f000c00685e7001200942a381150a563cac1c68f330816001c9818ea9230a055a006c005001a373402781d90076000400180251e660024795840b07d6153461b84fb0fd61172006c03b004a3ccc0048f2b0816000c00b8f3109f60034710854d186d003601d8003001202542f4800d0e4a12da01dc0251e660024795840b000a001c0008ea71b9a00ec7978489008638846cb8d4314a24ecc0ac87cd0a92213c9818f35141a3aa40e684a2808700ec7978001000a3a9c6e680091e560094799840b000e153408c8066807700040028ea71b9a005c79883eb004a3ccc0018619000e0034710854d00761d0431a8ea90086564c73a4043acd2555a006c0251e660024795840b000a001c6cb8d4327661f3442c94af1e6a539c006403b800200147538dcd002e3cc40128f3300123cac20580030c32001c2a691cd10be218c3fb889311461f5caaa858b276639d40088d4302223d6482f8f350372181c2d191e50ab605fa00bc0251e660024795840b000a000c30c8001097e062c071801309d6350c43a916110ba53bc7104009804a3ccc002800700123cb400b8f3128ce373401d8f2f009a350c0e581588077005c79880091e5a009479990431a86106401280171e62410c6a18397092e024c00294671b9a002479680571e66001c9d987cd0fa61fc440a8893007614aca5283e708923b244a7810f0222388473a854d2aa900ee0128f33000a000c30c80072a7e161c7108549021e4c0c79a8f5900c5005e0048f2d004a3ccc00280070002104400b88750fa200ec79780431b9a4ecc033404389423a9a00bc0091e5a005c02980251e66104425f84e500ae000c30c80070132350c0748043008a13ac6e68f2f08fe4ecca5283e70fa6118c40a88930d1a00442c585490a9a3cd471089172606018e73a95571d51014e0028fce808b000c30c80e90086059c275403b804a3ccc208885d039653b200bc025000a000401d8033072e01a47978dff1b9a121402e80171a8500ee2958f2d004a3ccc2088005000618640038001002e350c074803b10ea1f444488053276653842c68dcd1dc21dfc753868d079e1bfa01dc0e9004a3ccc20884bf0006186402184eb1b9a11fc0a440178a563cb40128f33082212fc0018619000e072c61b858708a23d0c1ea888f1e6e21640a083f2801300240228d428013002469a8f30801300246e6803b002e0e540128f3300061864003805d08fe1214797809309b2412caf780010982130c79a8f390c161ce4202405d800e0094799842b27661f5c43c87d3102a037400280030c3213ac26084c3097a3cd479c8f2f1eb2024c4b38e751e42555c03c8ea8801300947998005000e00047539467094211fc7988f2f097a01146a180e90856010c43a88730fa221a40048072808b015c000807a802f0e540128f33000a000c30c80070002041c08781111c4239d402f80870362005c6e68ea728ce3cc4022811702861fe443c808100870014a338f3100023a9c0128f3300061864074842b008501162508f2f097a))))) (q (q (q (ReplayFast.packedGroup 6 0xf54738860d05e60bc43ac8ce30efa1c8c0d4822b02a632040798fa90d4a3f1c39d95b318c504c616f925f04ca459c1b6907c811739e42b088ab24d502262fe87312151021e3b181d30bfe4e22042c26d0051020e04181db126640744fc408391b622dc404882f11320574043808b010628142d789f88107076c50c801929fa08348c080b91362020c0428089026200c410a8701082625ec1a582848263076c50c801929fa46040418087010a088441a81310f3a1e6c38e819313a2084c4ae415d91b2407c46d889911ba076c3ad808301120574017888707ae083410c821f12f6066c5028c431fd227442aa895d024207a64a0894e83370b7c0ed8083010e022c0f4938113ce1adc508415d9362076c46d819b11322104417808701160214044888729fa08344bd834b066e0a143a4879b0e4216b44e8815d1409066e0ed8887108226c412b819b12c5095e043808906960cdc16d899c8337021c04492508263076c11a8083010e022c042918106460b74a7e8215041a4b3433d8a1f0ca61dec3ac824d1d0e37640cd8130849b1deca1f86bf006d092e16f8cae84930b7c1328727251e497c2da83530f5e1c520edc1db144a05060a0811884775a9c39382650769076e512823b064e0464017832912d235fc2c98a1f0492092c0ed805d1309092e02e8992849301744c5423b942226c411d81b1133908ee043808905b60d5c19c88451206449c4fc421381060214057893b046a1dfc8c083230242378468386f683ff18346558fc4805700ac0198d8f1a9904a63908b9280a7148c28f852103f204a401b4047803208d417b8763008e1c7c138867103fe53f4017832323020b7410693f30442101c8919035202600040f88a33161e2c843a28657124617ec02982a883ff04ac00c82710ce253f41919181041a4fcc6c292d705ba08d4038871f0ec6044c83890352246236c1a5874510fa158c298901317f1011e1088183009608d41a7871f04e219c4023823b0bba175c16e832323024fcc11081ff00e2012c89182352026330c1098c6e847753f40254229a5ee3f3c8374209831e201cae8420786ca29ca0fec365138101ee1c0916900f507e601a87270cde098c0fbc7132cde1c5a0fac6550dba092a0f7cb7d00322de20efd19f0622192a0acd3270e8a068a08cc3290231048e11d83032acd02668ac8098823307bc51687b50f32431c08c802f1afe1bcc02e8bd8823307dc0f787b50f321b5c3ca874f145a431c32a81f5005e57346bf9415233608348be811900ba4d345e98d4702462eec0ef851102922eba091cad50ce201a48678413167a42ac0918bae8233505410690c7145a573401781f503de195433887b50f321b5c3ca874f154a351c51d81f91512179c03490cf02b20f6c5268a7b03a219ec1a7811883f307d455281ef0caa07dc3da87990dae14ac288814903be29ea0fac1f7218e28b40f785fb0c321ed46bf94152336076c8be805d14b207d45dd85590256347c7df41f783de28b486380f1178907d65e28a590ad62f4a001c0031e0a08fc6b741ef945a07bc65187b5005e1e548638a2d2b9a07dc6a381f50e9e07e403489df2b0a2f7463d8b2d155e387c5c941f9a18e466a0fbca2d19b228b48638bdd03ea28b4863919b155e04ec2b58e4083eb28b465e41ef945a32f429587b50f321b5c5168511005e5054379820d03b6336466f81df1c5e31ec0f3c3b32556068a0efc7b50f3200bc37987950ea2351c3ba926683b73d2443e88ab0ba6157c2fd89d703b318941a987c2839b0b2415e838283972aac2b88cb880a70adc029403b822248d40cb803a83930b744cd8d8e838b19844d186ab2c2224da0e1c56b115106fe06d82e28377179c97e92fa836f016c1eb41b5842a0a8a0d9c21d1d9106c6017866506350236a47808c835f4f340f341ad8ece1cf20d4c52108ed068e2ec851a831714942cf41898b9a48020c2c66b1c4d05be0d8955282cf1cdcb2241658cd215b20b1c7b71bdd056689f838882af03241334049809227820aac63f0d31054e336857c8293176453541458cce16020a1d1ab22f105062ca802e824719ec08cc5dd1179045e46288fd0ce652e2089c2352261042666d8bd4820f0194080c5550a5e125207dc3c712b103e606b847c80f30f3c27d8e710b1e01e43e2851f23be437c6d540f782561a8207ad18129fa0c8c4a181f90971026e1a7809a81e335fc02e40eb906e22d2073cd6b162503866038a6702762e6a040c081167d037e9cc93ce81b7036c2c98ab081b7037c06d835f14b1036e2ae8a950ece036c0708aab12521e0447188af11ba24bc499875b080e04ac1eb821d147629342fd8d450f96175c1a7809b26fa1434a92835b27f9038606f835f0409037e0958a65152a036c2ae8a3b069a037c555804b046a1e1c9d488db0d62226457494d11539037e5328a3b01b62a543b389350aba24a43c088db1132534454e83d704321a1a06dc58f154902fe1ea8dce8177396c2a240b986be0062054c51f252d028e05184c7099e3fb2051cfeb09923ff204ed4790d25026e2ee8721109102661b18386812b1a74b4a408d93860d0a040c21117b501fe1a7809703ee064c406883280f7493414f40798b1e4acc2374069825a27cc01a82152775019e3b883ed299901961d491f280c7144c1fa405d844e000202cc05907c6) (ReplayFast.packedGroup 6 0x17465e40b3804a25a452982af153501e65e580250f6a0734306813b00f2017465540a58de60ec2012c0d1014a195466880190226236c45b82350ce253f410691230cfa1c7c1d48b83064600940598f26814b009466880d1003253f41af80f906460294095860d0b3616146b28fbe81f3334406880190ce2009407c81078ef605aa07cccd101a2006411a80251702011c2f587b722a62a6c0958c670c56323a068c02519a2332c35c8cc502564f7205dc6610e4607dc98280f900b502c60fb80bb04d24c12044c90b25825872043c3b30cfe068a03cd2a31c85009603c8969004a01e41948ccf01e22f2a012c079063600bc012821d00f21bcc77d407980f23342012c07919a200bcb3b802f06a2009458d81c9192232b414e8a9c80f300bc03c810701a2021c0128c0f0162012c5e58ccb11ca0222058cb830e4a233c274871f19960f5c10c8661251219dc2d0832306ca1b7c2c8407980f2041c665872907ae086410f80d1010e233c017896f0cc23c0c94483d100e216840588f4e80f3041c068802f00f2257c0234107a3b207fc008820d01a21d6c01284e920e2012c6658b8318d22c6c3918661020d07fe06881c994822e0a068c1ff005607fc01284e90b9200bc0e488870efe08248ec84fb1882163c1e780d0841307fc01284e9005e07243bf82090022086c10a872712721adc187420983fe009427485c90392310401784fb0e5a12d42c78263219d034637b80d083ff221c0258cca8393221c04381c900962f246058cc106ae3b8c65441c9804a00ac28b84e8821f1c9c49c81c881df1bdc0ff4087810e17540254079890e501c03c8c2081134a246674087805e1d6c0128ccb07ae221c3918661041a2e0c58d808718d24744390806582020194838408794062c6c4438b830baa2f2c1eb8219041a198420391ab08fe061c944827f04123c0c28b8cc5199e44c46488089010e15d411388e322862a7445782d101de09644664025821e0094665410f821e0ad4668410f821e00942ad832300950ad608780250652156a087c025021e0d3415a8c110636052c4b48e0d172d0ad6087834d004a302c4d682b50f3a1d8c02586e729fa46041068215206a448c3298c0d0e4e0ab41268353112e1c42087c2b5004a1e7c3ce8951162e043c58e876300961b9c16e94fd041a085481a91230ca62c643bd8b090eb2545c97b8afc821f009418d814b12d22b341138b18804b043c15a8887043a0ae41a6802516390ae60128c10856b0ad455d834d168d0ad61a5834f15b90abe113814a821f2c6ca14834f170500ae19191810e3624e40158667019a043c15a402b86460d7c38d82ad06ca53f410e831b005650fc092877b06261a14aad86f7260e33b43db917d28a500ae38d82ad29fa0854157946d06460d7c1b2821d06361a1437b930728a6446401542af8e3624e4a7e8215230200dc16e899a855b0d7c49c94fd042a0c8c8c082ad055e08ac18b8591021e0b542dc42af984a0332156d18105ba199c3bd8759121e08a2155c66f006209b4175828519364c92154c1fb0021075e0258b2881df03bc0eb8626854f54acacd429f89c246e214dcaa119410a6655080472a210a3e2bb808a85170f1c69642898bca1cb40578471078612da045c5f901150a1e0b680cc8123024404991e6850b0bac73e427f8dae393c8e9427d938605d41a242798c7e269a13bc0c7019618520aad34f02a901f61578a00800f01f400342758bd214e2137c3d7005e0bcc00942678eb6230a131c1a925ed020e04194f284b7020cb16425981061f9212bc0830fdd08c604190ee830b020c3f4402789c6488a009c18500261bbc32f877b07f21b1c9bc896f129e3b22009c6ef0cbe1dec3668e23004e08c41fc865f0dde1b34944872312de3cf404e8013106a412a0c2c6ef0cbe06143bd896f23ca50fc4ca40fd899603f2101cee50405093e24f8aa2845f0b7c02a803b1b0a0d22109c7b522fa3bea0edc1db0705045e1ab82db0eba1dbc28885fb224e157c08b82a0841311cc02841dba0fa1ee492d41d38bf218045e041a9842a08bc1318e8a82970ca44b4804081fb03f426784c11fe903f67f884c31ff901f603e8243049e3d5203ece951f0500ae03e93db005501eeb2a8f6919d900ae03b81a921e645f43d181b5053e469c07e80c1017a1edc3d2800f00fa066c13882f100f63c0c97b802b25fa39a40a58547088624c4aad86cf0e1a231a03dc1a922fa0bc43db800f033601ec809955b19d901ee03b81a921e6469c1c082f121ba01ec94741a980ee06a416b87ea80fb01dcaf0807d035345a4151419b8f6a06a40cd8388835326f44c787b522320734a29819b931e261c77482950e9a0b5416b92e10d09064eabe93c70df905766698227179d042e69981eb0f6e00bc24e850109f2270c437838681e7168c4bf8161069a17442d18ab101e61834412858f0fd6484c67d8209197d03ce07981611d1a33a4002832306fa0dbc9178e9106ae2f6c5e38bb10e3a52fa079c16115623a341a685d1030639b40ea832301e636745ea851906ae210a079c7b7076d00164b783d5024a00142908a46800b0f547388005198e00142fa85e10b7e11ec1ea8125148d001609283d5148e0494079812d142e0f5473885e1025a042c23d83a707ee0012085c0350bc2042a079c3d5025a285c52380bf1d4a)) (q (ReplayFast.packedGroup 6 0x1d6c85a88db10fa27946a488c316e20d3c0fe4013809625bc391802f01f60f5c4db86ef1886081435e87372512168ca59877f0412166c179801322fa42c423142098e463a02102c02f0e460f5c137807b12b21bbca59877f1e7a1b3c23c8e4b08723a04b2a82f319da00041238d6c83ff1df451541fd9ca22c120f4d42d03d21e4c2fa8d8b06a60bcc94341e983d61404179800c8317003c58f92d503d20d3c0c58b7883d3003cb2e8b0c80d32de44b98a4a808f00bc034804f008d06d60078b2929fe31da09ac13517ed062e2eb95d281ef179439680af01ee0a2490181b5005105661ab8bd8823f003c66a4107801e32e2077c57524e2236c43e9674817304844b781e88097087c1eb40198646363a007c00f00320812023c2f30021006600c871d046a044c46d88b7020e0044106800f259a011c338877f025608541af83230e4e033c49c810f0d0e03ba00cc0b9001e04ac0078107008e012c11a8c5f17da2bdc067834d18e215a401593a8801f003c00c40b7a9aa4032007c00f0226236c43e88b7046a05640078107008e1c9c08f811311b621f405b411f8b92494c038400f820e315408f8107046a011c338877f001e1bdc191942f19d9003e16e8047005e19c43bf877b285e4ce4a7e832305ba1c9c49c901306ee166c00786b50665047e0838d9b0226236c45b88dd046a011c3ad8011041a19ec966865306be086c10a81fd023e180c46180251932177457a818b129625220fec1070022011c10d835f1b3608d408988db116e083433d8653259a124c3bd892080ef0e742cd807683f31cbc7ef4107805e011c00c82350ce21dfc08386f703e7013c8ca81dd864633b2083c047005e00643968939020d076627d85e908e63baa083c2dd0ef6199c3ac81a9015a53f474e8228815b02b448740f58e9a0fa2023c0470032044c46d88b7046a19c43bf897d03b20d7c5a794fd23020c8c6a682211b0a033407a86f717264b341f0858301a60d941488e8e81eb25f48c094fd0442442c083849901ea4cda0ecc20d29f907262df8024808f011c00c811311b2407c338802f29fa46040df8d4d04420d4c1b38365005a253494a81c386461edc3c98ecf271d06fe3db94fd06460e0c9f98d4d062e4564ad741bb9aba009200dc02f0036145402782a881f305c44a0828501f1006e017858f009e06ec00d82210021036e4b789d280a717bc06d804f00a607e4ab481be81a3013c02a82e3006a19bc06841af900208c2051cfe7098a028a0cec2f701e2338a053d4b504ca1c9c38a80a70ae505ae28c8d830f5a23f40af88990a6a08da0abc04f005d055628f87b70bbe00bc995812d0b1e4d740aa8eb303ca058a0aac0350186055a08ec9730aca221207ccf1d006d03de01782890731037e7ce8f970b4a3a1203bc45d005d013e02785930231013e0278077003203dc323812b009e0f3c1ec92890e52384c47f877d0432087c781894307920e94178875880ef257c09580f703e6009402783cf0bda4e445588005198e03e419a856b066a037c38d872d061220e403b40df8a32037c23384af09ca070c5ef40df81be372c0ea8ad681f330545ea86ed19690236135808c81ef04ac39280f680ef230c455807681ef0b7c1e780f9006a197407b40f98bda527c1558f02813f5a9460a404f813e013c27a84fd079e04b409294fd064603e41ec88bf08a64b1207cc22127e600b40fe93b722b2164204fc3cf0bda1cb4a4f81dd29f901de3548cdc809f013c1e790a0809f1c945438077023a03e41e785ed095e013ca71959b25e6027a027c725150e013c03b811d01f20f3c2f684af08e6527c0b5874708be12640aa416b853e549c232853b093103e61e785ed0e4a12bc23989df0b261d4c3a380f925e105560928a470ded04761e785ed0e4a12bca4f84731e0607eca7e40f9853e1192058c7230cc202c2068c1fb03ed02fe2f1802481670f5c6218fe88153006465c409da036300a009c0250026479405483d5078e1ed43308723013a3b2405f871303f6034450e80f9058602ca07cc7230cc21c4c07c8ec881a33b243918661017e1c4c16280d101f3067498240d1a3ca02a41e38ec90e46198405f871303f61c4423c896f0f4a02740aa82ed29161edc30a40bf81a21e9439186612b6602fc40140d19d921c8c330867723ca02a41ea83c70f6a02ce3308723013a3b244b78c4326d626dc372944f276902a676482190e4602cc05480d10f4a198404e91e513aa200a068c0b323ca25bc01880331e064262059c6610e460274764896f08ea19e464d81fb106a31249414013802600ba03cc0311e05004e00991e5078e198401287a50e460274764896f00f601e41fd8439016607ec41a803701a23414088827901f24c1ca2940f99d0204da068c70d0d7a04742e240b3a3ca0094009807b00f20f1ca7186c3016502fe764896f188502ce3308723013a3b244b78c430dc901ee39181af054d01e676486611c9e02fc3da86cf0e6e01e4059800121e61edc03d40b388c6546ca2940798e463a0405f87b50b3501767d582471acd00960178079004a19941a881190b2a02cc5df832912d235fc02e40b3953a33143b68071004a04642ae85fb016622344458901115a07643d840b38bf62f2c6489413214d01e601280790b2a046203cc0250f6a0c6c1948969039a02cc03c8bbf00bb) (q (ReplayFast.packedGroup 6 0xb7c0358037132a1c3c012807900d21edc03d835322ea1cbc0ff8f3c80f7396444f817a80f325bc10c82df0efa2b0a035c01312de00cc03c80070026012c330877f0efa2482034d67311b61d6c03180651a923264adb8b7080cb03bc9ef4063ace62c140318b22808f035c046401b8026198401780070036013c4af83e9004a328c0778cd88037001c63d801b00260f5c10688870cc21c8c003875b0252011c7018069069e0192034c0071659011e00d8007002600bc3ad89292262237404d8b2c8037004c44380071725004e03486e100361c9c01780070efe24e40098047009e00443be821b042a0244007826505be49741a48ac306a605dc87f8d8a8027006c393893900d259cc46c901f000e1d8c035807b013a099408d82df24ba09249f38013266e155a04ec0690123003c60c88e517b101ee007802520520d4c92e80b080d701a400d806b2ce6236480f8727000e1d8c0078e8102ba2f3c02088e5182a4974124881c80d7006c0348763004a01ac472824b001e04d2035c00f14aa2eda034c01b0e4e001c3b1800f00d2334c74092bd004a32743c28aa880d3003c0038b270bae32dc55485fb0da5006e003955d001e006c66a800f2262238c457805316520acc0544053801e2aaa00dc007001e1dfc4af84130036556c5938b8d24aa09ca00dc95f0022001c00d822705e6010200dc0070ec6003c59d8bd7175a2b4494586e10e422762003c091000e0274029806b003601a43338d4d221646ac2f581eb0216127407c80550f2645ecacc95150e3101a6003800f00f6191a00dc007001e01ec04e805300d6008c00d8d8918ca0554323401b80d6001c00780530826006c57081cb1de1006e0038053013a46ac0348155003501a6003805300d6003c757927111b621f4209826725aa2ca41a78068813b0284095809c8143014c035800700f6104c007875b27060284461907111b633546d492b48143003c3bf875b163e4b3c93888e311ba22bc55580a103de317404d8b0c8143003c1598b28813b014c007800700d61dfc038829b24e2236c43e84131de2062c029800700f60244007877f1a9a199c2cd814d15560274007877f053649c446d887d00e232c45e78c99027a40c4ae4409d800e014c007877f053602449388071013a0b7c0508025253e049c6c240a1801e226c09f8c8281230044035c007001e01ec3238007001e00bc0278725205a0b7c060806b069256e4550927111b2407c72c881d0bc60d4c87f90c880d7199c048816700d60364007802f1356013c3bf8725205a0b7c0af8137053649c446d8899016e0ba423a82ab01410306003800f005e013c392902d05be059c333809101820f9413e815f154249c446d8899016f009403890ff0b52574461c40ab8e4a02ac130813280d7199c04880c301a609ac1c840538cce5764029828300a6099433393352bb2004492e82df0436085411d806a815b0b5c4fa89c302ea0d1a029c053232a001c007807b005e013c3bf829b24e2236480f80ad01624322056c007001e014c8ca945c80a71c9c0298e81013b003c003807b013a02b4058c159183102b60078ee319710276003811e80a7003c003807b1d7200943938667015a014c63281070c02027497187832152236c3978899016d027603d800706ae083c0eb4053800e003c65c942f004a02b4007800700f63ae439386670a32014c9718c1507ea1e0a029d5d90e4e00bc1ab928d00a60272056c00f000e01ec5ec409d801e4d64012877f015a43fc14d809d24e2146405840ad801e14b203dc2dd000e01ec056877b0cce004419193f32b1502b6017804f0e4a199c3bd87590226236480f80ad03b205cc39780fb21f905ceb3e906e81f717d401780ad09f617a4003800f0cce02443bd87590e7e0d4c65c8601004a11d485085c307a620d473f8320815b001c007811311b2407c33380ad1d361cbca2e90fc815b00bc027807100f6199c3bd87590a1e044c46d8899000e003c012863d21fe169c2d4846702be4d9436d407b80f64654aec86670ef61d64003800f01f602b41318eae81f7001caec86670ef61d64007826301f63a5a056d5d90e4e199c3bd87590226236480f88db10fa001c007826301f600940b9884b0e5e02b48ff9031274e320a056c72702e6212c39b86670ef61d6407d832d04be02b403d95d9000e42fc0be85eb136a078c0d282f3205505f6333877b0eb25764131817d06464e3a0bec77b062905ce333877b0eb2576400981a9049902b63ac96a7266a05cca37407b8e4e199c3bd87590a1e044c003807b015a01c407d80b082e74cd413285bc81f7199c3bd87590a4e57640d48013188902c646c901f11b62264007802521fe169c2339189109502b6aec86670ef6098c3ac407b800e5764333877b0eb2143c08988d9203e236c44c800f005e06a413180ad00e2009487f85a708ce4624b21401384360042003c3d7043225bc0258723005e03ec00981fd0efe4a2433381f712b2221c058826b004a09bc03d8763075200dc37794b302e6166cb2a814f216a236c46c887d203e27940be8007087207e4367417da2d6428cb0a817d151107f6391802f01f6256444383d72512004c058866703ee00944b7804b043209bc03d8763075200dc37794b30efe1ae43db830f02e608148be81fd28a5081617983d683fb45ac4d08aad0aba) (ReplayFast.packedGroup 6 0xd7c017802305be011c04c894d00ea496c13689f300fe0d3c036809100d202dc488811c80ff0d7c0be87b722a6494c391802f0046026403a925b04da27cc0c18133027a1c6c03f821101660244a13913c81331edc0f2809880ff0d7c0be87b722a6494c39182df008e008c017871b0242253403a834524b6057ca9587090e0a09b438389f3020a17d40d480b701b207b41c382cf00fe02c405c41058266060c09e817d0f6e193494d81c903a21d3c0c785cb1016046caad88b880eb0d7c0be87b722a6494c391802f05be011c011894d03060654ac2836d06de193436281a901b2041403a86f5025e0d2408a870903ad065616f802f02fa494c3db926703b6163c1b18163129a06a478640b780da02447bb806880ef342403b819480f301b404b80b680ef01dc04b807883e73544926833f060e37f20f7cfb90b4a3a2202bc18103910076010801d00ae291a0f4c4070779079e20384ec80e7101c03941e3880e0fba0eec5a30be505fe2d1817e804b170401241d98b8600920ebc5c50049072e2e38024838f11d401241c388f200920dbc47b004906d62388024835b16d401241a98c1200920cec60b004905de0bb802482e305c401241938a4a00920c5c527004906262f2802483031784012417d8bbe00920bdc1c3005d006616e8018810f1c7404341758e3a079a0abc55f02ad011e0618046814b1984052417389a648120b3c727127100161a8800482bb2464a29415b8ba643020acc1c7113d01fe2ee807e82af174c23641559d020092056c72704ca25c4b538cf9015a147437540b1816202cc1a7829d024105462bf8132827f08fc681413d827e055c09e413f8156177404e413d80a6176c04e41359d6e1e3c76540f381e60284031913300c9001e003819c8267001c670409f800e027a094c007066903ce00380f2800b001c0024121800e2ac2040c00701010426003810881cf001c07340e1800e038208fc0071051046e0038ce28227001c294410d800e3402083c0070df103ee00383dc81f3001c33140f7800e0c2207ac007172103be003939281b7001c51340d1800e32fa060c007178d02ee0038c068173001c62b40b7800e2ec2059c00716c902c60038c608157001c63e40a9800e31ca050c007164902760038b2e8137001c5624091800e2dca046c007171502160038cdc80f7001c5ea4079800e2fba03bc00716a101be0038c1e80db001c59f406b800e2b9a034c00716f901960038b1280c7001c56b4053800e3292026d0ad203e48ac85e404b8ffa056a01ac00707520ecc670821d1c0e085c1ba8192805b001c5ef401b800e2e52009d4870049004628f8024801f033411d4007805a221c0038013001e04ac64f4007800e1dfcaad802d0e4e24e400d802f002615d401a802501ee004410d8215030217d4854872f024230d201ad27111b621f4b3a801b8036004c003800f0efe00d46698c150dc223945e786f70256077201ac02d285e004a016c035005a003c5ec8035000e003c66f80350036003c4728c18805b00b4003877f006a1bdc191804b046a1dfc676404b802653f4017823503d100d61eb801b006a233c06d8012806b006c00383d700b61c8c330802d00261dfc02580bb006a0e5c2d080c3234e1ae490680768097006c1eb805b12de004c23d89d2805b04ac009401b8026006c35c8013003625bc0258025005a1c8c01783d70aba034480a404b80360f5c05c8012805b004c00d927111b621f408682df0256326446c901f11ba4e04233923b1e79006e00980070efe0d7c00d955b0dee44c44708821005a0b3c8ac804b041a3534129815100da014c179812b045e1052025c013002240e41bd907c805b001c3bf86f72ab6006c1af802f002646ac16f802d00220bd4095903912be048c14c8c2b06e25794055402d8036004c8d5910b010a006c1af8d4d2756014c8d580070efe1bdcaad925b06c200b406686850f460bcc46b402d824e004a00dc2650e4e004c0c180070efe556c37b8939226223844108cf92856006c02682df251e011c143806e803708341328271059e0b54149825104a624941b687e11ec5004e0038013005a1c8c33088870036004410c822b00960d7c19187b70b420d9432c404b800e004c01687230cc2006c0088219110e0d7c19185a1290a081a016c00f00360044009811311ba00bc3ad835f2302012c38d87a70e4e2b841108849005a4e0c6c48c65037e163c545836706ca058a025c00f00260d7c8c0801b0022044c46e875b1272012c2098d4d22162b846c280cd109207dc74093828097004c1af801b0056003c11a81b51831006e003877f0036221c37b8013005e08d40f9401b8e4a40b439289390026044c46c901f000e006c1f480b308ea178c07a87530b7e17d44ab835320b9006e012802f009e004c007801b08ce014466a80ef193d006e012811311b6226400d8c991aca062200dc23501de06b46434013805e001c3bf876300261c8c330801b2ce6238c457804b009e257c1f4802500c6019464c85f92caa4334544404b800e004c1eb8887009619844b7877f00d206dc0358c4308f626dca24406b8026221c00d876300d201ac3708079073634aa03cc013110e006c3b1806900d61b8439192530b9234aa035cd5711ca14ca034c02f000e1d8c00983d7110e006c370821900961984391896f0efe)))) (q (q (ReplayFast.packedGroup 6 0x146c2952b025602743db858f0bce077c00385e7005e163c3db8049025600c407b804f021a04f400281330eba048402681d1250201da026c0b922b21dda018c007025600bc8d589f300620134036826d0125013600391ab13e60854098403781a642ea01ac1b702ee00da013d5a50171007608d808d182a01ec084835705b60bf40758ed08037018c032913300d5003e0c180e700d20d3c90d400780a6003c04e8121000e02142ce80d0800f014c007809d000e03e43cf895f00ce024401380ab0266068c028887b215a016c068400f800e00bc3cf805301b60074007806f0696006ca178085011602ac026839927b600cc0998035011253f410696550a6e220445d86810dae02c2044c06f005a0224068404d800e003c037834b003650bc042812106460134016408b805e17c439695d7015e0484147808f01160e62047c1b509ed022e40e837d06f60bcc0644007800e01c4029875f003a23b444180c50241001e4af8006810f0a04a7e40678afe024202dc601262e16a4233866702c24cd403740518e4e0552013c51101a1001e02980ab0bb21d7c00e88ed1106001c3938051010a009c099890b01a1009e0138007043a53f2013c02d004e0342028c0ab00a602440aa857f0a26042a013c00700a61d7c00e80ab0bb223b44418511004e021404881a302a1009e05585d90ebe0a8447c890b00de1cbcb418132800f006c029875f003a02ac2ec88ed11061e843e4806700a2046c013820d29fa00b443f806f001e001a013c053015617643af801d11da220c00d806700a2046c39186610f421f2402d940529fa0ea4016810110fe009c04e405b80a602ac2ec875f003a23b4441801b00ce01443918661118623f410c805b013a001c2aa85a104aa035ca7180990e5e02146c180d080b7006c033821900a602ac2ec875f003a23b4441805102361dac391866111aa42b406d86b9001e021402d86e3036e00a2028c723005e01444ac406780a61d7c00e80ab0bb223b444188d3117604cc108808680a303441d4808e804f003c037401d803a043400e8107043a53f4013871b02aa00740428121020e00b4a14806f009b44cc0684027803a014c083802700de08742bf8091280a53f404283a9005a59541ab8324804f0074a148106803b0074099871b00a603ec013802d205a007407d80d100a61e6c042965500a217ec04581c70099014600e802b01f501363cd944d287213941d490b8804f034406d879b0e361e7402680bf24a6071c05f80d1010a045c03780a7266a12cc3a98027039101368168085022e01bc0b5872f014d007600e871b20590076068805302921c6c0428051038e3cf439780c7038e3cf43308717058e02fc34b801d096e4c1402683ca80a35954042805301a2144423f879b0bee00bc944811b02b2019c0768f4710f642b42d3846700a103b62fb80ed02ae22aa076c6250c4603b40f3887310d2572c69741599112055e43e8f48829308741824127a6aa075a08ec1890f5104562fa81ba8217068c09941058c0232f2064c5790545031e1d48156818b4d1c068401d817e071c2574007803603e409e811b03ea04cc029835f005a001c16f86610e4600748b5836d2406320404c834508ce5954042830b0359007600e87230cc2048416f835f2b4200bc179868b0dea501476489dd28ee23cc3bb409385be024a05ec1bd2a8d02ce01882eb212e07ecaf395468127579caa38348811f271c090400f809a1c8c007404d812650b404285f906be00b409580530a26173416f804d024221ec7e8400f8256003c1af82df093a011c2cd965501660a1472c878b046656e41b680bd0312023a05ec4e701de0bcc11e40b3801e59542cd8133016605c427380ef1f7e08441798f16801f50b439280bd001e0b7c0628169021601fc3c98667242e43c4271916b0e320cfc71940b98172192a062c00f018a049c2f581eb034a4abc3c940c5801e02f4a4581eb0bd627340629216817b17ac047c171011e0a1416f948f005102e653492168167003c00d409382e2062405c8093017a031c06480cb016650b450740b9a85a062405c81c30166075c2718d98817306240478285024e0bb401b81370025023e0c981b703ad003e948816d011e0b7c093800f24bd02de0f78fae816705c40c481d8816350bc4de955b0ef61ba450d94fd05ba0e642cd8164813301fc0c3807f0cc21c8c64087b70f52179c0be900900fe1ae47e7409180fe1cac0aa80b101320242058c09109f2031403f82750e5650bc3db95db0cc202cc0588697075e37fc3248c2706f24f6a059c4db0319024637e80908163087403f409980fe50bc13a80991e7a40240198021051502663958c2d038902460d9807f92be02ac03f80cf0266556c03f87b7012205f4aed4091823619540298513029101fe099809100fe084400d4091aab61bdc099811b0122195400d802d114e3b42048d4fd037e0c8c6a683651f921d848e4817a80ff046caad8133020e4b3445a88370dee1cbc048807f005a1a94003887f00de048c1798eec812353f48c093f3064608846c280950cde549c38c407f8036122c016407582fa1edc06981e5033a1934325922922b200bc92984530876056401281d90e9e1d4c38186cb04720572036c35f004601b404e82df02fa494c0b883490e1209b4014819303ad01b60be81210f6e) (q (ReplayFast.packedGroup 6 0xe142c9800b0312004c3ab803b0049004e002800b0f6a04740c4801312d2007c00d95cd005e04641a98383070a03fc17a801d041a43cc9708197033e0094287874f0746261c4a780290dae114c0f89039000a1ed400d92a312d2007ca9395750e3600143da835307060e1407f82d905820d1c4b4801f2a4e006c95181cd029600541a9883b05f60be4a6380e31bf238b407e825c802b001400d802f0232164c5dd8baf000a006c08c855d0f6a00440ba950d02b62f0a005c0050f6a0d4c1c1838501fe0044a4d82d9000a1ed41a98385070600440178119210e45bc4b4801f2a4e006c95181cd04e2413400a82f51df644d490a800b08a600840014015800a1ed41a98383052a4afc05f800500220d4c3da8383070a03fc0178119210e142400d92a312d2007ca93910f22de56541f29307209a09c4a4d8015039a164c7e780590296008c010c353291a515c3d58020804f32f42fd8bd08047531c7b0933100f9008648f8fad248a378a00fc0050f6a0d4c1c1802f0232164c1c28011003e526c68f9595002a00840e5875703160bd4933821b025d008600287b506a60e0c00f802f0232164c008802303ba1ea41c2949b01fe008416c829523aa00e414b828d04e2110468f908712d2413422980a300364a8c22c9575089a45bc0d39595039a052c15887c1016e1ef407488f1047e3712010c005005e04643da8353070a0044a4d80150b26261c0108df28047001401781190f6a0d4c1c28011003e526c00a83830b26485499b80231df6008444e4023889a1d2a010c19b0009007e00287b506a60e1400f81990042062200fc0050f6a0d4c1c2802f0232164c01d8011003e00dc0ec8021800a004400f80370f6a00bc08c801b25460d4c6fd802107060b041528969029601840118459089a114c3e080df014602dc074825710da009c015c105044e074a013d5cb1f61008e002801f0f6a0d4c1c182c10576261c3a68718804300143da835307060e1407f8011003e035c0a1803705820b541528969003657340178119254610d422081730886101477d803300420e2c1cf83a12216314c05a86710d221e9c91a81d71bf6052c3de87c101be02dc030803f03d203a442888550106096c7e3401f800a1ed41a9838503c225a400d95cd005e0e0c07f80d9003e0fdc1cc82d8803f00143da8353070a0e0c07f82d9000a25a400d95cd005e04641cc801d0ea224142268986803b00143da835307060e1417a829503424afa00ac0050f6a0d4c1c1838501fe0054017401b8362001200cc6a521ca5302008c1410009003e2fc8a8e801b04640024007806e34a2002c007005e0014099800d001e021c08d865502560d7c07b804f01ea04f4a7e820d0d45003e003800d024a53f41068323025646040178005026600ac393810f02ce051433b82ad0236556c37b801900020d4c0a994f90a7d0036003802f009e0034ae68023001e0044048802714e2001c16f812d0efa0854561401180360074003802f000a00343be8023001e5734885889d1b0202cc008401d803e008c003800d0efa573417a812d0036048c1d68ac280370034003802f000a01fc0178007001a003c07b8005009e03d4a0b81330eba048400d8031008e007200fc02f000e003400795cd02360484002804f0eae0b7c170932b003600c444e958505de01046e2822701010036003802f009e199c00695d9001e007c16f9335015a5a9c132928f025a085401a80930066402200fc00f001a007c0178023004f0484003804f000a04cc3ae8107003604f4013802d009606ec0af806f069a540446a88ab107e447c024404b8242006c09e85f500de0d34a8088d5115624fc024c0c1056601ea016c007029a048407784e702fe03cc070809f1c15009e00381211a3e53dc01381ba80470494003400f8256001a006c0070256001c0178125029a008c00f804f024201240269585001a003c0318065014204ec2fd8dae801f0144003801f00460134006802f024a012402795850242075400780ef1b7e377c05e9476801f0144003812103aa007c011804d001a00bc0279585009204f40028125029a03d4099875d0022015c0db8f03005a4eac02585fb001d00b600f8121075a0bcc0164051803e0212026c049000e00bc002804f01ea007c09080f700360214003802f000a04cc3ae8121008f075409e800711aa23b480f880d115e0644159815f017604a406081152c11006e00d80a0801b0b7c023866709ce39a468f813729160604008873909b655dc38c81d70f46003416c81f3070d012600f809d0063001c017804f0062039c0908049012e15ac054403181362064018404b826604846d78dc90102084409d80688093001c017804f01ce04f40028133024200c404b8e6f015222ac1594031800e0484017804f01ce01e409d808d0226012c159402d81a200b413d8084804f03cc037401f8062001c095813d005e163c2f387b7000a04cc3ae804f019e043407b809d003e23b4406807703a202e40138694803f007c003802f019e008c4f982e1006204ac0028133013a03dc09286670f6e163c2f3813d282e013c00880751ce201240bc83a90376075c2fa84db02c608b4105820d05e604343ae88d320f240dc4189431028e080408f401f800e04942f39253006204ac384801f0022049a00fc007005e033c01189f3003e) (ReplayFast.packedGroup 5 0x240088cd8801f0014017800b000e1bc4101801f00010026017800502320024005869b04720004008855d0026466c00c800f012a116422684530086008427392230976136c0118fa11f7a3ed407484811a4a213c43881e68047018415b86a51c7a3e947ca8fa301d200fc692886b10da1f4412b813900e50086002800b0d3608e404a800100c24cc448f84cf056e1a9471e8fa51f2a06e407481850fa21fec121813506e63d9a007c0190022165c00740198002001c7c994d70d3e008400740138012002c34d800700261cec06a84e309c2053ca6d8f8e802700142c9800b0d3608e400c4009800a002c34d8239002600342c9800900331cecb0880d5222600f416f91a700aa008c3c580190de656e2011c0050196044401d86f5019a3f6c11d916a803300140cd8d7a80131a6c003873b0ec212ec26e84e11f163e247c38009072611340f18f85083e216a009d19b00161a6c11c8001000e004400c8e6904ee00340118f931c8e24542cb8fbd012a3eb422c80432482004a011c00100c2001c00882b70d3e1a94010809529ae38f422c844d08a6488c0218f951f4a136c00980e50ff63e8c0d5924a8043001c008859708823e4200cc00b0d3608e400c800d001f1a6ca938001000e10d422081730886003c0108f930d3e3e42010c00100421a7c75f837328a500860108fc8801f003c34f8021848e35ca007c1d100223f147cf8fb31ae210547dd800f225d0066005869b047200040088095266232cc006845908a6010c009861f1f4a1a947de4013800e535c0098eb706e64392009c6a51d820dcc022400b800a002c15f8fdb00260464017959100020b340229453088200640028011000e002c4b4802f0232164c15f8fdb03a201c42ae8cbd258e336200fcf910446090412288471dfe43cc7b2400b800a001c00880371f1e034c0a78e390372017c00582a501ae030c3da83850b56004c1c181830286358c1608f93099e067c91a8dd51d0603740d7816e802b2a8c2fd8cbc801700144b4800a801f1804007400b801600540788104803b00144b482270209002e06980d70022249c005401581a6035c008892703a6002e0038f8f2b22000415f8f6b0016004c1218d6e8027001408c8d230425002e7ed8004800f001400883530f6a25a41c2838303a203fc00d801f08ce549c003800b0026074c00a82c102964cc400e4015800a00444b487b506a60e140e8801b003e119c1c180ff000e002c009801d03a6549c00a814a803b32f452b8dcb17a1005699884dd0e75004e00280110f6a0d4c1c2838301fe007c003800b00364a8c4b481cd298e0abc082400b800a1ed4017811906a6))) (q (ReplayFast.packedGroup 3 0x3c01780090022003465e91490f6a45f4003912516620dac88981c10e763f6ca0c827103360a54149844d08a611046de891f0eca004c013801d002a04ec08e8e3f23ea187c59040139c863a346ef8d6f1f3a08947dc4007800a1ed48be800f005e00348a48009197a164c0058ee50002001c00882df00aa004c1b9801906921bd40b884e700564cb41274019800a000400887b925c21bcc0528e69020610d46f694c900ba35bc2a98d028027001402a82df0f6a45f42c98fdb28a600ec37995990691003e009800f0012001c5578019233638e200cc005001e002465e802f000e15ac09d8f8d0b26275c5dc4013801e) (q (ReplayFast.packedGroup 1 0x3c017800900160044000907d06d61ed408c8969039a052c77d919b039e070465e84590006009c00a813b027e005a000c00512d200140058ee50002) (ReplayFast.packedGroup 0 0x14194801b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36768 : (runProg 6 (evenMask 217) (s36768,get4 s36768 0) p36768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h56 h63 h64 h74 h76 h84 h90 h94 h96 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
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
  have good : Claims4 f s36768 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3443,Z7840,(R u1 Z3 1)⟩,⟨(R u65 Z849 65),Z4628,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1815 u107 107),(R Z5552 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u63 Z2413 63),Z7189,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3712,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1093,(R Z4860 u76 76),Z1093,Z1093⟩,⟨Z1925,(R Z5754 u107 107),Z1925,Z1925⟩,⟨Z2586,Z7351,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z369 71),Z3885,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1366 u28 28),Z5015,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2074,Z6753,Z2074,Z2074⟩,⟨(R u117 Z2746 117),(R Z7524 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z651,Z4328,Z651,Z651⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5287,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2260,Z6860,Z2260,Z2260⟩,⟨(R Z3092 u64 64),Z7727,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3512,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R (R Z4700 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1831,Z5653,Z1831,Z1831⟩,⟨Z2472,(R Z7217 u28 28),Z2472,Z2472⟩⟩,⟨⟨Z286,Z3753,Z286,Z286⟩,⟨(R Z1127 u94 94),(R Z4883 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1957,Z5777,Z1957,Z1957⟩,⟨Z2623,Z7407,Z2623,Z2623⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z4014 u76 76) u107 107),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1393,Z5037,Z1393,Z1393⟩,⟨(R u121 Z2117 121),Z6785,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z2792 62),(R Z7578 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u74 Z691 74),Z4362,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R u65 Z1701 65),(R Z5445 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2294 u76 76),Z6883,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7747 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z974 20),(R Z4770 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1852,Z5691,Z1852,Z1852⟩,⟨Z2498,(R Z7253 u28 28),Z2498,Z2498⟩⟩,⟨⟨(R u71 Z320 71),Z3786,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z4932,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),Z5817,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2655,(R Z7452 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z514,Z4074,Z514,Z514⟩,⟨Z1490,Z5224,Z1490,Z1490⟩,⟨(R u74 Z2175 74),Z6807,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u57 Z2940 57),Z7609,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4504 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1738,(R Z5474 u107 107),Z1738,Z1738⟩,⟨(R Z2344 u125 125),Z6944,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3327,(R Z7764 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3649,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R Z4818 u76 76),Z1054,Z1054⟩,⟨Z1868,(R Z5723 u107 107),Z1868,Z1868⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7285,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3862,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4973,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u71 Z2022 71),(R (R Z5860 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u20 Z2675 20),(R Z7491 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z609,Z4114,Z609,Z609⟩,⟨(R u96 Z1581 96),Z5263,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2244,Z6837,Z2244,Z2244⟩,⟨Z3018,(R Z7649 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u96 Z787 96),Z4568,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1760,(R (R Z5529 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u126 Z2380 126),(R Z6999 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3378,Z7812,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3452,Z7851,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z4642,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,Z5559,Z1819,Z1819⟩,⟨Z2429,Z7198,Z2429,Z2429⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3718,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R (R (R Z4865 u56 56) u76 76) u120 120),Z1103,Z1103⟩,⟨Z1931,(R Z5759 u107 107),Z1931,Z1931⟩,⟨Z2598,(R Z7357 u28 28),Z2598,Z2598⟩⟩,⟨⟨(R u1 Z398 1),(R Z3974 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R Z5021 u107 107),Z1375,Z1375⟩,⟨(R Z2080 u120 120),Z6759,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u117 Z2755 117),Z7537,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z660,(R Z4334 u107 107),Z660,Z660⟩,⟨(R u96 (R Z1658 u94 94) 96),(R (R Z5295 u56 56) u120 120),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2266,Z6865,Z2266,Z2266⟩,⟨Z3105,(R Z7735 u28 28),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3522,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R Z4734 u76 76),Z943,Z943⟩,⟨Z1835,(R (R Z5660 u56 56) u120 120),Z1835,Z1835⟩,⟨Z2481,Z7224,Z2481,Z2481⟩⟩,⟨⟨Z290,Z3758,Z290,Z290⟩,⟨(R u7 Z1135 7),(R Z4889 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1965,(R Z5790 u107 107),Z1965,Z1965⟩,⟨Z2637,(R Z7413 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u74 Z484 74),(R Z4024 u76 76),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R (R Z5044 u56 56) u120 120),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R Z2131 u107 107),Z6790,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z2815 126),(R Z7588 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4386 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,Z5456,Z1712,Z1712⟩,⟨(R Z2318 u61 61),Z6909,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7751 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3603,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u20 Z982 20),(R Z4777 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1856,(R (R Z5699 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2502,Z7258,Z2502,Z2502⟩⟩,⟨⟨(R u71 Z325 71),Z3825,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z4955,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z5823,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2659,Z7465,Z2659,Z2659⟩⟩,⟨⟨(R Z540 u76 76),Z4083,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5228,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2194,Z6813,Z2194,Z2194⟩,⟨(R u57 Z2947 57),Z7616,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4524,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,Z5482,Z1743,Z1743⟩,⟨Z2348,Z6956,Z2348,Z2348⟩,⟨Z3339,(R Z7768 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3663,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1062 117),(R Z4839 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1893,(R (R Z5729 u56 56) u120 120),Z1893,Z1893⟩,⟨(R u121 Z2547 121),Z7294,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3868,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R (R Z4999 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2045,Z6281,Z2045,Z2045⟩,⟨(R u20 Z2682 20),Z7497,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z628,Z4211,Z628,Z628⟩,⟨Z1590,Z5269,Z1590,Z1590⟩,⟨Z2248,(R Z6842 u28 28),Z2248,Z2248⟩,⟨(R u57 Z3022 57),(R Z7693 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z799,(R (R Z4580 u56 56) u120 120),Z799,Z799⟩,⟨Z1764,Z5536,Z1764,Z1764⟩,⟨(R u126 Z2388 126),Z7018,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,Z7819,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3470,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z877 20),(R (R Z4663 u56 56) u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1823,Z5564,Z1823,Z1823⟩,⟨(R (R Z2450 u107 107) u127 127),Z7203,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3727,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1109,(R (R Z4870 u76 76) u107 107),Z1109,Z1109⟩,⟨Z1940,(R (R Z5765 u56 56) u120 120),Z1940,Z1940⟩,⟨(R Z2607 u122 122),Z7367,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z3990 u76 76),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1384,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1384,Z1384⟩,⟨(R u57 Z2086 57),(R Z6769 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7550,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z676,Z4342,Z676,Z676⟩,⟨(R u1 Z1668 1),Z5301,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2280,Z6874,Z2280,Z2280⟩,⟨(R Z3118 u122 122),(R Z7739 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,(R Z4741 u76 76),Z961,Z961⟩,⟨Z1839,Z5670,Z1839,Z1839⟩,⟨Z2487,Z7241,Z2487,Z2487⟩⟩,⟨⟨Z294,Z3763,Z294,Z294⟩,⟨(R u7 Z1143 7),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1972,(R Z5796 u107 107),Z1972,Z1972⟩,⟨Z2644,Z7421,Z2644,Z2644⟩⟩,⟨⟨Z493,(R (R (R Z4038 u56 56) u76 76) u120 120),Z493,Z493⟩,⟨Z1461,Z5208,Z1461,Z1461⟩,⟨(R Z2159 u10 10),(R Z6796 u28 28),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u63 Z2842 63),(R Z7592 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4411 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,Z5462,Z1726,Z1726⟩,⟨Z2323,Z6915,Z2323,Z2323⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7756 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4802 u76 76),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1860,Z5711,Z1860,Z1860⟩,⟨Z2506,Z7267,Z2506,Z2506⟩⟩,⟨⟨(R u71 Z329 71),Z3837,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z1183 20),Z4960,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u71 Z2007 71),(R (R Z5835 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2663,Z7479,Z2663,Z2663⟩⟩,⟨⟨(R Z545 u107 107),Z4092,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1521 u26 26) u32 32),Z5233,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2206,Z6817,Z2206,Z2206⟩,⟨(R u121 Z2957 121),Z7625,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z758,(R (R Z4543 u56 56) u120 120),Z758,Z758⟩,⟨Z1750,Z5489,Z1750,Z1750⟩,⟨(R u62 Z2358 62),Z6980,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3353,Z7787,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3689,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1076,(R (R (R Z4846 u56 56) u76 76) u120 120),Z1076,Z1076⟩,⟨Z1902,(R (R Z5735 u56 56) u120 120),Z1902,Z1902⟩,⟨Z2560,Z7308,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z361 71),Z3876,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5005,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R Z2055 u56 56),Z6723,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2700,Z7503,Z2700,Z2700⟩⟩,⟨⟨Z635,(R Z4218 u107 107),Z635,Z635⟩,⟨(R u96 Z1639 96),(R (R Z5274 u56 56) u120 120),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2252,(R Z6846 u28 28),Z2252,Z2252⟩,⟨(R u57 Z3032 57),Z7705,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z811,(R Z4594 u107 107),Z811,Z811⟩,⟨Z1788,(R Z5542 u107 107),Z1788,Z1788⟩,⟨(R u126 Z2394 126),Z7029,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3422,Z7824,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z899 90),(R (R Z4683 u56 56) u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1827,(R (R Z5574 u56 56) u120 120),Z1827,Z1827⟩,⟨Z2454,Z7210,Z2454,Z2454⟩⟩,⟨⟨Z268,Z3735,Z268,Z268⟩,⟨Z1121,(R Z4876 u76 76),Z1121,Z1121⟩,⟨Z1953,(R (R Z5771 u56 56) u120 120),Z1953,Z1953⟩,⟨(R Z2612 u122 122),Z7393,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4006 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,Z5031,Z1389,Z1389⟩,⟨(R u57 Z2095 57),Z6779,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7562,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z682,Z4350,Z682,Z682⟩,⟨(R u65 Z1694 65),Z5424,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6878,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R Z3123 u122 122),(R Z7743 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z3574,Z35,Z35⟩,⟨(R Z968 u84 84),(R Z4745 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1848,(R Z5678 u107 107),Z1848,Z1848⟩,⟨Z2491,(R Z7248 u28 28),Z2491,Z2491⟩⟩,⟨⟨(R u7 Z306 7),Z3778,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R Z4928 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1976,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1976,Z1976⟩,⟨Z2648,(R Z7448 u28 28),Z2648,Z2648⟩⟩,⟨⟨Z500,Z4056,Z500,Z500⟩,⟨(R Z1473 u61 61),Z5215,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2164,Z6802,Z2164,Z2164⟩,⟨(R u117 Z2864 117),(R Z7596 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z723 7),Z4484,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1733,Z5468,Z1733,Z1733⟩,⟨Z2334,(R Z6922 u28 28),Z2334,Z2334⟩,⟨Z3317,(R Z7760 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1046 u53 53),(R (R (R Z4810 u56 56) u76 76) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1864,(R Z5717 u107 107),Z1864,Z1864⟩,⟨(R u57 Z2516 57),Z7275,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z333 71),Z3858,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4968,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2016 71),(R (R Z5844 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2668,Z7484,Z2668,Z2668⟩⟩,⟨⟨Z564,Z4100,Z564,Z564⟩,⟨(R u63 Z1571 63),(R Z5259 u107 107),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2213,(R Z6829 u28 28),Z2213,Z2213⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7631,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z779 u32 32),Z4558,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1755,(R (R Z5496 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u62 Z2365 62),(R Z6995 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3372,Z7801,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3696,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1084,(R Z4853 u76 76),Z1084,Z1084⟩,⟨(R u117 Z1911 117),Z5741,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2581,Z7332,Z2581,Z2581⟩⟩,⟨⟨(R u71 Z365 71),Z3880,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1358,Z5010,Z1358,Z1358⟩,⟨Z2061,Z6729,Z2061,Z2061⟩,⟨(R (R Z2715 u84 84) u120 120),Z7515,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z646,Z4232,Z646,Z646⟩,⟨(R u96 Z1649 96),(R Z5279 u107 107),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2256,Z6856,Z2256,Z2256⟩,⟨(R u121 Z3048 121),Z7714,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,Z5546,Z1794,Z1794⟩,⟨(R u63 Z2404 63),(R Z7178 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3430,Z7828,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3446,Z7843,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z4637 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1816 u107 107),(R Z5553 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u63 Z2418 63),(R Z7192 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨Z194,Z3713,Z194,Z194⟩,⟨Z1098,(R Z4861 u76 76),Z1098,Z1098⟩,⟨Z1927,(R Z5755 u107 107),Z1927,Z1927⟩,⟨Z2589,(R Z7353 u28 28),Z2589,Z2589⟩⟩,⟨⟨(R u71 Z370 71),Z3886,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1369,Z5016,Z1369,Z1369⟩,⟨(R Z2077 u120 120),(R Z6754 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u117 Z2748 117),(R Z7526 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z652,Z4330,Z652,Z652⟩,⟨(R u96 (R Z1654 u94 94) 96),(R (R Z5289 u56 56) u120 120),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2261,Z6861,Z2261,Z2261⟩,⟨(R (R Z3093 u28 28) u64 64),Z7728,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3517,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R (R Z4722 u56 56) u120 120),Z917,Z917⟩,⟨Z1832,(R Z5654 u107 107),Z1832,Z1832⟩,⟨(R Z2475 u64 64),Z7219,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z287,Z3754,Z287,Z287⟩,⟨(R Z1128 u94 94),(R Z4884 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1961,(R (R Z5780 u56 56) u120 120),Z1961,Z1961⟩,⟨Z2626,Z7408,Z2626,Z2626⟩⟩,⟨⟨(R u74 Z473 74),(R Z4018 u76 76),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R (R Z5039 u56 56) u120 120),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u121 Z2119 121),Z6786,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7581,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u74 Z696 74),Z4378,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u65 Z1703 65),(R (R Z5451 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2295,Z6903,Z2295,Z2295⟩,⟨(R u126 Z3201 126),(R Z7748 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z976 20),(R Z4773 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1853,Z5693,Z1853,Z1853⟩,⟨Z2499,(R Z7254 u28 28),Z2499,Z2499⟩⟩,⟨⟨(R u71 Z321 71),Z3789,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R (R Z4934 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),Z5818,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2656,Z7459,Z2656,Z2656⟩⟩,⟨⟨Z515,Z4078,Z515,Z515⟩,⟨(R (R Z1495 u94 94) u125 125),Z5225,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u74 Z2177 74),(R Z6808 u28 28),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u57 Z2941 57),Z7613,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4514,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1739,(R Z5475 u107 107),Z1739,Z1739⟩,⟨(R Z2345 u125 125),Z6946,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3328,(R Z7765 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3651,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1056 117),(R Z4819 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1869,Z5725,Z1869,Z1869⟩,⟨(R u121 Z2541 121),Z7287,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3863,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4974,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u71 Z2023 71),(R (R Z5866 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u20 Z2676 20),Z7492,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z620,Z4195,Z620,Z620⟩,⟨(R u96 Z1582 96),(R (R Z5265 u56 56) u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2245,(R Z6839 u28 28),Z2245,Z2245⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7650 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z788,Z4570,Z788,Z788⟩,⟨Z1761,Z5532,Z1761,Z1761⟩,⟨(R u126 Z2382 126),(R Z7000 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3380,Z7813,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3454,Z7852,(R u1 Z11 1)⟩,⟨Z859,Z4652,Z859,Z859⟩,⟨Z1820,Z5560,Z1820,Z1820⟩,⟨Z2431,Z7199,Z2431,Z2431⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3719,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z4866 u76 76),Z1105,Z1105⟩,⟨Z1936,Z5761,Z1936,Z1936⟩,⟨Z2599,(R Z7358 u28 28),Z2599,Z2599⟩⟩,⟨⟨(R u1 Z401 1),(R Z3976 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1378,(R Z5022 u107 107),Z1378,Z1378⟩,⟨(R Z2081 u120 120),Z6760,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u117 Z2758 117),Z7541,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z666,(R Z4335 u107 107),Z666,Z666⟩,⟨Z1659,Z5296,Z1659,Z1659⟩,⟨Z2267,Z6866,Z2267,Z2267⟩,⟨Z3114,(R Z7736 u28 28),Z3114,Z3114⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3524,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z954,(R Z4736 u76 76),Z954,Z954⟩,⟨Z1836,(R Z5663 u107 107),Z1836,Z1836⟩,⟨Z2482,Z7225,Z2482,Z2482⟩⟩,⟨⟨Z291,Z3759,Z291,Z291⟩,⟨(R u7 Z1137 7),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1966,(R Z5791 u107 107),Z1966,Z1966⟩,⟨Z2640,Z7418,Z2640,Z2640⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4026 u76 76),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1447,Z5045,Z1447,Z1447⟩,⟨Z2136,Z6791,Z2136,Z2136⟩,⟨(R u126 Z2816 126),(R Z7589 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4390,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1718,Z5457,Z1718,Z1718⟩,⟨(R Z2319 u61 61),Z6911,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u63 Z3231 63),(R Z7752 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3611,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z983 20),(R Z4778 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1857,(R (R Z5705 u56 56) u120 120),Z1857,Z1857⟩,⟨Z2503,Z7262,Z2503,Z2503⟩⟩,⟨⟨(R u71 Z326 71),Z3830,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),Z4956,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),(R (R Z5825 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2660,Z7470,Z2660,Z2660⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4084,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u62 Z1509 62),Z5229,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2196,Z6814,Z2196,Z2196⟩,⟨(R (R u57 Z2948 57) u61 61),Z7621,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z748 71),Z4528,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1744,(R (R Z5485 u56 56) u120 120),Z1744,Z1744⟩,⟨(R u62 Z2351 62),Z6957,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3341,Z7774,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3665,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1064 117),(R (R Z4840 u76 76) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1894 u53 53),Z5730,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2548 121),(R Z7297 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3873,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),Z5002,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2052,(R Z6409 u28 28),Z2052,Z2052⟩,⟨(R u20 Z2686 20),Z7498,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z629,Z4212,Z629,Z629⟩,⟨(R Z1605 u127 127),Z5270,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2249,(R Z6843 u28 28),Z2249,Z2249⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7694 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u96 Z800 96),Z4582,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1765,Z5537,Z1765,Z1765⟩,⟨(R u126 Z2390 126),Z7020,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,Z7820,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3471,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z880 20),(R (R Z4664 u56 56) u120 120),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1824,Z5566,Z1824,Z1824⟩,⟨(R Z2451 u127 127),Z7204,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3729,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R (R Z4871 u76 76) u107 107),Z1114,Z1114⟩,⟨Z1942,Z5766,Z1942,Z1942⟩,⟨(R Z2608 u122 122),Z7381,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z3992 u76 76),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1385,(R Z5027 u107 107),Z1385,Z1385⟩,⟨(R u57 Z2089 57),Z6772,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7557,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R Z677 u10 10),Z4343,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u1 Z1672 1),(R (R Z5304 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2282,Z6875,Z2282,Z2282⟩,⟨(R Z3119 u122 122),(R Z7740 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3533,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R (R Z4742 u76 76) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1845,(R Z5672 u107 107),Z1845,Z1845⟩,⟨Z2488,Z7244,Z2488,Z2488⟩⟩,⟨⟨Z295,Z3764,Z295,Z295⟩,⟨(R u7 Z1145 7),Z4922,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1973,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1973,Z1973⟩,⟨Z2645,Z7442,Z2645,Z2645⟩⟩,⟨⟨Z496,(R (R (R Z4039 u56 56) u76 76) u120 120),Z496,Z496⟩,⟨(R Z1469 u61 61),Z5211,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2160 u10 10),Z6797,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u63 Z2843 63),(R Z7593 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4412 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,Z5465,Z1729,Z1729⟩,⟨Z2325,Z6918,Z2325,Z2325⟩,⟨(R u126 Z3302 126),(R Z7757 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4805 u76 76),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1861,Z5712,Z1861,Z1861⟩,⟨Z2507,Z7269,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z330 71),Z3839,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1206 u32 32) u56 56),Z4961,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u71 Z2010 71),Z5838,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2664,Z7480,Z2664,Z2664⟩⟩,⟨⟨Z551,Z4095,Z551,Z551⟩,⟨Z1553,(R (R Z5255 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2207,(R Z6819 u28 28),Z2207,Z2207⟩,⟨(R u121 Z2961 121),Z7627,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z762,Z4546,Z762,Z762⟩,⟨Z1751,(R (R Z5491 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u62 Z2360 62),Z6990,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3355,Z7798,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z163,Z3690,Z163,Z163⟩,⟨Z1077,(R Z4847 u76 76),Z1077,Z1077⟩,⟨(R u117 Z1903 117),Z5736,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2566,Z7309,Z2566,Z2566⟩⟩,⟨⟨(R u71 Z362 71),Z3877,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5006,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R Z2056 u56 56),Z6724,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2706,Z7510,Z2706,Z2706⟩⟩,⟨⟨Z637,(R Z4220 u107 107),Z637,Z637⟩,⟨(R u96 Z1640 96),Z5275,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2253,(R Z6847 u28 28),Z2253,Z2253⟩,⟨(R u57 Z3033 57),Z7708,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4598 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,Z5543,Z1790,Z1790⟩,⟨Z2396,Z7031,Z2396,Z2396⟩,⟨Z3424,Z7825,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z907 90),(R (R Z4684 u56 56) u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1828,Z5575,Z1828,Z1828⟩,⟨Z2459,Z7211,Z2459,Z2459⟩⟩,⟨⟨Z269,Z3737,Z269,Z269⟩,⟨(R Z1123 u94 94),(R Z4878 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1954,Z5772,Z1954,Z1954⟩,⟨Z2613,Z7398,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z428 65),(R Z4008 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,(R (R Z5033 u56 56) u120 120),Z1390,Z1390⟩,⟨(R u57 Z2097 57),Z6780,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2772,Z7564,Z2772,Z2772⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z4358 u56 56) u120 120),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u65 Z1695 65),Z5429,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6879,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u62 Z3191 62),(R Z7744 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R (R (R Z4748 u56 56) u76 76) u120 120),Z969,Z969⟩,⟨Z1849,Z5680,Z1849,Z1849⟩,⟨Z2493,(R Z7249 u28 28),Z2493,Z2493⟩⟩,⟨⟨(R u7 Z317 7),Z3780,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z4929,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,(R Z5805 u107 107),Z1977,Z1977⟩,⟨Z2649,(R Z7449 u28 28),Z2649,Z2649⟩⟩,⟨⟨Z503,Z4062,Z503,Z503⟩,⟨Z1484,Z5216,Z1484,Z1484⟩,⟨(R u74 Z2166 74),Z6803,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7603,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z725 7),Z4486,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1734,(R (R Z5470 u56 56) u120 120),Z1734,Z1734⟩,⟨Z2336,Z6926,Z2336,Z2336⟩,⟨Z3319,(R Z7761 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨(R Z1047 u53 53),(R Z4811 u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1865,(R Z5718 u107 107),Z1865,Z1865⟩,⟨(R u57 Z2521 57),Z7278,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z334,Z3859,Z334,Z334⟩,⟨(R u57 Z1248 57),Z4969,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2018 71),Z5845,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2669,Z7488,Z2669,Z2669⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R Z4110 u56 56) u120 120),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u63 Z1572 63),Z5260,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2214,Z6832,Z2214,Z2214⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7632,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z780,Z4560,Z780,Z780⟩,⟨Z1757,Z5497,Z1757,Z1757⟩,⟨(R u62 Z2367 62),(R Z6996 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3373,Z7808,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3707,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1086,(R (R (R Z4856 u56 56) u76 76) u120 120),Z1086,Z1086⟩,⟨(R u117 Z1914 117),(R (R Z5744 u56 56) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2582,(R Z7333 u28 28),Z2582,Z2582⟩⟩,⟨⟨(R u71 Z366 71),Z3881,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1362 u28 28),(R Z5012 u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2067,Z6748,Z2067,Z2067⟩,⟨(R Z2716 u84 84),Z7518,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z647,(R (R Z4243 u56 56) u120 120),Z647,Z647⟩,⟨(R u96 Z1650 96),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2257,Z6857,Z2257,Z2257⟩,⟨(R u121 Z3059 121),Z7716,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,(R (R Z5548 u56 56) u120 120),Z1797,Z1797⟩,⟨(R u63 Z2407 63),Z7179,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3437,Z7830,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3449,Z7844,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R Z4639 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u107 107),(R (R (R Z5556 u56 56) u107 107) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2420 63),Z7195,(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3715,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1101,(R Z4862 u76 76),Z1101,Z1101⟩,⟨Z1928,(R Z5756 u107 107),Z1928,Z1928⟩,⟨Z2590,(R Z7354 u28 28),Z2590,Z2590⟩⟩,⟨⟨Z386,(R Z3895 u76 76),Z386,Z386⟩,⟨Z1372,(R (R Z5018 u56 56) u120 120),Z1372,Z1372⟩,⟨Z2078,Z6756,Z2078,Z2078⟩,⟨(R u117 Z2749 117),(R Z7528 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z654,Z4331,Z654,Z654⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5292,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2262,Z6863,Z2262,Z2262⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7733 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z922 20),(R (R Z4723 u56 56) u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1833,Z5656,Z1833,Z1833⟩,⟨(R Z2477 u64 64),Z7220,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z288,Z3756,Z288,Z288⟩,⟨Z1129,(R (R (R Z4886 u56 56) u76 76) u120 120),Z1129,Z1129⟩,⟨Z1962,(R (R Z5786 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2632,Z7409,Z2632,Z2632⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4020 u76 76),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u90 Z1424 90),Z5040,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u121 Z2126 121),Z6788,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7584,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R Z702 u94 94),Z4380,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1704 65),Z5452,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2310,Z6904,Z2310,Z2310⟩,⟨(R u126 Z3202 126),(R Z7749 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z977 20),(R Z4774 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1854,(R (R Z5695 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2500,(R Z7255 u28 28),Z2500,Z2500⟩⟩,⟨⟨(R u71 Z322 71),Z3818,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z4935,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),(R (R Z5820 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2657,Z7461,Z2657,Z2657⟩⟩,⟨⟨Z518,Z4080,Z518,Z518⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5226 u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u74 Z2180 74),Z6810,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u57 Z2945 57),Z7614,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4516,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1740,(R (R (R Z5478 u56 56) u107 107) u120 120),Z1740,Z1740⟩,⟨(R Z2346 u125 125),(R Z6949 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3333,(R Z7766 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3656,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1058 117),(R (R (R Z4823 u56 56) u76 76) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1870,Z5726,Z1870,Z1870⟩,⟨(R u121 Z2542 121),Z7288,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3864,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),(R (R Z4976 u56 56) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2030,Z6001,Z2030,Z2030⟩,⟨Z2680,Z7494,Z2680,Z2680⟩⟩,⟨⟨Z621,Z4196,Z621,Z621⟩,⟨(R u96 Z1584 96),Z5266,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2246,(R Z6840 u28 28),Z2246,Z2246⟩,⟨(R u57 Z3020 57),(R Z7688 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u96 Z794 96),(R (R Z4578 u56 56) u120 120),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1762,Z5534,Z1762,Z1762⟩,⟨(R u126 Z2384 126),Z7011,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3382,Z7815,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,Z4654,Z864,Z864⟩,⟨Z1821,Z5561,Z1821,Z1821⟩,⟨(R (R Z2448 u107 107) u127 127),Z7200,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3722,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,(R (R Z4868 u76 76) u107 107),Z1106,Z1106⟩,⟨Z1937,Z5762,Z1937,Z1937⟩,⟨Z2602,(R Z7359 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u1 Z402 1),(R Z3982 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1379,(R Z5023 u107 107),Z1379,Z1379⟩,⟨(R Z2082 u120 120),Z6761,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u117 Z2761 117),Z7547,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z667,Z4338,Z667,Z667⟩,⟨(R u1 Z1663 1),Z5298,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2268,Z6867,Z2268,Z2268⟩,⟨Z3116,(R Z7737 u28 28),Z3116,Z3116⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3525,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z956,(R Z4739 u76 76),Z956,Z956⟩,⟨Z1837,Z5665,Z1837,Z1837⟩,⟨Z2485,(R Z7228 u28 28),Z2485,Z2485⟩⟩,⟨⟨Z292,Z3760,Z292,Z292⟩,⟨(R u7 Z1139 7),(R Z4892 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1969,(R (R (R Z5793 u56 56) u107 107) u120 120),Z1969,Z1969⟩,⟨Z2642,Z7419,Z2642,Z2642⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4030 u76 76),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1450,(R (R Z5048 u56 56) u120 120),Z1450,Z1450⟩,⟨Z2147,Z6793,Z2147,Z2147⟩,⟨(R u126 Z2818 126),(R Z7590 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4392,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1720,Z5458,Z1720,Z1720⟩,⟨(R Z2320 u61 61),Z6912,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7753 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z986 20),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1858,Z5709,Z1858,Z1858⟩,⟨Z2504,Z7265,Z2504,Z2504⟩⟩,⟨⟨(R u71 Z327 71),Z3833,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z4958,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),Z5826,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2661,Z7471,Z2661,Z2661⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4086 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u62 Z1510 62),Z5230,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2198,Z6815,Z2198,Z2198⟩,⟨(R u121 Z2955 121),Z7623,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4532,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1746,Z5486,Z1746,Z1746⟩,⟨(R u62 Z2354 62),(R Z6961 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3351,Z7778,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3670,Z141,Z141⟩,⟨(R u117 Z1067 117),(R Z4841 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1899,Z5732,Z1899,Z1899⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7304,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3874,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z5003 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2053 u56 56),Z6714,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2694,Z7499,Z2694,Z2694⟩⟩,⟨⟨Z631,Z4215,Z631,Z631⟩,⟨(R u96 Z1637 96),Z5271,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2250,(R Z6844 u28 28),Z2250,Z2250⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7695 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4590 u107 107),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1782,(R (R Z5539 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u126 Z2391 126),Z7024,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3388,Z7822,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3472,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z895 90),Z4665,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1825,(R (R Z5569 u56 56) u120 120),Z1825,Z1825⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7205 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩⟩,⟨⟨Z247,Z3732,Z247,Z247⟩,⟨Z1115,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z1115,Z1115⟩,⟨Z1949,Z5768,Z1949,Z1949⟩,⟨(R Z2610 u122 122),Z7390,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z3994 u76 76),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1387,Z5029,Z1387,Z1387⟩,⟨(R u57 Z2091 57),Z6774,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7559,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R Z678 u10 10),Z4344,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u65 Z1689 65),(R (R Z5310 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2285,Z6876,Z2285,Z2285⟩,⟨(R Z3120 u122 122),(R Z7741 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R Z4743 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1846,(R Z5673 u107 107),Z1846,Z1846⟩,⟨Z2489,Z7245,Z2489,Z2489⟩⟩,⟨⟨Z296,Z3775,Z296,Z296⟩,⟨(R u7 Z1146 7),Z4926,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1974,(R Z5800 u107 107),Z1974,Z1974⟩,⟨Z2646,(R Z7445 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z497,(R (R (R Z4040 u56 56) u76 76) u120 120),Z497,Z497⟩,⟨(R Z1470 u61 61),Z5212,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2161 u10 10),Z6799,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7594 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z720 7),Z4414,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1731,Z5466,Z1731,Z1731⟩,⟨Z2330,Z6920,Z2330,Z2330⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7758 u28 28),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3635,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1023,(R Z4807 u76 76),Z1023,Z1023⟩,⟨Z1862,(R (R Z5714 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u57 Z2509 57),Z7270,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z331 71),Z3840,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 Z1210 96),(R (R Z4963 u56 56) u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u71 Z2012 71),(R (R Z5840 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2665,Z7481,Z2665,Z2665⟩⟩,⟨⟨Z553,Z4097,Z553,Z553⟩,⟨Z1564,Z5256,Z1564,Z1564⟩,⟨Z2210,Z6824,Z2210,Z2210⟩,⟨(R u121 Z2962 121),Z7628,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z771,(R Z4554 u107 107),Z771,Z771⟩,⟨Z1752,Z5492,Z1752,Z1752⟩,⟨(R u62 Z2362 62),(R Z6992 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3357,Z7799,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z180,Z3691,Z180,Z180⟩,⟨Z1079,(R Z4849 u76 76),Z1079,Z1079⟩,⟨(R u117 Z1905 117),Z5738,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2576,(R Z7322 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z363 71),Z3878,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5007,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2057,Z6725,Z2057,Z2057⟩,⟨(R Z2713 u120 120),(R Z7512 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z641,Z4224,Z641,Z641⟩,⟨(R u96 Z1641 96),(R Z5277 u107 107),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2254,Z6852,Z2254,Z2254⟩,⟨(R u57 Z3034 57),Z7710,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4602 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,Z5544,Z1791,Z1791⟩,⟨Z2401,Z7034,Z2401,Z2401⟩,⟨Z3425,Z7826,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z908 90),(R (R Z4698 u56 56) u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1829,(R (R Z5578 u56 56) u120 120),Z1829,Z1829⟩,⟨Z2461,Z7213,Z2461,Z2461⟩⟩,⟨⟨Z270,Z3739,Z270,Z270⟩,⟨(R Z1124 u94 94),(R (R (R Z4880 u56 56) u76 76) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1955,Z5774,Z1955,Z1955⟩,⟨Z2619,Z7400,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z430 65),(R Z4010 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,Z5034,Z1391,Z1391⟩,⟨(R u57 Z2099 57),Z6782,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 Z2789 62),Z7566,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u74 Z685 74),(R (R Z4359 u56 56) u120 120),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u65 Z1698 65),Z5443,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6880,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u62 Z3192 62),(R Z7745 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z971 20),(R Z4749 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1850,(R (R Z5684 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2495,(R Z7250 u28 28),Z2495,Z2495⟩⟩,⟨⟨(R u71 Z318 71),Z3782,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z4930,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2651,(R Z7450 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z509,Z4064,Z509,Z509⟩,⟨Z1485,(R (R Z5219 u56 56) u120 120),Z1485,Z1485⟩,⟨(R u74 Z2171 74),Z6804,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u57 Z2936 57),Z7605,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4494,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1735,Z5471,Z1735,Z1735⟩,⟨Z2339,(R Z6936 u28 28),Z2339,Z2339⟩,⟨Z3321,(R Z7762 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3645,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u53 53),(R Z4815 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1866,(R Z5719 u107 107),Z1866,Z1866⟩,⟨(R u57 Z2522 57),Z7283,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3860,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4971,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u71 Z2019 71),(R (R Z5850 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u20 Z2670 20),Z7489,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R (R Z4111 u56 56) u120 120),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨(R Z1574 u32 32),Z5261,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2242,Z6834,Z2242,Z2242⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7641,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z782 u32 32),Z4562,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1758,(R (R Z5500 u56 56) u120 120),Z1758,Z1758⟩,⟨(R u62 Z2368 62),(R Z6997 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3375,Z7809,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3708,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1088,(R Z4857 u76 76),Z1088,Z1088⟩,⟨Z1919,(R (R Z5750 u56 56) u120 120),Z1919,Z1919⟩,⟨Z2584,Z7341,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z367 71),Z3882,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1363 u28 28),Z5013,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2069,Z6750,Z2069,Z2069⟩,⟨(R (R Z2717 u84 84) u120 120),Z7520,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z649,(R (R Z4244 u56 56) u120 120),Z649,Z649⟩,⟨(R u96 Z1651 96),(R Z5283 u107 107),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2258,Z6858,Z2258,Z2258⟩,⟨(R (R Z3069 u107 107) u127 127),Z7723,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4614 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u107 107),Z5549,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u63 Z2409 63),Z7184,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3439,Z7831,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,Z7849,(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R Z4640 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R Z5557 u107 107),Z1818,Z1818⟩,⟨Z2423,Z7197,Z2423,Z2423⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3716,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1102,(R Z4863 u76 76),Z1102,Z1102⟩,⟨Z1929,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1929,Z1929⟩,⟨Z2596,(R Z7356 u28 28),Z2596,Z2596⟩⟩,⟨⟨Z387,(R Z3939 u107 107),Z387,Z387⟩,⟨Z1374,Z5019,Z1374,Z1374⟩,⟨(R Z2079 u120 120),Z6757,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u117 Z2752 117),(R Z7529 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z655,Z4332,Z655,Z655⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5293,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2264,Z6864,Z2264,Z2264⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7734 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3521,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z926 20),(R (R Z4724 u56 56) u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1834,Z5657,Z1834,Z1834⟩,⟨(R Z2480 u64 64),Z7223,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z289,Z3757,Z289,Z289⟩,⟨(R u7 Z1132 7),(R Z4887 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1963,(R Z5789 u107 107),Z1963,Z1963⟩,⟨Z2635,Z7412,Z2635,Z2635⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4022 u76 76),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u96 Z1427 96),Z5042,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u121 Z2128 121),Z6789,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7586,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z705,Z4382,Z705,Z705⟩,⟨Z1706,Z5454,Z1706,Z1706⟩,⟨(R Z2316 u61 61),(R Z6907 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3207 126),(R Z7750 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3598,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z980 20),(R (R Z4775 u76 76) u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1855,Z5696,Z1855,Z1855⟩,⟨Z2501,(R Z7256 u28 28),Z2501,Z2501⟩⟩,⟨⟨(R u71 Z324 71),Z3823,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),Z4952,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),Z5821,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2658,Z7463,Z2658,Z2658⟩⟩,⟨⟨Z519,Z4081,Z519,Z519⟩,⟨(R (R Z1497 u94 94) u125 125),Z5227,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2183 u122 122),Z6811,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2946 57),Z7615,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4518 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1741,(R Z5479 u107 107),Z1741,Z1741⟩,⟨(R Z2347 u125 125),Z6953,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3337,(R Z7767 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3661,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1060,(R Z4824 u76 76),Z1060,Z1060⟩,⟨Z1871,Z5727,Z1871,Z1871⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7290,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3866,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),Z4977,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2041,Z6245,Z2041,Z2041⟩,⟨(R u20 Z2681 20),Z7496,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z625,Z4209,Z625,Z625⟩,⟨(R u96 Z1585 96),(R Z5268 u107 107),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2247,(R Z6841 u28 28),Z2247,Z2247⟩,⟨(R u57 Z3021 57),(R Z7690 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u96 Z798 96),(R (R Z4579 u56 56) u120 120),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1763,Z5535,Z1763,Z1763⟩,⟨(R u126 Z2386 126),Z7014,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3384,Z7818,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3469,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z868 20),(R (R Z4662 u56 56) u120 120),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1822,(R (R Z5563 u56 56) u120 120),Z1822,Z1822⟩,⟨(R Z2449 u107 107),Z7202,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3725,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R (R Z4869 u76 76) u107 107),Z1108,Z1108⟩,⟨Z1939,Z5763,Z1939,Z1939⟩,⟨Z2605,(R Z7360 u28 28),Z2605,Z2605⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z3984 u76 76),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1381,(R Z5024 u107 107),Z1381,Z1381⟩,⟨Z2083,Z6762,Z2083,Z2083⟩,⟨(R u117 Z2764 117),Z7548,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z675 u10 10),Z4340,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u1 Z1666 1),(R (R Z5300 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2279,Z6869,Z2279,Z2279⟩,⟨Z3117,(R Z7738 u28 28),Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3528,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R Z4740 u76 76),Z958,Z958⟩,⟨Z1838,(R (R Z5669 u56 56) u120 120),Z1838,Z1838⟩,⟨Z2486,(R Z7238 u28 28),Z2486,Z2486⟩⟩,⟨⟨Z293,Z3762,Z293,Z293⟩,⟨(R u7 Z1141 7),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1971,(R Z5794 u107 107),Z1971,Z1971⟩,⟨Z2643,Z7420,Z2643,Z2643⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R (R Z4037 u56 56) u76 76) u120 120),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1459,(R (R Z5054 u56 56) u120 120),Z1459,Z1459⟩,⟨Z2157,Z6795,Z2157,Z2157⟩,⟨Z2825,(R Z7591 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z714 7),Z4398,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,(R (R Z5461 u56 56) u120 120),Z1723,Z1723⟩,⟨(R Z2321 u61 61),Z6914,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7754 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3620,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u20 Z989 20),(R Z4782 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1859,Z5710,Z1859,Z1859⟩,⟨Z2505,Z7266,Z2505,Z2505⟩⟩,⟨⟨(R u71 Z328 71),Z3835,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z4959,Z1182,Z1182⟩,⟨(R u7 Z1997 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2662,Z7472,Z2662,Z2662⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4090,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u62 Z1520 62),(R (R Z5232 u56 56) u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2200,Z6816,Z2200,Z2200⟩,⟨(R u121 Z2956 121),Z7624,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4542 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1749,Z5488,Z1749,Z1749⟩,⟨(R u62 Z2356 62),Z6976,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3352,Z7780,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3677,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1070,(R Z4842 u76 76),Z1070,Z1070⟩,⟨(R u117 Z1900 117),Z5733,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7305,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3875,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5004,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R Z2054 u56 56),(R Z6721 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2695,Z7500,Z2695,Z2695⟩⟩,⟨⟨Z632,Z4216,Z632,Z632⟩,⟨(R u96 Z1638 96),Z5272,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2251,(R Z6845 u28 28),Z2251,Z2251⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7696 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z806 u76 76),(R Z4592 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1787,Z5540,Z1787,Z1787⟩,⟨(R u126 Z2393 126),Z7025,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3390,Z7823,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3475,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R (R Z4682 u56 56) u120 120),Z897,Z897⟩,⟨Z1826,Z5570,Z1826,Z1826⟩,⟨(R (R Z2453 u107 107) u127 127),Z7207,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨Z267,Z3733,Z267,Z267⟩,⟨Z1118,(R (R Z4874 u76 76) u107 107),Z1118,Z1118⟩,⟨Z1951,Z5769,Z1951,Z1951⟩,⟨(R Z2611 u122 122),Z7392,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4002 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,Z5030,Z1388,Z1388⟩,⟨(R u57 Z2093 57),Z6775,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7561,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u74 Z679 74),Z4348,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u65 Z1692 65),Z5423,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2289 u107 107),Z6877,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R Z3121 u122 122),(R Z7742 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R Z4744 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1847,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1847,Z1847⟩,⟨Z2490,Z7246,Z2490,Z2490⟩⟩,⟨⟨Z298,Z3776,Z298,Z298⟩,⟨(R u7 Z1148 7),Z4927,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1975,(R Z5802 u107 107),Z1975,Z1975⟩,⟨Z2647,(R Z7446 u28 28),Z2647,Z2647⟩⟩,⟨⟨Z499,(R Z4042 u76 76),Z499,Z499⟩,⟨(R Z1472 u61 61),(R Z5213 u107 107),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2162 u10 10),Z6801,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u117 Z2863 117),(R Z7595 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4478 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1732,Z5467,Z1732,Z1732⟩,⟨Z2332,Z6921,Z2332,Z2332⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7759 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3641,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1044,(R Z4808 u76 76),Z1044,Z1044⟩,⟨Z1863,Z5715,Z1863,Z1863⟩,⟨(R u57 Z2515 57),Z7274,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z332 71),Z3854,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1222 96),Z4964,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u71 Z2013 71),Z5841,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2666,Z7483,Z2666,Z2666⟩⟩,⟨⟨Z555,Z4099,Z555,Z555⟩,⟨(R u63 Z1566 63),Z5258,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2212,Z6827,Z2212,Z2212⟩,⟨(R u121 Z2963 121),Z7630,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z776,(R Z4556 u107 107),Z776,Z776⟩,⟨Z1754,Z5494,Z1754,Z1754⟩,⟨(R u62 Z2364 62),(R Z6993 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3359,Z7800,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3692,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1082,(R Z4852 u76 76),Z1082,Z1082⟩,⟨(R u117 Z1909 117),(R (R Z5740 u56 56) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2579,Z7330,Z2579,Z2579⟩⟩,⟨⟨(R u71 Z364 71),Z3879,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,(R (R Z5009 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2058,Z6726,Z2058,Z2058⟩,⟨(R (R Z2714 u84 84) u120 120),Z7513,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z644,Z4228,Z644,Z644⟩,⟨(R u96 Z1642 96),(R Z5278 u107 107),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2255,Z6854,Z2255,Z2255⟩,⟨(R u121 Z3046 121),Z7713,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1792,Z5545,Z1792,Z1792⟩,⟨Z2402,Z7175,Z2402,Z2402⟩,⟨Z3427,Z7827,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z910 90),(R (R Z4699 u56 56) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1830,(R (R Z5584 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2463,Z7216,Z2463,Z2463⟩⟩,⟨⟨Z271,Z3752,Z271,Z271⟩,⟨(R Z1126 u94 94),(R Z4881 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1956,(R (R Z5776 u56 56) u120 120),Z1956,Z1956⟩,⟨Z2620,(R Z7401 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u65 Z431 65),(R Z4012 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,Z5036,Z1392,Z1392⟩,⟨(R u121 Z2115 121),(R Z6783 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z2790 62),(R Z7568 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u74 Z689 74),(R (R Z4360 u56 56) u120 120),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u65 Z1700 65),Z5444,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6881,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u62 Z3193 62),(R Z7746 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z973 20),(R Z4769 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1851,(R (R Z5690 u56 56) u120 120),Z1851,Z1851⟩,⟨Z2497,(R Z7252 u28 28),Z2497,Z2497⟩⟩,⟨⟨(R u71 Z319 71),Z3784,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z4931,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2652,(R Z7451 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z512,Z4066,Z512,Z512⟩,⟨Z1487,Z5220,Z1487,Z1487⟩,⟨Z2173,Z6805,Z2173,Z2173⟩,⟨(R u57 Z2939 57),Z7607,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4502 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1736,(R Z5473 u107 107),Z1736,Z1736⟩,⟨(R Z2342 u125 125),Z6943,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3326,(R Z7763 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3647,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z4817 u76 76) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1867,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1867,Z1867⟩,⟨(R u121 Z2535 121),Z7284,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3861,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4972,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u71 Z2021 71),(R (R Z5854 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2674,Z7490,Z2674,Z2674⟩⟩,⟨⟨Z599,(R (R Z4112 u56 56) u120 120),Z599,Z599⟩,⟨(R u96 Z1580 96),Z5262,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2243,Z6835,Z2243,Z2243⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7648 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z783 u32 32),Z4564,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1759,(R (R Z5506 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u126 Z2377 126),(R Z6998 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3376,Z7810,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3710,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1090,(R (R Z4859 u76 76) u107 107),Z1090,Z1090⟩,⟨Z1924,(R Z5753 u107 107),Z1924,Z1924⟩,⟨Z2585,(R Z7343 u28 28),Z2585,Z2585⟩⟩,⟨⟨(R u71 Z368 71),Z3883,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),Z5014,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2071,Z6751,Z2071,Z2071⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7522 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z650,Z4322,Z650,Z650⟩,⟨(R u96 Z1652 96),Z5285,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2259,Z6859,Z2259,Z2259⟩,⟨Z3071,Z7725,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z847 65),Z4624,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,(R Z5551 u107 107),Z1814,Z1814⟩,⟨(R u63 Z2411 63),Z7185,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3441,Z7834,Z3441,Z3441⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36768 ok36768)
