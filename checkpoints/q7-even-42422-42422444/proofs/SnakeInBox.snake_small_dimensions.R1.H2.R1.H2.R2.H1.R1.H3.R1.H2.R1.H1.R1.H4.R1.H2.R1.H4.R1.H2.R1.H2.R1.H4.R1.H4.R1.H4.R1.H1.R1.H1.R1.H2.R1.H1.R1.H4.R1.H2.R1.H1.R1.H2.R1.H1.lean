import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s35551 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375481) (lf 57349) (lf 57349)) (node (lf 12953329823) (lf 12885426216) (lf 12953329823) (lf 12953329823)) (node (lf 48933166964745) (lf 1835110) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177901) (lf 828753601236353050) (lf 16175177901) (lf 16175177901))) (node (node (lf 106507) (lf 900814492534374444) (lf 106507) (lf 106507)) (node (lf 11068316686594672508940) (lf 8043645201829859950636) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 132506252353737) (lf 125359358787684) (lf 132506252353737) (lf 132506252353737)) (node (lf 958565) (lf 1044949473899970598) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 123159530496084) (lf 1543675923) (lf 1543675923)) (node (lf 1507476) (lf 119858981978166) (lf 1507476) (lf 1507476)) (node (lf 52232909840411) (lf 747672310840082440) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 114361558040656) (lf 3293453) (lf 3293453))) (node (node (lf 10537361555) (lf 8855256896282189807644) (lf 10537361555) (lf 10537361555)) (node (lf 106115691389105) (lf 1053947873035337792) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024035) (lf 7305658327697637818380) (lf 6913024035) (lf 6913024035)) (lf 3506497))) (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 1859747) (lf 14630469672) (lf 1859747) (lf 1859747)) (node (lf 936859236700815496) (lf 8412679184486756958292) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507192090831) (lf 999900283084193824) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 702640716170477700) (lf 963870384875814966) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719399) (lf 117659287601196) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 9150666053121420951658) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 909828291610361904) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10537312403) (lf 1053959967663112203) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322647) (lf 8855419040162426601526) (lf 135802505322647) (lf 135802505322647)) (node (lf 999919527894007962) (lf 936849886690279432) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326231) (lf 999903577189843006) (lf 3326231) (lf 3326231))) (node (node (lf 85837127663781805736280084) (lf 8855337961075482624028) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13624713411) (lf 8855392028460266979400) (lf 13624713411) (lf 13624713411)) (node (lf 15638241477) (lf 7453376395475658784780) (lf 15638241477) (lf 15638241477)) (lf 3211601))) (node (node (node (lf 1409392645) (lf 10469212171) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 1026938369496236072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1053962173196812426) (lf 8855464092651374805076) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 141303419363561) (lf 828755801064947750) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1433739) (lf 13422362635) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 963864885103083564) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 1044912088490803208) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941725) (lf 1044946176036126768) (lf 1941725) (lf 1941725))) (node (node (lf 10256777031044682629126) (lf 1080989264223535204) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819194011) (lf 900825485436059712) (lf 12819194011) (lf 12819194011)) (node (lf 12913148743045081579550) (lf 7674737322161552801800) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277089) (lf 8191291226307494019142) (lf 3277089) (lf 3277089))) (node (node (lf 990879889489035404) (lf 8412679153700431380508) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111478853765) (lf 1117015866312949832) (lf 117111478853765) (lf 117111478853765)) (node (lf 1117024664621449416) (lf 936830092259754004) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3539291))) (node (node (node (lf 319495) (lf 100059182333963) (lf 319495) (lf 319495)) (node (lf 10994736874783114616842) (lf 131948912361512) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 16040730831) (lf 1117015867252473942) (lf 16040730831) (lf 16040730831)) (node (lf 9445818464107209818288) (lf 999900283486847014) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5435957257) (lf 1835019) (lf 5435957257) (lf 5435957257)) (node (lf 91882494582086001678942224) (lf 9150611975841031946284) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976533143) (lf 7674521149379438624776) (lf 122609976533143) (lf 122609976533143)) (node (lf 3285391) (lf 891820490707484740) (lf 3285391) (lf 3285391))) (node (node (lf 12416376969) (lf 7379472334386467536924) (lf 12416376969) (lf 12416376969)) (node (lf 12953575607) (lf 9150539929242110165056) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490641) (lf 6124985642184786214924) (lf 141302345490641) (lf 141302345490641)) (lf 3391789)) (node (node (lf 10671579287) (lf 8855491083462813499420) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 131955623329876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071986469458690250) (lf 101165136805910) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3457383)))) (node (node (node (node (lf 548869) (lf 3473785) (lf 548869) (lf 548869)) (node (lf 15100813469) (lf 123158187737128) (lf 15100813469) (lf 15100813469)) (node (lf 48933703852041) (lf 15301656676) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929895) (lf 999900282681540634) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1155211) (lf 981879282806915079) (lf 1155211) (lf 1155211)) (node (lf 11068532865973856059404) (lf 8633941012189639344172) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1080987069898670280) (lf 128657893703782) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8121147495) (lf 828759099868315690) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 116557293076564) (lf 10134659219) (lf 10134659219)) (node (lf 11437260579116744491030) (lf 131953610063926) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12765561280206010400794) (lf 828755799051681800) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244303) (lf 15570763864) (lf 3244303) (lf 3244303))) (node (node (lf 120407194820755) (lf 7822284264148849655836) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115288670369) (lf 117661166649416) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772442819) (lf 828759097855049740) (lf 15772442819) (lf 15772442819)) (lf 3227973))) (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (node (lf 1417379) (lf 15704342568) (lf 1417379) (lf 1417379)) (node (lf 1044949476249731208) (lf 1008926177526235220) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1080995317913600174) (lf 7305793446681575456800) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 647185) (lf 100064618659894) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 11543560236) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 101166881873968) (lf 14430134419) (lf 14430134419)) (node (lf 141303956300009) (lf 127555698294832) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 117108525670547) (lf 1026940568519524363) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986675685179542) (lf 1080987068085960758) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6241820701) (lf 1071957875511640072) (lf 6241820701) (lf 6241820701)) (node (lf 3277083) (lf 891820484265033796) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397525) (lf 15033663516) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 8412679177889687191624) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219142) (lf 7305658332095684329492) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342673))) (node (node (node (lf 10000343173) (lf 963856091224653852) (lf 10000343173) (lf 10000343173)) (node (lf 95668720124038) (lf 1026940568519524392) (lf 95668720124038) (lf 95668720124038)) (node (lf 5436465223) (lf 1117009263874326612) (lf 5436465223) (lf 5436465223)) (node (lf 141303419363505) (lf 7453277330577507614758) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1695879) (lf 1053952273296474184) (lf 1695879) (lf 1695879)) (node (lf 26941189365801) (lf 981879283612598316) (lf 26941189365801) (lf 26941189365801)) (node (lf 990909030104334484) (lf 7231790284410349322248) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 210014640652350) (lf 127555160703024) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14429642899) (lf 774704900767809564) (lf 14429642899) (lf 14429642899)) (node (lf 1392794) (lf 119859653066816) (lf 1392794) (lf 1392794)) (node (lf 123710025162959) (lf 8781541966586139164680) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260711) (lf 1044957172628963398) (lf 3260711) (lf 3260711))) (node (node (lf 4228128799) (lf 981870487519576092) (lf 4228128799) (lf 4228128799)) (node (lf 954873085387358340) (lf 9150611991234194735176) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13355938164705535475786) (lf 828747003898052630) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3318163))) (node (node (node (lf 1368199) (lf 116557292929064) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 7379517379178834346028) (lf 11611234467) (lf 11611234467)) (node (lf 14966972615) (lf 9150639020528540401750) (lf 14966972615) (lf 14966972615)) (node (lf 974947) (lf 1044939578295173158) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 15301959780) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607919) (lf 9150638997438796218412) (lf 132504104607919) (lf 132504104607919)) (node (lf 999917328870719638) (lf 7305604282303086018568) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3482023) (lf 999906881764573252) (lf 3482023) (lf 3482023))) (node (node (lf 12416458889) (lf 8043555121041219354652) (lf 12416458889) (lf 12416458889)) (node (lf 12819292335) (lf 8412697187890150195264) (lf 12819292335) (lf 12819292335)) (node (lf 141302345375905) (lf 7010429357724455305228) (lf 141302345375905) (lf 141302345375905)) (lf 3178801)) (node (node (lf 14966579351) (lf 11543085096) (lf 14966579351) (lf 14966579351)) (node (lf 118211393151171) (lf 125358687682646) (lf 118211393151171) (lf 118211393151171)) (node (lf 1071985919098699946) (lf 7305766419586253045782) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3457387)))) (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 12953329809) (lf 13422362664) (lf 12953329809) (lf 12953329809)) (node (lf 128107132035271) (lf 15704342630) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129856897071) (lf 7305658338692754096160) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1155085) (lf 1053936877918584843) (lf 1155085) (lf 1155085)) (node (lf 11611234445) (lf 8043681230626878980140) (lf 11611234445) (lf 11611234445)) (node (lf 8855446076609906933904) (lf 1117021365481701482) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974935) (lf 891813892698193962) (lf 974935) (lf 974935))) (node (node (lf 14161207443) (lf 1080980466318344203) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503480342) (lf 9150539923744552026166) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 121510733373595) (lf 7231916385199915925512) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178773) (lf 130857454469230) (lf 3178773) (lf 3178773))) (node (node (lf 1286173) (lf 8412580074508629049372) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119008) (lf 13422608456) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13134604257418382426180) (lf 882806691430170636) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3260743))) (node (node (node (lf 1335443) (lf 100064618266635) (lf 1335443) (lf 1335443)) (node (lf 1876101) (lf 981901273039798312) (lf 1876101) (lf 1876101)) (node (lf 99740291233317385788735498) (lf 8855419056655101018196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 8781541979780278698016) (lf 1974385) (lf 1974385))) (node (node (lf 647215) (lf 12886007872) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 7896161321232462676012) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 5460866824533992112136) (lf 1744981) (lf 1744981)) (node (lf 136905708339384) (lf 7305793455477668479024) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1220741) (lf 125359358771207) (lf 1220741) (lf 1220741)) (node (lf 16711622839) (lf 1080963973644075062) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 7305793433487435923464) (lf 15101305045) (lf 15101305045)) (node (lf 3391773) (lf 936856480538820676) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230805) (lf 131951865233436) (lf 121506572230805) (lf 121506572230805)) (node (lf 8338874188302428700867) (lf 1008926176720928840) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905372803301) (lf 891813891221798932) (lf 136905372803301) (lf 136905372803301)) (lf 3359063))) (node (node (node (lf 1155205) (lf 1026906483658555403) (lf 1155205) (lf 1155205)) (node (lf 26940786663433) (lf 1117012562409111592) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 8412697199984778100822) (lf 6375989323) (lf 6375989323)) (node (lf 132507057660081) (lf 1044931881713664038) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7600842271574581133446) (lf 14228185172) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 1026943871886327852) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775720983) (lf 8191020976244990836744) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249018081) (lf 882809992917844030) (lf 17249018081) (lf 17249018081))) (node (node (lf 118208171532435) (lf 981870486713860124) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564735) (lf 128655746220096) (lf 1564735) (lf 1564735)) (node (lf 1008928926708973774) (lf 1044949471886704648) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3424553) (lf 999913472794493008) (lf 3424553) (lf 3424553))) (node (node (lf 6375596059) (lf 1026943870812586012) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276696404100) (lf 8855491107652069310536) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13355938164155175485482) (lf 828759098526138390) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3391845))) (node (node (node (lf 9740205138888510980100) (lf 119852807553035) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772016811) (lf 8412535047308448284716) (lf 15772016811) (lf 15772016811)) (node (lf 1712209) (lf 1053965472737607770) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 7453376409769309945894) (lf 811059) (lf 811059))) (node (node (lf 10805715081) (lf 15704612970) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607889) (lf 1008911881861595190) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798001593970114710) (lf 1044923083607244808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 936857586492899398) (lf 3227913) (lf 3227913))) (node (node (lf 101165808402568) (lf 8633850931400998748188) (lf 101165808402568) (lf 101165808402568)) (node (lf 35738356260913) (lf 9150566950839874437184) (lf 35738356260913) (lf 35738356260913)) (node (lf 9445746397716005126304) (lf 7674512144379207122956) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3424567)) (node (node (lf 35736342749213) (lf 94564845453352) (lf 35736342749213) (lf 35736342749213)) (node (lf 963883583378350214) (lf 136353804124246) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7315742765) (lf 7674737329858134196246) (lf 7315742765) (lf 7315742765)) (lf 3342703)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671624773776) (lf 1026930672914726952) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 114912455598217) (lf 136355146301546) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076833839) (lf 1044931881311010848) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9887652997286160605194) (lf 900819990092513334) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 15906218125) (lf 8633977040986658373676) (lf 15906218125) (lf 15906218125)) (node (lf 6107603027) (lf 9150666049822886068324) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 8781541985277836836906) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190509587) (lf 123159664312331) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107859607) (lf 1008926175512969270) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253867210) (lf 855785093397463048) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211543) (lf 8191246185913173721150) (lf 3211543) (lf 3211543))) (node (node (lf 18143888187405) (lf 9150449837458353291292) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 8043735289215570313288) (lf 4765294659) (lf 4765294659)) (node (lf 15638241507) (lf 999900281742016524) (lf 15638241507) (lf 15638241507)) (lf 3195211))) (node (node (node (lf 1089541) (lf 819740903148535836) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 1080980466318344232) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314768067) (lf 1053965472334954580) (lf 129207314768067) (lf 129207314768067)) (node (lf 13577312605488510795824) (lf 1071944679627096096) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1302673) (lf 963875879145439243) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 8634031084182186917932) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632852) (lf 7305541231908302716936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 761917) (lf 891809489148756016) (lf 761917) (lf 761917))) (node (node (lf 14295474325) (lf 136354475335800) (lf 14295474325) (lf 14295474325)) (node (lf 1581241) (lf 7822320312737077985344) (lf 1581241) (lf 1581241)) (node (lf 1826911) (lf 8191237149027105013768) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 8191264204709729747014) (lf 3522845) (lf 3522845))) (node (node (lf 720662262378037388) (lf 8412670146501176623132) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111478853827) (lf 1026943873765376072) (lf 117111478853827) (lf 117111478853827)) (node (lf 136355549880548) (lf 7674737328758622568468) (lf 136355549880548) (lf 136355549880548)) (lf 3359067))) (node (node (node (lf 1613957) (lf 1080949681536499740) (lf 1613957) (lf 1613957)) (node (lf 162730942472200) (lf 136354475212840) (lf 162730942472200) (lf 162730942472200)) (node (lf 7449862223) (lf 1026943874704900182) (lf 7449862223) (lf 7449862223)) (node (lf 141303419117745) (lf 891813892429758502) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3288473613) (lf 14630469643) (lf 3288473613) (lf 3288473613)) (node (lf 35737416572945) (lf 1117015864433901612) (lf 35737416572945) (lf 35737416572945)) (node (lf 122609976631495) (lf 6124994647185017716744) (lf 122609976631495) (lf 122609976631495)) (node (lf 17248821441) (lf 104465953390654) (lf 17248821441) (lf 17248821441))) (node (node (lf 10134659209) (lf 1080949679992406044) (lf 10134659209) (lf 10134659209)) (node (lf 4362592287) (lf 8043735284817523802176) (lf 4362592287) (lf 4362592287)) (node (lf 1008928926440472734) (lf 1044957168468213768) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195179) (lf 130857453863000) (lf 3195179) (lf 3195179))) (node (node (lf 10805829787) (lf 8634103132980131954716) (lf 10805829787) (lf 10805829787)) (node (lf 98530627489893313900199942) (lf 15034122324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411962059) (lf 8781442895090918227990) (lf 131407411962059) (lf 131407411962059)) (lf 3539301))) (node (node (node (lf 9731907717) (lf 131950455947304) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131661) (lf 7379562415175108132908) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716465226540187664) (lf 8634103167064992415834) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023635) (lf 1044943976341749798) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 16644104312) (lf 14027071633) (lf 14027071633)) (node (lf 1080969475564880016) (lf 9150449851752004452406) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526426865737) (lf 7231871349203642138632) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 1071965575314260038) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 100066027552796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187619047702576) (lf 1080987068757049408) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6913040483) (lf 8781316788803793485836) (lf 6913040483) (lf 6913040483)) (lf 3375425)) (node (node (lf 1297071879269629968) (lf 123157516566568) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 48933166964805) (lf 128657491050586) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177963) (lf 936831191771381782) (lf 16175177963) (lf 16175177963)) (lf 3457393))))) (node (node (node (node (node (lf 90117) (lf 3408249) (lf 90117) (lf 90117)) (node (lf 15100813471) (lf 954868679756480552) (lf 15100813471) (lf 15100813471)) (node (lf 48933703852101) (lf 15705309290) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676909) (lf 855785094605422618) (lf 15906676909) (lf 15906676909))) (node (node (lf 221195) (lf 11543085067) (lf 221195) (lf 221195)) (node (lf 11068532865974057410602) (lf 1008911881190506540) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 123709085524113) (lf 1053967672163516516) (lf 123709085524113) (lf 123709085524113)) (node (lf 958549) (lf 999890383050309670) (lf 958549) (lf 958549))) (node (node (lf 1812111379) (lf 123159530528852) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 15033876534) (lf 1499191) (lf 1499191)) (node (lf 12765570287955625001034) (lf 8191102041038283653128) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326221) (lf 127557308973136) (lf 3326221) (lf 3326221))) (node (node (lf 120407060603027) (lf 9150404801462079504412) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389089) (lf 1080969471202213952) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772459235) (lf 8191102043237306908684) (lf 15772459235) (lf 15772459235)) (lf 3522881))) (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 1835048) (lf 11476983971) (lf 11476983971)) (node (lf 8560226109437932765320) (lf 8634040113371674230868) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507192090799) (lf 127555698163744) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 774698310208405636) (lf 123157517230134) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228259887) (lf 119858310889516) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 1071944680097038368) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161204) (lf 936849889374634032) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1220755) (lf 1080981567373705302) (lf 1220755) (lf 1220755)) (node (lf 855785096552431766) (lf 9150566945342316298294) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1810525) (lf 101164197281800) (lf 1810525) (lf 1810525)) (node (lf 3162395) (lf 127556100227134) (lf 3162395) (lf 3162395))) (node (node (lf 85837127663781805736280076) (lf 116558702215196) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14161584323) (lf 9150539933640156676168) (lf 14161584323) (lf 14161584323)) (node (lf 15906676933) (lf 127552744783884) (lf 15906676933) (lf 15906676933)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 10470121500) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 117654589980712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 9150611997831264501844) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192074449) (lf 1044928583178731558) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1695883) (lf 123158724673543) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 9150548925446248644652) (lf 16040583343) (lf 16040583343)) (node (lf 120960574963908) (lf 5534689829625983565832) (lf 120960574963908) (lf 120960574963908)) (node (lf 17181802716) (lf 936845485422542896) (lf 17181802716) (lf 17181802716))) (node (node (lf 10256777044239291965446) (lf 131950455947366) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1556650) (lf 8855337980866691924032) (lf 1556650) (lf 1556650)) (node (lf 123710025195735) (lf 891787498916200456) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326241) (lf 1044949476047454278) (lf 3326241) (lf 3326241))) (node (node (lf 1302559) (lf 963856089010061340) (lf 1302559) (lf 1302559)) (node (lf 125907571875973) (lf 1026930673049174088) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925227) (lf 999880487445659668) (lf 1925227) (lf 1925227)) (lf 3162463))) (node (node (node (lf 581639) (lf 109960223064104) (lf 581639) (lf 581639)) (node (lf 10994736874783047434250) (lf 1080992560946429992) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13893198023) (lf 1026938369630568534) (lf 13893198023) (lf 13893198023)) (node (lf 9445818464106941382832) (lf 127555698212902) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3288604689) (lf 1835147) (lf 3288604689) (lf 3288604689)) (node (lf 91882494649641645491159056) (lf 1053936877919060012) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804653068439) (lf 675614716802023432) (lf 135804653068439) (lf 135804653068439)) (node (lf 3318163) (lf 909834889216999492) (lf 3318163) (lf 3318163))) (node (node (lf 10805747849) (lf 94568469331996) (lf 10805747849) (lf 10805747849)) (node (lf 12953575599) (lf 8043744292016778559552) (lf 12953575599) (lf 12953575599)) (node (lf 123710025113761) (lf 6272559594774731063308) (lf 123710025113761) (lf 123710025113761)) (lf 3440941)) (node (node (lf 12819095707) (lf 9150666010240467468316) (lf 12819095707) (lf 12819095707)) (node (lf 113812943986883) (lf 136353669906516) (lf 113812943986883) (lf 113812943986883)) (node (lf 1071986469458690218) (lf 999900282413105174) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3359083)))) (node (node (node (node (lf 155655) (lf 3506553) (lf 155655) (lf 155655)) (node (lf 106113677893777) (lf 1026926274868150312) (lf 106113677893777) (lf 106113677893777)) (node (lf 114912455614661) (lf 128658162139236) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584211051) (lf 127555698114586) (lf 7584211051) (lf 7584211051))) (node (node (lf 1269899) (lf 981879282806915083) (lf 1269899) (lf 1269899)) (node (lf 11068532865974057410572) (lf 8855301941074556616748) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1008921229322158224) (lf 131956428636262) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147479) (lf 7305703380186586021930) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 1053958870097805396) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 136351656640566) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765570287405265141786) (lf 7231889363602151653384) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260687) (lf 130854232637528) (lf 3260687) (lf 3260687))) (node (node (lf 14698143899) (lf 7896071240443822080028) (lf 14698143899) (lf 14698143899)) (node (lf 141300197695665) (lf 119860189937736) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772442787) (lf 7674638245168773726220) (lf 15772442787) (lf 15772442787)) (lf 3162439))) (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 1876131) (lf 16107044904) (lf 1876131) (lf 1876131)) (node (lf 1663051) (lf 8412697198885266473044) (lf 1663051) (lf 1663051)) (node (lf 1080995317913600174) (lf 1044942876427452448) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 385035) (lf 1080963975187660854) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 128654404042796) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 1071953476190060592) (lf 14698569923) (lf 14698569923)) (node (lf 140754200477928) (lf 1071957878195994672) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14295408787) (lf 1026940571136852058) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974220062870) (lf 1117015865104990262) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305051) (lf 7305766411889671651336) (lf 15101305051) (lf 15101305051)) (node (lf 3293467) (lf 8191246189211708604484) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397517) (lf 125354795368476) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 8634040106774604464200) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219110) (lf 1044926382947483668) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391829))) (node (node (node (lf 1122437) (lf 963856087935844363) (lf 1122437) (lf 1122437)) (node (lf 100066766635142) (lf 119853613269032) (lf 100066766635142) (lf 100066766635142)) (node (lf 6376005711) (lf 8855491114249139077204) (lf 6376005711) (lf 6376005711)) (node (lf 132507191877809) (lf 7674638259462424887334) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1433759) (lf 1080973869248479239) (lf 1433759) (lf 1433759)) (node (lf 35737416622121) (lf 8634058105779951190060) (lf 35737416622121) (lf 35737416622121)) (node (lf 120960574849172) (lf 7305577260705321746440) (lf 120960574849172) (lf 120960574849172)) (node (lf 210014640521278) (lf 1071953475720118320) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12282224791) (lf 864776894657396764) (lf 12282224791) (lf 12282224791)) (node (lf 4362575917) (lf 15033958464) (lf 4362575917) (lf 4362575917)) (node (lf 123710025162911) (lf 909801897425715208) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309863) (lf 8781650087062056714310) (lf 3309863) (lf 3309863))) (node (node (lf 6375612447) (lf 8634058096983858167836) (lf 6375612447) (lf 6375612447)) (node (lf 1026930679425286276) (lf 1053952271081848904) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13355938164705535475754) (lf 7305631311597431685142) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3342687))) (node (node (node (lf 1630343) (lf 116553870016523) (lf 1630343) (lf 1630343)) (node (lf 129204227498147) (lf 100067101294636) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 9150666042126304673878) (lf 16040714439) (lf 16040714439)) (node (lf 974931) (lf 7305793449980110340134) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 835595) (lf 10805715085) (lf 10805715085)) (node (lf 106114751766673) (lf 9150666019036560490540) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568553951382) (lf 7674539163777948139528) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3514795) (lf 127556503666756) (lf 3514795) (lf 3514795))) (node (node (lf 87970997764232) (lf 1008900885000323100) (lf 87970997764232) (lf 87970997764232)) (node (lf 12819292319) (lf 981890278728876096) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942032) (lf 7231790286609372577804) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211569)) (node (node (lf 14966841503) (lf 981879282806915112) (lf 14966841503) (lf 14966841503)) (node (lf 7896134315035445444742) (lf 14362132566) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 855766398478565398) (lf 1941613) (lf 1941613)) (lf 3506539)))) (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 15100813457) (lf 954873077803057192) (lf 15100813457) (lf 15100813457)) (node (lf 114912455614601) (lf 16107044966) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584211023) (lf 7674593220167616217120) (lf 7584211023) (lf 7584211023))) (node (node (lf 80999653353768227677749252) (lf 1053936880133685292) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15906218155) (lf 1008916279237083180) (lf 15906218155) (lf 15906218155)) (node (lf 1080987069898621072) (lf 1117024664016584816) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 974903) (lf 101166478983210) (lf 974903) (lf 974903))) (node (node (lf 14161240211) (lf 1117009264881107028) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 8043744286519220420662) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 7305703361494888349704) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195157) (lf 7305793463174249873470) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236565) (lf 864776897207730204) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231053472) (lf 128656283091016) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1603345246266892386) (lf 891813890684928012) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3293511))) (node (node (node (lf 1597587) (lf 117656804573195) (lf 1597587) (lf 1597587)) (node (lf 125355869618308) (lf 123159530078248) (lf 125355869618308) (lf 125355869618308)) (node (lf 120410416439491) (lf 9150566961834990714964) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856716849) (lf 936836689329520672) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81605370723245044590002182) (lf 12885426187) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 8043735273822407524396) (lf 11879702695) (lf 11879702695)) (node (lf 51133264076869) (lf 6124949611188743929864) (lf 51133264076869) (lf 51133264076869)) (node (lf 140754200363192) (lf 7674728336952530599984) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 14295408773) (lf 125359358771211) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 1116992771199909942) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 7453367386077380771848) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 1044949475913236548) (lf 3440925) (lf 3440925))) (node (node (lf 121506572230797) (lf 136349911810076) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 981894676775387208) (lf 1613893) (lf 1613893)) (node (lf 132506789388489) (lf 101165002588180) (lf 132506789388489) (lf 132506789388489)) (lf 3178841))) (node (node (node (lf 13221601413) (lf 1026906486276390940) (lf 13221601413) (lf 13221601413)) (node (lf 162730942472230) (lf 125359358771240) (lf 162730942472230) (lf 162730942472230)) (node (lf 7449731147) (lf 981902373356781654) (lf 7449731147) (lf 7449731147)) (node (lf 141303419314385) (lf 8781442903887011250214) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1187857) (lf 14227767307) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 123156845871148) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106488855) (lf 1044916486537379848) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018049) (lf 891817192172601406) (lf 17249018049) (lf 17249018049))) (node (node (lf 118209782145171) (lf 123155771621404) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356211759) (lf 131954281152576) (lf 35738356211759) (lf 35738356211759)) (node (lf 8265145767599913156766) (lf 999873890375893000) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3457321) (lf 127557308186704) (lf 3457321) (lf 3457321))) (node (node (lf 4228112407) (lf 1053965468576858140) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 9150639012831959007304) (lf 1630279) (lf 1630279)) (node (lf 131407546245347) (lf 7305703369191469744150) (lf 131407546245347) (lf 131407546245347)) (lf 3424613))) (node (node (node (lf 79791760605864921497911300) (lf 15033491496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15771984035) (lf 819749697026965548) (lf 15771984035) (lf 15771984035)) (node (lf 1513254010252492816) (lf 1080987070501879898) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 679987) (lf 7674737338654227218470) (lf 679987) (lf 679987))) (node (node (lf 11879456905) (lf 16107233392) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 8412580088802280210486) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106603593) (lf 6272640657369000624136) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260681) (lf 108863999901766) (lf 3260681) (lf 3260681))) (node (node (lf 101165808386184) (lf 8855211860285916020764) (lf 101165808386184) (lf 101165808386184)) (node (lf 35738356260897) (lf 1026943873228505152) (lf 35738356260897) (lf 35738356260897)) (node (lf 1153045214564843680) (lf 666609716570521612) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3277119)) (node (node (lf 35736342732817) (lf 1116987273641295912) (lf 35736342732817) (lf 35736342732817)) (node (lf 963883583311200390) (lf 15034171482) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584194661) (lf 891795195497594902) (lf 7584194661) (lf 7584194661)) (lf 3375473)))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 1117002666804314152) (lf 2886000675) (lf 2886000675)) (node (lf 128106595131529) (lf 136355548954736) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927759) (lf 855785095008075808) (lf 7449927759) (lf 7449927759))) (node (node (lf 95118293082253) (lf 12214919222) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693907596) (lf 8855337969871575646252) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107619411) (lf 1080992560946430054) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 855785096081817648) (lf 16577650871) (lf 16577650871))) (node (node (lf 1243008891726479364) (lf 123159664746582) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802102669463) (lf 8412697182392592056374) (lf 135802102669463) (lf 135802102669463)) (node (lf 999920078253867162) (lf 882806691161735176) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227927) (lf 1044943977952362558) (lf 3227927) (lf 3227927))) (node (node (lf 51129505521677) (lf 109961632350236) (lf 51129505521677) (lf 51129505521677)) (node (lf 5033730115) (lf 1008922878185996360) (lf 5033730115) (lf 5033730115)) (node (lf 15906676963) (lf 127555697999884) (lf 15906676963) (lf 15906676963)) (lf 3244363))) (node (node (node (lf 872488965) (lf 819740897712504843) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 1117009263874179112) (lf 56628003282983) (lf 56628003282983)) (node (lf 981897982089117834) (lf 1080987070099226708) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657386792661942320) (lf 1044957170078826528) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1433745) (lf 123158187737099) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 8855392013067104190508) (lf 12819226795) (lf 12819226795)) (node (lf 102762974708232082422267924) (lf 7674476113383164837896) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1711431637323710524) (lf 8191246178216592326704) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14295408773) (lf 136354475368568) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 7896107289032050409536) (lf 16711688377) (lf 16711688377)) (node (lf 6376087639) (lf 1044942874816839688) (lf 6376087639) (lf 6376087639)) (node (lf 3178785) (lf 1044946177512521798) (lf 3178785) (lf 3178785))) (node (node (lf 990879889489084564) (lf 8634031075386093895708) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907571876035) (lf 123158724919368) (lf 125907571876035) (lf 125907571876035)) (node (lf 131957033566408) (lf 891794095985967124) (lf 131957033566408) (lf 131957033566408)) (lf 3391835))) (node (node (node (lf 1105927) (lf 1080949679992307723) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 1080989262411497512) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 123159664443478) (lf 14027448523) (lf 14027448523)) (node (lf 9445818464107210014928) (lf 909828290939273254) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5435957261) (lf 14630871130) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446953) (lf 1026915279886385196) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976631447) (lf 7231799291609604079624) (lf 122609976631447) (lf 122609976631447)) (node (lf 1157561459784024256) (lf 999903583229689918) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12416376981) (lf 1116978477548240924) (lf 12416376981) (lf 12416376981)) (node (lf 4228309039) (lf 1008922877649125440) (lf 4228309039) (lf 4228309039)) (node (lf 1004422578034032798) (lf 5534689831825006821388) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244331) (lf 1071984269562069086) (lf 3244331) (lf 3244331))) (node (node (lf 10805829783) (lf 8855464061865049227292) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 125358553464916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411962027) (lf 855785094336987158) (lf 131407411962027) (lf 131407411962027)) (lf 3359079))) (node (node (node (lf 13490069641) (lf 136347495235591) (lf 13490069641) (lf 13490069641)) (node (lf 33538124898317) (lf 105564659515436) (lf 33538124898317) (lf 33538124898317)) (node (lf 123709085573321) (lf 1080983764853375066) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 8781541983078813581350) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 16643981323) (lf 14027202705) (lf 14027202705)) (node (lf 1080969475564863632) (lf 109963377180726) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1549287205854937160) (lf 7305658325498614562824) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3195149) (lf 999910180299456586) (lf 3195149) (lf 3195149))) (node (node (lf 10404368998033136959498) (lf 7822239228152575868956) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1441187619047702560) (lf 1117015865776078912) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7181475939) (lf 7453178237092054122508) (lf 7181475939) (lf 7181475939)) (lf 3408193)) (node (node (lf 10805829789) (lf 1026920777309929512) (lf 10805829789) (lf 10805829789)) (node (lf 40136939708425) (lf 131956025983066) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726117) (lf 127553415872534) (lf 15906726117) (lf 15906726117)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 123708011454623) (lf 963875879145439272) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120437257) (lf 16107962480) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080994218402152620) (lf 882806692369694746) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 352267) (lf 11543863340) (lf 352267) (lf 352267)) (node (lf 11068532859376786292748) (lf 8412580083304722071596) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 132505178546321) (lf 1080989269927788644) (lf 132505178546321) (lf 132505178546321)) (node (lf 2023543) (lf 127554489614374) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 1026937272333533268) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 125356540198966) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765570287955625000986) (lf 1044926382142177288) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162383) (lf 1071971072872398928) (lf 3162383) (lf 3162383))) (node (node (lf 14698127515) (lf 7379562406379015110684) (lf 14698127515) (lf 14698127515)) (node (lf 141300197744825) (lf 9150666030031676768320) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789635) (lf 1044926382410612748) (lf 15369789635) (lf 15369789635)) (lf 3547567))) (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 15301640232) (lf 15235080355) (lf 15235080355)) (node (lf 1044945627757707400) (lf 8855401042256591503444) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131957436268750) (lf 855771896036704288) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 774704907278172292) (lf 123157516566539) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449485359) (lf 15033794604) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 792724801734443046) (lf 14698602707) (lf 14698602707)) (node (lf 1693419988264583256) (lf 101166881636400) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14295408787) (lf 1117010364392734806) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974287311014) (lf 1026943872557416502) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6241869909) (lf 999900281473581064) (lf 6241869909) (lf 6241869909)) (node (lf 3195163) (lf 7453376426261984362564) (lf 3195163) (lf 3195163))) (node (node (lf 85837127663780156267462668) (lf 117658213859356) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15235326147) (lf 8043744296414825070664) (lf 15235326147) (lf 15235326147)) (node (lf 1062977070778040516) (lf 1071984264059142156) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3260753))) (node (node (node (lf 4630683653) (lf 954848891969896476) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1117010363385823272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 1053958868151615572) (lf 1695823) (lf 1695823)) (node (lf 132507192074417) (lf 828759099599880230) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1302663) (lf 123158725189704) (lf 1302663) (lf 1302663)) (node (lf 8781505959783715651750) (lf 1008926174841880620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 120960574963860) (lf 6124985639985762959368) (lf 120960574963860) (lf 120960574963860)) (node (lf 7449862207) (lf 1044949474571059248) (lf 7449862207) (lf 7449862207))) (node (node (lf 84023517546408279781031942) (lf 136348502524006) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1556634) (lf 116561118134336) (lf 1556634) (lf 1556634)) (node (lf 123710025195727) (lf 8191246156226359771144) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162407) (lf 999907975236354118) (lf 3162407) (lf 3162407))) (node (node (lf 2214846491) (lf 8634040082585348653084) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 8634103157169387765832) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030211084363) (lf 127553281654804) (lf 61030211084363) (lf 61030211084363)) (lf 3244383))) (node (node (node (lf 1122439) (lf 1105960) (lf 1122439) (lf 1122439)) (node (lf 11745468587) (lf 1117024657037197352) (lf 11745468587) (lf 11745468587)) (node (lf 14966972619) (lf 1053959967663243350) (lf 14966972619) (lf 14966972619)) (node (lf 9445818463007429755056) (lf 1071957877524906022) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5436088337) (lf 15301927012) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 1080958476085936172) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804116066455) (lf 8191029983444245594120) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 936856486981271620) (lf 3350935) (lf 3350935))) (node (node (lf 12416458901) (lf 7822194192156302082076) (lf 12416458901) (lf 12416458901)) (node (lf 12953575583) (lf 1008923977160769600) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490593) (lf 6493920523659648335884) (lf 141302345490593) (lf 141302345490593)) (lf 3457325)) (node (node (lf 14966579355) (lf 819749693805658152) (lf 14966579355) (lf 14966579355)) (node (lf 118210990497987) (lf 119861129461846) (lf 118210990497987) (lf 118210990497987)) (node (lf 1071986469458493610) (lf 127555698081814) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3391851)))) (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 123705863938193) (lf 105559961894952) (lf 123705863938193) (lf 123705863938193)) (node (lf 128106595147973) (lf 131956697071716) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856929839) (lf 7453376403172240179226) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1400971) (lf 123156845395979) (lf 1400971) (lf 1400971)) (node (lf 11879686315) (lf 9150449846254446313516) (lf 11879686315) (lf 11879686315)) (node (lf 1080978823360086160) (lf 136354475212902) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8121147447) (lf 1044931881982099498) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 1053958868151468043) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 8043735279319965663286) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610379350219) (lf 7305676339897124077576) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293455) (lf 127558248497246) (lf 3293455) (lf 3293455))) (node (node (lf 14698111123) (lf 8043645193033766928412) (lf 14698111123) (lf 14698111123)) (node (lf 869299194036617376) (lf 15034024008) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1053967672365564066) (lf 8191147079233580695564) (lf 1053967672365564066) (lf 1053967672365564066)) (lf 3211591))) (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 1417349) (lf 16643981352) (lf 1417349) (lf 1417349)) (node (lf 12175256455500754599946) (lf 981901273845153876) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131957436039342) (lf 8191246169420499304480) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 385055) (lf 1080963973643681803) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 131952938975276) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 130854232694894) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315186360) (lf 855780692129726512) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1286293) (lf 1053962166686400523) (lf 1286293) (lf 1286293)) (node (lf 12953526455) (lf 8855464076158700388406) (lf 12953526455) (lf 12953526455)) (node (lf 14832853205) (lf 855758701897170952) (lf 14832853205) (lf 14832853205)) (node (lf 3326235) (lf 1044943978355015748) (lf 3326235) (lf 3326235))) (node (node (lf 121506840682651) (lf 10469818396) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161633475) (lf 8855401035659521736776) (lf 14161633475) (lf 14161633475)) (node (lf 13208400238163494748198) (lf 7305703368091958116372) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424597))) (node (node (node (lf 13221568645) (lf 981870486713761803) (lf 13221568645) (lf 13221568645)) (node (lf 100067236438150) (lf 1053962166686400552) (lf 100067236438150) (lf 100067236438150)) (node (lf 7449747535) (lf 9150639019429028773972) (lf 7449747535) (lf 7449747535)) (node (lf 132507057856721) (lf 792724799788285990) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1695903) (lf 1080973869248479243) (lf 1695903) (lf 1695903)) (node (lf 62125695688745) (lf 8855419034664868462636) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 7674512142180183867400) (lf 1761367) (lf 1761367)) (node (lf 210014103650366) (lf 1044957171152568368) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14429708439) (lf 10469310492) (lf 14429708439) (lf 14429708439)) (node (lf 4362575901) (lf 125357211287616) (lf 4362575901) (lf 4362575901)) (node (lf 122610245099727) (lf 936823495189987336) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326247) (lf 1071984267951456326) (lf 3326247) (lf 3326247))) (node (node (lf 2080595991) (lf 8855419025868775440412) (lf 2080595991) (lf 2080595991)) (node (lf 8412670170696942895236) (lf 1080973869248725064) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13355938164705535279146) (lf 6494001593950499291158) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3514795))) (node (node (node (lf 1122313) (lf 117656804573224) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 8043600165833586163756) (lf 15772000427) (lf 15772000427)) (node (lf 16040845519) (lf 1026943874973335642) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 882796792335859750) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 15704342535) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607917) (lf 105565330604086) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108003719927611542) (lf 693629115311538184) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178761) (lf 1071964475802632260) (lf 3178761) (lf 3178761))) (node (node (lf 101165808402580) (lf 8412490002516081475612) (lf 101165808402580) (lf 101165808402580)) (node (lf 864796144030826654) (lf 8634058116775067467840) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1013431976714698912) (lf 7305577262904345001996) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244337)) (node (node (lf 8191210140627843104918) (lf 123156845396008) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 927851487757353094) (lf 128657222615126) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7584194667) (lf 8191210135125922136086) (lf 7584194667) (lf 7584194667)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 15101075617) (lf 963880277192015912) (lf 15101075617) (lf 15101075617)) (node (lf 128106595147913) (lf 16643981414) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584210991) (lf 1044926383752790048) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887580933094851559428) (lf 1080958476085461003) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879686285) (lf 8412616112101741101100) (lf 11879686285) (lf 11879686285)) (node (lf 1728595) (lf 8855491123045232099428) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 999900283755282474) (lf 7986798647) (lf 7986798647))) (node (node (lf 945840594210685075) (lf 981902375571374166) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 105015777091735) (lf 1008923976489680950) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 792708307113869320) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227925) (lf 1044942878440718398) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236557) (lf 8633941003393546321948) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027619828400288) (lf 131954818023496) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1603345245797105732) (lf 936849886958714892) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3342663))) (node (node (node (lf 1597603) (lf 85770966990876) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 1026937269984591912) (lf 1368103) (lf 1368103)) (node (lf 129206509461699) (lf 1026943874570682452) (lf 129206509461699) (lf 129206509461699)) (node (lf 1657386792662171728) (lf 999887084515426336) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1187979) (lf 954868679756480523) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 1008922876306948140) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 828739306377019400) (lf 48933972254741) (lf 48933972254741)) (node (lf 893021) (lf 882802289893998640) (lf 893021) (lf 893021))) (node (node (lf 1745045) (lf 15033491558) (lf 1745045) (lf 1745045)) (node (lf 136902151184567) (lf 9150666024534118629430) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803997) (lf 7674728314962298044424) (lf 14832803997) (lf 14832803997)) (node (lf 3473693) (lf 999906875724726340) (lf 3473693) (lf 3473693))) (node (node (lf 88521223348365) (lf 7896161312436369653788) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042054213) (lf 8634058121173113978952) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835899593) (lf 7305793440084505690132) (lf 136904835899593) (lf 136904835899593)) (lf 3277145))) (node (node (node (lf 1220741) (lf 85770967498780) (lf 1220741) (lf 1220741)) (node (lf 162730472685576) (lf 15033221160) (lf 162730472685576) (lf 162730472685576)) (node (lf 6375989319) (lf 8634058128869695373398) (lf 6375989319) (lf 6375989319)) (node (lf 141303419314353) (lf 855785095410728998) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1140957193) (lf 14362402902) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446957) (lf 1053965469650599980) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 8781316786604770230280) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248952545) (lf 909831590682116158) (lf 17248952545) (lf 17248952545))) (node (node (lf 7896026205551422750854) (lf 1026906483658653724) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 136352327729216) (lf 4362592311) (lf 4362592311)) (node (lf 1008928926708973726) (lf 127552476348424) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3522857) (lf 1071984268622544976) (lf 3522857) (lf 3522857))) (node (node (lf 6375596055) (lf 1080987066341130268) (lf 6375596055) (lf 6375596055)) (node (lf 56630687899719) (lf 9150666034429723279432) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407546245323) (lf 792716003695263766) (lf 131407546245323) (lf 131407546245323)) (lf 3457381))) (node (node (node (lf 9740205152082650513412) (lf 15032713227) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8633859947400709554314) (lf 8855256905078282829868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396716465226540187664) (lf 1117015867520909402) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13651122103079349665842) (lf 891803991590617126) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14026940553) (lf 16107044875) (lf 14026940553) (lf 14026940553)) (node (lf 1080969475564880044) (lf 864791190858891318) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526426882133) (lf 6494001586253917896712) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293449) (lf 999907981276201030) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 9150359765465805717532) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 123158188048448) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214430625952) (lf 8191020978444014092300) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3309887)) (node (node (lf 10625612834976808796176) (lf 12214255656) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1646665) (lf 125358956118106) (lf 1646665) (lf 1646665)) (node (lf 7584194605) (lf 8191246163922941165590) (lf 7584194605) (lf 7584194605)) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 14227767336) (lf 1368227) (lf 1368227)) (node (lf 128107132035209) (lf 8043744303011894837332) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927727) (lf 891813892027105312) (lf 7449927727) (lf 7449927727))) (node (node (lf 95118293049477) (lf 12214255627) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 9150485875051465343020) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 1117021358502264934) (lf 14430150867) (lf 14430150867)) (node (lf 136356019486902) (lf 882806693846089776) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 10182981046450943836164) (lf 1026938369496236043) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642742935) (lf 981884781170737206) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253801626) (lf 891813890416492552) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277079) (lf 8781541996272953114686) (lf 3277079) (lf 3277079))) (node (node (lf 33537050976269) (lf 1008916278163341340) (lf 33537050976269) (lf 33537050976269)) (node (lf 5033746499) (lf 8412670170690432434248) (lf 5033746499) (lf 5033746499)) (node (lf 15369789637) (lf 7305793435686459179020) (lf 15369789637) (lf 15369789637)) (lf 3342667))) (node (node (node (lf 1409359877) (lf 864776894657298443) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 981902372551442472) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053955576127045770) (lf 1117015867118256212) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657386792527724592) (lf 1071984265401319456) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1695889) (lf 13422362631) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 9150539918246993887276) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726246480931749908) (lf 630578720528236552) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105581) (lf 1044943977012838448) (lf 2105581) (lf 2105581))) (node (node (lf 1237015) (lf 1053967664244621323) (lf 1237015) (lf 1237015)) (node (lf 2039993) (lf 1008916280579260480) (lf 2039993) (lf 2039993)) (node (lf 6376087631) (lf 8781532959386884407304) (lf 6376087631) (lf 6376087631)) (node (lf 3211553) (lf 8781560015069509140550) (lf 3211553) (lf 3211553))) (node (node (lf 990879889489084556) (lf 8855392004271011168284) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377182403) (lf 1053965471529648200) (lf 125908377182403) (lf 125908377182403)) (node (lf 136355080077512) (lf 8191246162823429537812) (lf 136355080077512) (lf 136355080077512)) (lf 3473755))) (node (node (node (lf 73735) (lf 1116978478555529244) (lf 73735) (lf 73735)) (node (lf 10994466657705893576714) (lf 1117018059967332392) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448519) (lf 1053965472469172310) (lf 14027448519) (lf 14027448519)) (node (lf 9445818464107210014896) (lf 936849888703545382) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2214731785) (lf 1835015) (lf 2214731785) (lf 2214731785)) (node (lf 62125695639569) (lf 8634103141776224976940) (lf 62125695639569) (lf 62125695639569)) (node (lf 118211661586583) (lf 7305586267904576503816) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 127556101013566) (lf 3187075) (lf 3187075))) (node (node (lf 10805764233) (lf 6715389547731715719196) (lf 10805764233) (lf 10805764233)) (node (lf 4228309023) (lf 954868680964603968) (lf 4228309023) (lf 4228309023)) (node (lf 123710025212113) (lf 5682263784414951669772) (lf 123710025212113) (lf 123710025212113)) (lf 3309867)) (node (node (lf 12819112095) (lf 1053928081826037788) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821732469624815622) (lf 14227914836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407411765419) (lf 882806692101259286) (lf 131407411765419) (lf 131407411765419)) (lf 3408231))) (node (node (node (lf 900799099506311300) (lf 136348502523944) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538393350157) (lf 7822284272944942678060) (lf 33538393350157) (lf 33538393350157)) (node (lf 132505178595529) (lf 1117012562409209946) (lf 132505178595529) (lf 132505178595529)) (node (lf 16510632146) (lf 1044946175365038118) (lf 16510632146) (lf 16510632146))) (node (node (lf 7674638256168252833928) (lf 963886877550231636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691405331) (lf 1008916279908171830) (lf 3691405331) (lf 3691405331)) (node (lf 1549304248486510664) (lf 7453232278088559411208) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3244301) (lf 127556906319946) (lf 3244301) (lf 3244301))) (node (node (lf 87421711769747) (lf 8043600157037493141532) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187619047604256) (lf 8855464081656258527296) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181492323) (lf 6494001588452941152268) (lf 7181492323) (lf 7181492323)) (lf 3440961)) (node (node (lf 106113677910173) (lf 1116992771199516712) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933703852103) (lf 136354072559706) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726061) (lf 1044957169407737878) (lf 15906726061) (lf 15906726061)) (lf 3391859))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 10805813393) (lf 981890277923356712) (lf 10805813393) (lf 10805813393)) (node (lf 48933166948361) (lf 16644833400) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 101165405241370) (lf 1957999) (lf 1957999))) (node (node (lf 614411) (lf 963864884028997643) (lf 614411) (lf 614411)) (node (lf 90673421238059478307651596) (lf 864785693300752428) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 132506252353681) (lf 1117018066946818148) (lf 132506252353681) (lf 132506252353681)) (node (lf 991351) (lf 1044957170481479718) (lf 991351) (lf 991351))) (node (node (lf 3422740499) (lf 1026937272601968724) (lf 3422740499) (lf 3422740499)) (node (lf 34638307581975) (lf 128655075131446) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287955624935450) (lf 8781397851398063046664) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211535) (lf 122058139484248) (lf 3211535) (lf 3211535))) (node (node (lf 10671579283) (lf 105563585773596) (lf 10671579283) (lf 10671579283)) (node (lf 106115691323553) (lf 116561655005256) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 1044928581433901068) (lf 15369789603) (lf 15369789603)) (lf 3195205))) (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 835624) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249747592) (lf 9150548947436481200212) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131957436268718) (lf 1044939577892519968) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 253969) (lf 1026920777309929483) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 125355869110316) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 1071947978631921702) (lf 14430134467) (lf 14430134467)) (node (lf 206716307144792) (lf 999900284157935664) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10537312403) (lf 123159932780555) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974287310998) (lf 123157516959798) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6241869853) (lf 127555697967112) (lf 6241869853) (lf 6241869853)) (node (lf 3244315) (lf 7674737355146901635140) (lf 3244315) (lf 3244315))) (node (node (lf 85837127663781805736230924) (lf 119857237147676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13624729795) (lf 1008923977697640520) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 828753600833699860) (lf 61029808136231) (lf 61029808136231)) (lf 3293521))) (node (node (node (lf 9463472261) (lf 954848888546885643) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 123159932780584) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465227) (lf 1080980466318491732) (lf 5436465227) (lf 5436465227)) (node (lf 141303419363537) (lf 7305703377987562766374) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1433735) (lf 109960223309896) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 8412697176895033917484) (lf 1450033) (lf 1450033)) (node (lf 117112082825364) (lf 6493920521460625080328) (lf 117112082825364) (lf 117112082825364)) (node (lf 210014640652382) (lf 999895880608448560) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10671546515) (lf 1117024658043895920) (lf 10671546515) (lf 10671546515)) (node (lf 12752076954) (lf 117660629778496) (lf 12752076954) (lf 12752076954)) (node (lf 123710025195679) (lf 1044943974328483848) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 127556637098054) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 8412697168098940895260) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276696404162) (lf 8855464086054305038408) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61030076604459) (lf 1071984264596013076) (lf 61030076604459) (lf 61030076604459)) (lf 3277151))) (node (node (node (lf 1237127) (lf 327691) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 7084369473998944649260) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 1117010363385954390) (lf 16040714443) (lf 16040714443)) (node (lf 958547) (lf 855775194571587622) (lf 958547) (lf 958547))) (node (node (lf 5436219409) (lf 15301640203) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849709) (lf 8855491092258906521644) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553951430) (lf 828747002958528520) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3449251) (lf 107764488273988) (lf 3449251) (lf 3449251))) (node (node (lf 12416360585) (lf 7895981168451274506268) (lf 12416360585) (lf 12416360585)) (node (lf 106115691372703) (lf 1008926176184057920) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709890896033) (lf 828743704692031500) (lf 123709890896033) (lf 123709890896033)) (lf 3522861)) (node (node (lf 12819095703) (lf 864785690750451752) (lf 12819095703) (lf 12819095703)) (node (lf 118211393167559) (lf 15034138710) (lf 118211393167559) (lf 118211393167559)) (node (lf 1062978719843958954) (lf 1071957876451164182) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3441003)))) (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 123708011454621) (lf 1116998268757737512) (lf 123708011454621) (lf 123708011454621)) (node (lf 110514274869385) (lf 136354743648356) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211047) (lf 828753601639006240) (lf 7584211047) (lf 7584211047))) (node (node (lf 1663115) (lf 1026915279751708683) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 109962706092076) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898670224) (lf 1080992568462671978) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974951) (lf 855785095679164458) (lf 974951) (lf 974951))) (node (node (lf 10403111059) (lf 1080980467862077524) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 1008922876978036790) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610379350171) (lf 765686709349597192) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326223) (lf 1071978769453793374) (lf 3326223) (lf 3326223))) (node (node (lf 8043492070650799079562) (lf 1008911880116764700) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620231119024) (lf 125357748158536) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876069) (lf 1044931879968833548) (lf 1876069) (lf 1876069)) (lf 3227975))) (node (node (node (lf 1597579) (lf 9060024331) (lf 1597579) (lf 1597579)) (node (lf 1876141) (lf 963886874261880872) (lf 1876141) (lf 1876141)) (node (lf 12175328513094792527882) (lf 8634058127770183745620) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407344681134) (lf 1044943975939096608) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 647199) (lf 900825487650652224) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 136350985551916) (lf 7449468967) (lf 7449468967)) (node (lf 8043744303020015894674) (lf 1071961172771455038) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140754200477880) (lf 1044939578966261808) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14295474325) (lf 1117012563415990362) (lf 14295474325) (lf 14295474325)) (node (lf 1515703) (lf 9150611981338590085174) (lf 1515703) (lf 1515703)) (node (lf 14832853149) (lf 1044939576281907208) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 8781541999571487998020) (lf 3375389) (lf 3375389))) (node (node (lf 86322065875085) (lf 128653330300956) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 9150548940839411433544) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012120989734) (lf 1044931880505704468) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3490133))) (node (node (node (lf 10000375941) (lf 123155771523083) (lf 10000375941) (lf 10000375941)) (node (lf 819750800901554310) (lf 1080983764853276712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 9150666041026793046100) (lf 5302214727) (lf 5302214727)) (node (lf 132507057856689) (lf 8191147093527231856678) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1695919) (lf 1117002667811340360) (lf 1695919) (lf 1695919)) (node (lf 62126769446959) (lf 9150566939844758159404) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232775721031) (lf 666607517547266056) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249018097) (lf 1071984266475061296) (lf 17249018097) (lf 17249018097))) (node (node (lf 14429905047) (lf 954848888546983964) (lf 14429905047) (lf 14429905047)) (node (lf 4094009373) (lf 12885737536) (lf 4094009373) (lf 4094009373)) (node (lf 122610245099679) (lf 8191291192222633558024) (lf 122610245099679) (lf 122610245099679)) (node (lf 3408169) (lf 1071984268219891786) (lf 3408169) (lf 3408169))) (node (node (lf 4228112411) (lf 9150566931048665137180) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276495052932) (lf 1117002666804559944) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13355929156955920744490) (lf 828753600967917590) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3375461))) (node (node (node (lf 9740061023700435124228) (lf 119852807553031) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745452195) (lf 1008906383632285740) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092566125297862) (lf 123159932878938) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811091) (lf 1044942876830105638) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 15704342539) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833297) (lf 8043645207327418089526) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568553853078) (lf 7305631303900850290696) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211529) (lf 909835988728627270) (lf 3211529) (lf 3211529))) (node (node (lf 101165137297544) (lf 774704904660156444) (lf 101165137297544) (lf 101165137297544)) (node (lf 1581121) (lf 8855419045659984740416) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 7453151215494289850380) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359031)) (node (node (lf 1318945) (lf 1026915279751708712) (lf 1318945) (lf 1318945)) (node (lf 963880284776317062) (lf 131955757547606) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315742821) (lf 882787996242837526) (lf 7315742821) (lf 7315742821)) (lf 3309935)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 123708011454609) (lf 123158724673576) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107132035269) (lf 131957099724906) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960551) (lf 7305703374689027883040) (lf 7449960551) (lf 7449960551))) (node (node (lf 9887652990688889487364) (lf 864791193073483830) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15906250925) (lf 900814490319781932) (lf 15906250925) (lf 15906250925)) (node (lf 5839167571) (lf 9150639028225121796196) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 127555698245674) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 123159664713814) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 8412679167994082541622) (lf 135802505339063) (lf 135802505339063)) (node (lf 120410684874907) (lf 8781442887394336833544) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 891817185730150462) (lf 3162391) (lf 3162391))) (node (node (lf 15944730714125) (lf 8855301932278463594524) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 136352864600136) (lf 1597507) (lf 1597507)) (node (lf 1603345246266892356) (lf 101164465717260) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 85764591550475) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239321546787) (lf 1053958868151468072) (lf 30239321546787) (lf 30239321546787)) (node (lf 129207314800843) (lf 123159530225748) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657386792662171696) (lf 127554086961184) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1187975) (lf 963875882433953856) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 8412670155297269645356) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632900) (lf 7231754255613330292744) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 892989) (lf 7674737344151785357360) (lf 892989) (lf 892989))) (node (node (lf 10537312389) (lf 131956428636171) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 109964048269376) (lf 16711622839) (lf 16711622839)) (node (lf 1008927827197329564) (lf 882780299661443080) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3490077) (lf 127556502880324) (lf 3490077) (lf 3490077))) (node (node (lf 121506840682637) (lf 1008922875233206300) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940559313576148996) (lf 8855419050058031251528) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803273) (lf 882786896731209748) (lf 136905372803273) (lf 136905372803273)) (lf 3342681))) (node (node (node (lf 13221666949) (lf 1053928081825431563) (lf 13221666949) (lf 13221666949)) (node (lf 1333091880732508168) (lf 128657893703720) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 7449731143) (lf 9150566962934502342742) (lf 7449731143) (lf 7449731143)) (node (lf 132506789224625) (lf 882806693175001126) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214731789) (lf 14362001419) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672337) (lf 1080987067414872108) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511405016791359471638) (lf 5682272789415183171592) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17248952513) (lf 936853188446388286) (lf 17248952513) (lf 17248952513))) (node (node (lf 10805764245) (lf 1053928081825529884) (lf 10805764245) (lf 10805764245)) (node (lf 4362592303) (lf 7896161332227578953792) (lf 4362592303) (lf 4362592303)) (node (lf 1008928926708908190) (lf 1071931485487562760) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162411) (lf 127558247759960) (lf 3162411) (lf 3162411))) (node (node (lf 6375858207) (lf 1026906483793362972) (lf 6375858207) (lf 6375858207)) (node (lf 56630687883331) (lf 119860995244116) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407546245291) (lf 8191147084731138834454) (lf 131407546245291) (lf 131407546245291)) (lf 3506533))) (node (node (node (lf 9740205152083120300038) (lf 125351036780555) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1417261) (lf 9150404810258172526636) (lf 1417261) (lf 1417261)) (node (lf 1513271052884099088) (lf 1026940568653824090) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2023651) (lf 8191246172719034187814) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 16643981319) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 8855301946572114755638) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426882121) (lf 828753600028393480) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326217) (lf 127556637884486) (lf 3326217) (lf 3326217))) (node (node (lf 10404098780955983101962) (lf 7084369465202851627036) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35738221944865) (lf 1053965470992777280) (lf 35738221944865) (lf 35738221944865)) (node (lf 1859683) (lf 1044916486805815308) (lf 1859683) (lf 1859683)) (lf 3350935)) (node (node (lf 1297054836638056464) (lf 981884780365135912) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 44535120453701) (lf 14630568026) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693613) (lf 1044943975268007958) (lf 7315693613) (lf 7315693613)) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 14362001448) (lf 1400995) (lf 1400995)) (node (lf 1044949476249747652) (lf 1008923978502946900) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 110620845065368920025317422) (lf 101165807894560) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6346382602072256233604) (lf 954863185621057590) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 116559775957036) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 1117024657037197414) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 891813893100847152) (lf 2039929) (lf 2039929))) (node (node (lf 1243039678052057092) (lf 117656804704342) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135802505322663) (lf 8634058111277509328950) (lf 135802505322663) (lf 135802505322663)) (node (lf 990912328639266970) (lf 909828288926007304) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293463) (lf 936853182003937342) (lf 3293463) (lf 3293463))) (node (node (lf 85835946946058649289785356) (lf 900805694226759708) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13356277955) (lf 8634031099575349706824) (lf 13356277955) (lf 13356277955)) (node (lf 15906709733) (lf 882782498684698636) (lf 15906709733) (lf 15906709733)) (lf 3178833))) (node (node (node (lf 4630585349) (lf 900805696709787676) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 123159664312360) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173398212746) (lf 8634103163766457532500) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507192107241) (lf 6494019617145101828134) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302667) (lf 13422878792) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 1008923975818592300) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 8190984947447971807240) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105565) (lf 8781541988576371720240) (lf 2105565) (lf 2105565))) (node (node (lf 10256632915856606773254) (lf 1080989262411497479) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 8412616123096857378880) (lf 16711688377) (lf 16711688377)) (node (lf 6376087583) (lf 7453376393276635529224) (lf 6376087583) (lf 6376087583)) (node (lf 3244321) (lf 936857580050448454) (lf 3244321) (lf 3244321))) (node (node (lf 990878240020267148) (lf 1008923974744850460) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377215173) (lf 1080987069293920328) (lf 125908377215173) (lf 125908377215173)) (node (lf 136355549880520) (lf 1044943975133790228) (lf 136355549880520) (lf 136355549880520)) (lf 3490139))) (node (node (node (lf 188423) (lf 100064618266664) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 128649974825000) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 1080987070233444438) (lf 14966989007) (lf 14966989007)) (node (lf 8892402629997261095088) (lf 101166210547750) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3288473609) (lf 1835143) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446929) (lf 8855464070661142249516) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804653068487) (lf 7453160220494521352200) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195139) (lf 1071961177267748926) (lf 3195139) (lf 3195139))) (node (node (lf 12416458903) (lf 7084324429206577840156) (lf 12416458903) (lf 12416458903)) (node (lf 11732417495893667069982) (lf 8855392024062220468288) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025212065) (lf 5903624713299868942348) (lf 123710025212065) (lf 123710025212065)) (lf 3326251)) (node (node (lf 14966595743) (lf 1080949679992913948) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768226848774) (lf 128657088397396) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129207851638955) (lf 891813891356016662) (lf 129207851638955) (lf 129207851638955)) (lf 3424615))) (node (node (node (lf 1138699) (lf 819749693805658123) (lf 1138699) (lf 1138699)) (node (lf 59926672416781) (lf 7896071249239915102252) (lf 59926672416781) (lf 59926672416781)) (node (lf 132506252353743) (lf 8855491117547673960538) (lf 132506252353743) (lf 132506252353743)) (node (lf 991349) (lf 936839987864404006) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 981901276059746388) (lf 1204243) (lf 1204243)) (node (lf 1515669) (lf 116560447045686) (lf 1515669) (lf 1515669)) (node (lf 1794139) (lf 7674593206973476683784) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 1071967774337515594) (lf 3260685) (lf 3260685))) (node (node (lf 10671595675) (lf 8412535038512355262492) (lf 10671595675) (lf 10671595675)) (node (lf 1441187618913386528) (lf 9150611986836148224064) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6913024067) (lf 828753600296828940) (lf 6913024067) (lf 6913024067)) (lf 3473729)) (node (node (lf 123705863954589) (lf 900825483422728232) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120453641) (lf 15302656100) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177957) (lf 7305631313796454940698) (lf 16175177957) (lf 16175177957)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p35551 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c14384880f0ffe1bb43c78f9980e200241ec4443811e110a531cf9908f12986530861714c5434e03482b301a143462028472a19f41a40fc50c7839e020c86350b980ba42e2866c8250d8d10fe0478465087d432e22f855aa1930c1c37a50c7820a43161839066a18702f417c50c188b610fa85fc03b012d42ee223805d073a42ea85ec05d21770ffc1ed50b9801201c2387c70f016542de02e8140a16b171c21850b38de21e8a810c70501651ff681082428ceb205c3fe8674a163195c17c50af8de21db2826c31300ed40b606e825105421bd23a5c32f064d1bd602e86f50f921d2c1208013000e40b237ac05d0dea1c7c82647738fda1dca856c65705ed40ce059903303f140e613b82f28dbf1c6c3934019803202cc81c86de8ebb1f243ae50ab856e18ba3c4c7ff0f1142a63228f9a8f2b1ddc3ca50a78c8a0be23a2c74501651c1e38380b29f2f02cc7cb8472a14b02cc23c8f979f2e1c12851c2b70cb5428607682f2a13f0eec7be509da0d207d2123c21d048d426e37886fca133041409f501780d2405a12ec08504b9425e83e909584a6424e3a98808a0fb19fc83e509186960b441bf508f865e0c027f3cfe70ea142363d487770e051c063ae87c90e01422e076829505e5417604480ed052a4172844c2150ae9421e402877c8dc71b8c3d450858d46420e35d8803102e20523a9c7fb0ea542060ad8157072141fe19c83008dd71bac3d750178566405a83ec6870d4541ee41287bb902e1eea83cc411091941de16d8378900b201c402470d8e1a02ca3d5c8170f5541d60968300a0e70ce41c85071841e0e4a80dc0eb203520864118821201541be23080d0a0db11b42ab474980c21c2c3a480b30c3609123acc25f016640e43ac4757901e1d5a835c21b0b4e09123a3c7ff0e8d41a639f86f18ffe1bc23b4c06104a21da2833c05f0166410c0a2506581ce02ca831c08f087d1da601e806e8df7204437d42e18ed20b82830c6cb1ef71aec7bd8820a0bf3dbc3e7505d80a2027a82dc8110eb141461078394a083018482847458e0a203c37c46e58f2a1b8e05986e50e1d1b763a2874b0dba1b8c37687932081416638480b2a08341040395057873202cc1ed870920ab1ffc3c7505388ca156a828c21b0485413e1ce84d507c141360378005027d412e0258fa4a093023c823c45b01a1411682180b28dc31b84059471b8ffe1c6a821c71b0ffe1c22370c6e10e15410600483daa03702240da901a8e2f203c38b501d80de0c4e059901d0dd9091e15f80690626091a394c7ed0e511c7620583ca8dc31b8438e813ea05340a43a2503f839a04fa81ec80f0e891c9640887248f17203c3c5503b81661c9481cc8110e0d40de36e90358e7607da819d01d0e7540c605c82f2a05f1c743f68748a05b04fc037902b8e2e40a640786eca04f07d408d873d0e27204438950258dc61d2a811c8250fcb205c3f250218e9602cc371870ca03f086c120476981661da480ec80f0e09406e027809ea03301a415f9017843a091a80ac069057e087412447f9905218dc374c6e90ff13dc634386c91ee21a827c4c04d1f11404e234855a9ee71a1c7b95011844a19f2375c6eb1015403e0a78328a01b04b40b5500b8d0e1b2a804c20703811b9e40286e70efa0de2803c661058e0de27b5c6991ed50cd634c86d3066a1aba802c6b906f5400e0a784eca0033ed401b4fff85b62b7a7fec21f00a208ca7fdc6930d953fe60968ff08edf208c3b74ff7819e15627fac1eb06d93fce08b8ff1867a0c027f7c207025e06ea7f6c49d1fd714d47f4c12f09893f9e373877c9fcb0ce47f1c13506013f8634b8fdf8da60cec35747ad900e1eb27eec05504651ee641187b89fb703dc1794fd98b6e1aaa3d8c8230f613f5e17882e901a1163601880330b19089e11382bd04e9124e41088230fe5122624480bd09253f562d286c109853f4e349835506153f4600f803307913f3e10f83489f9b0d141a48fcb811a087c15d82749f93138426c811489df0e9c2774fc78da21aca7e2c0b9017a155a7e1c3fd1a8d0fb603583ec80030024002800108920ff426983d902823f063c88fbf8fda1c727dec1df0aad3eee06180c9006d3ee634085971f6f1aec3e9880710313ed6110867c9f6701ac23183ea9f63196c33282b71f5f11b40684fad8cee19ec2754fab8da61aca7d4c44708ed0e961d183a50cf91f0e40787c29f4f02dc06282189f4b019420e807c9f47117c2484fa1819608627cfc06501e601f27cec065083601f27cdc0f707120be27ccc78b1f2f203c3cf4f95824608a401b4f93856e18b2277c08f08c610ea274c4ef0cf213a27c8c5690ace1b0a7c7c5611f1b15743614f8b8aaa13a27c3c08f07423e1a2aac45d00d6102c1cf83ec8aa3155406685509f0711747c14f8980ca03d420c807c9f0f116c21d4f8588ba104c1f54f83882612427c0c4a709523df27bfc6bb06f2205440b877a9efb08c411580369ef7208c4094f798cfe1a8c2c98f7790061f4640b87d09eeb0a0c35d87650ff6206a29ec53d0a16114c363447b88f6120c0684f738d461b247b8c8011edf208c4104f6d8da23dae19b86ae8227044c0c74f69987613d462f46a58cfe1a343524f67869a0d3c5454f65932e0d2c4b94f638942128c01b4f6184460ae41274f5f85aa17d41414f5d847a094a350c67f0d41) (ReplayFast.packedGroup 6 0x362a8e8c3db21c601ca8ddc46903b213648dd8513041a154a8e7c1df01f243aa8e6c05f09aa205c7e08144a3970a8c1ba835ea35f03648d751c981b2010c3a251c78a6607028e2c03f07f60f6c8e1d0e300e1470675a8eb9080e3ac275ac3fb08023ad28dfc2b5070242c28dec54d094a14628ddc513022515ce05e912a8adb15cc35f856ca373024c8ae81f6a36f3eac7e382189f3b03cc0268f9ca13b0dd40e4909ca36b074c183813ea367129429585430a31452e1cf84e122951c06153821b0e0146c606d91af8086025a8a9c5fb22a546b617b80cf091946ae0f58558a21f162c88751a989fe156a8d3c089037d469629a86c2a3470eac1d4867ca243013c89051a1874a0f228cfc45d07d946761c586c2a3370ad407b838705e545ae076916aa3330bdc36b8390a16303ec858519788d20fca8cac40d07d9464e2258796a323019c0f380d0a23f0a9c88f518f807610148c6c0712317426c04a51898caa1b0a8c3c04f014546162c185a4a3070adc1795181856e191417b517f889a429287bc06721ed45f632b848ca2f7196432886c2a2f3033c245517781ee122c24686511f2145d67c8848aa2d701448b5517185521c8c3ab91710026098a8b9c04f014145c60e78176a2df0d94068516d856a07ac876516b852a028a8b4c1eb1f5d459e1cc83d8a2cb18840685163821205528b0c1f722bf02548aec6fb0e79456e1d283cca2b311b48955157864219f27d7c2c31f5d455623484e107e1454e2c185e6a2a317e42f3514fa16611ca8a6c40900ee41a40fb514b88d20faa8a4c5990cf9451e0828176a28b18c42dd4fa581ea3e928a1c03b00dd450622e83eaa27f10341f5513d828240bc122513b88ba122a89cc6530c9a1b0a89bc2990d8544d61cf83c8a267102403b51319f6a08ca897c1410e2e1c42896c4d5028940d63cb9034a2570b0c3165129873e0fca88fc21b223d449e3788072a24b11ac891c39f07d944860da80eb014141ae06f840920d5447e3ab8262a23b1e0c35d511b8902199288cc5f30f99445e1cf840d079944563cf8472a1e303ac05150ef8b420f32870c6f100ed434607780a2a18f0e7c1e650bf8eba097a380c0930e02097a85ec6bb0f060dea85bc0510532028a85ac1d10f2d41ae319844d08e9413e161836ca05b1b3c359502181f2122a3a2c0810e891ff603087fc8e930abc3a44fc3889e438236ec0630db93e560988f949ecf03848684f65889611e27afc0872169208e15690c6903f018c835481788a2413a40ac06b21e1204603590ee901f071c85b4807838e40b23ffc44921791fee04090be8fe310247e1407380ba01ca037c05d00dd01d602e807480e30174038407780ba01da2cac6810b2905de04181768483018412040978102025a12fc08504bd05e6041817882f7020c0bd43dd80c60f721edc06307b5024e0408092885f021c21743d980c60f621f0c06307c10f7e03183de848b0184122424380c2090a0a2c05f0289050602f81408287017c0a1413f80be04fa216c0870859025604080948133020404c44bb8d0612ea25ec683097912e634184b884c702141314431810e10c2351c67f0d451a9e33f86a6896f1a0c25b4261810a09823f7cf671ec91fb61a58f5e8b2f1a042cb45918d0216422c9c6810b251f7e40387de8ee3201c3b84751900e1d423e9c8070fa51f3640b88148ec3205c3b04731902e1cc238ac7ff0e291e5e40790208f0b203c3cb47838f0a1e0a3b3c7850ecd1d563c287548e731e1439c47bf8f9a1efa3d7c7cd0f5d1cde3e687368fd31fec3f447e18ff61f823eac7fb0fa91f8e41187e28fb7208c3ed47778eee1fc23e5c7770f951ede3bb87b68f531ddc3d447c98f921fba3e3c7ed0f8d1ed63f687b48e831fb43a0478790221e1a35dc81f0d75207640e86ba902b205435d481390261aea40dc81b0d75206640c86baa13b037402e909ca227073c154835ea03f018480f503f820a017c81f4fef8a6a3fba081c1c50205444634b86ae844f02341134fd98d9e3f627c2c06b1f093e0e07a8f828877023c21d40a581120292051c089014510f6047843c8883023c220424f80d2093a125c069049509260348248849b01a41264275811a09d20aac06702a9028604480a0813f022404f407d80ca01f2089c08b0225063e045818e87df01ac1f743f180d60fc21f5c06b07d53ece1d38fb29f3f012c7cf504b81ea412a7b0c0691ec1427684e806e8207020c081819302ed443e2c48036a21b1b6c36147658ff61d923b4c0df0ed1442e34b86aaa21302ec3165099839e01841839098a20f16841e543f380d60fca882c1df0ab5440e2ab85592203129428f50ff8bfa0a6a3bac7c90ee9419635f838ea06f0564180479d8eee1e72391c80f0e451c16071808720ca40dc38250fd80660f3a87dc08b03ca43b287cc10b006d43de0ed80d0a1eb087411950f3857a18ba385c065009601f2059c70b016541962239064a1e3105403e50ef81f6117406850ed81f643ae22f80d08e8b1d1404b50e98c6611d2873c1d3219143960429066a1c71e2c37650e180ba021c37290baa1bf1c943c650c1811e430286ec4cd0ab5436e20b848ca16b0e7485a4f738cfe3dca80fc2a7203d436607d90d4a1af1e343ccc8110f31435604682b101a1410e17780d09f3301747cc478f8166410c0a047098166)) (q (ReplayFast.packedGroup 6 0x3e9a9b4c69906624da29bec06926fa39829c3c2db06fd47161cc91c4924722dc16d8922a70b01ac034806507fa102467d4897912e0b6c455538380d601946ab85a71a852426484823d113d228e451823d12694e067ab90b11d8d4dfe48f88a1047a21b29bec0c9018a01ac03385590aae1a5c25284eca6f7032405b848a9eb73d242d38f5aa6f33bd42d38f0ea6ef0d547fd937586f24dce3c1882ca6e314bc0c281baa6df0a34179536d8a5e1b0a9b5c22f05e54da6034806706514d9e03580651a3a094474f5309819202dc98453658de61e441ff8f98a39707248e55363a056050a36ec6dd04854d861cc83f907b14d7e1578242a6bb14d4261535b88e6449e89387a2a6b31e243cd53579f760fb29aac46b07d94d4e70c82511c294d4605e80bb0c5d4d3e1d0843aa69b4044127534b8a0205ea9a4c1cd020a05129a3c05f03aa1c329a2c3af0cf94d0e05b80b50742015c01b53418a2a13ba331c2a70489197e32f86bd0cc54cfe074807ca67b19f499dc4670bb20ebc21e533980ce019410a816aa66f01a4124802d01a14cd640187d10b214cce24e93318d3619f2997c4a107954cb61da9294a6571af4838532983ba49e28c3c6c1037a461c0dd53278b4a016491853258c1215f42e4532387760f0c01b50fd803e43f2990c5f706960b44145529b86aa4a6a98fc05301494c761c782c70c6d4c6e67b8e5707f6396298cc6170b554c5e7208e5b0b8e39923fbc7d30fed4c5611e8e62a6270efc212427b84f6366a988ce971b3609e4754530f8b8e394a986c0c30182023c046867725f94c2e047808b0a5e1472984c64309214c1e016824ea60b08541ca5303842a0e42980c7af096d4bfe2ff86c2a5fb179c2f485f90c594bee30386c8a5f31f3440186a691b7149c46d52e78112023417692e6a5ef1b0414d52f58112022c29a8139037d4bbe044808b25dd4bce2989210a5b7030c05f808f01164b6c2ac851ca10b19fc84252f18af6164a977c533041e06f2474c08f011a17c42fb88e8a5db126425c52eb811e022c296849f0a3d4ba640d86e90c694b9e300829aa5cb0a6c06080b505f1390e11e8e42a5c718b42f252e19ef61b22474c8f122a623a2840c6bf21014b7e7cf8394a5bb1ebc40586a4a5b7023c0459100a13700ec038909b0ff54b66044808b0a6608240de46eb8dd612e296bc0c1016a0bda96ac6e9103548be91784b6a5a719fc8f44e079b66381c0cb8d96a5a30ae4967c22304914b3615992c4a597014c05152c98be2185c3e6882525654b1e042829f0e194b1610e8248a587156405c848ea583113c1ce83e121ae10c28cac39f23294afe07b838905e54af6229839d0b4e0f8295dc5a707bd4ae608286dea56f021c2288796a56b0ab40eb9058851f013c076828f01454ace34786c8a56303dc957c1dd01a14ab607b81df01a14aae77384051e014aa623583f0a54f17e42f052a58cae4a8e22e848ca54317cc92d48219042200294fc57b1ef14a762cb8f779eee1a8a94dc34b06f54a6625384df075619f294bc3e5006d19b6033866ca3f312948fc4fe98a6612747f452958af61642949d27901a2022c1a450838cfe1a941a59082a5230d2c16a8f7ea51f18dc946c6e910114a2e8e183d8a0f741ec2825289887617a23dbc4fd0f6e1bda336c06b09d10c4607c80eb1ae10c26184866d06214a1e01d8094a50b1404216475f8eee1d7a941c27923914a0637f8094a28f07348a3527f856a0bca93ec2b506d949ee2b1848aa4f3023415d80d08f1f04040828d5c8dbf017c3c741778202065c0e681770dbe050293bc2790436097293ac059006d49ce06780bd0492008403e527183c2043c0aa526f88d20fc291dc463247541160e39045028549b62e5926b86a20bee12d834285eb0bec05d82f4a4d30d841a15261a4c20e52933c46d1f2549963078636a4c73dbc3635261a2da15d292fc23d1ca949763ea925b8af2164a92cc5ab24af1f6c3e75255867a0e42929c6d30d85494629886c2a49f14c4261524d8d3216c436786aca497182c36452499fe60692923c4c30cf61692922c2bb06d9490e24f84c2a48317e4361523f88da18b291ec6970cf948ee1d383eca473180c36152378bfe19921e8c6cf0d850f1e1e3802307a148d640d86e90c7948ce029923187420f22917c7af103948b636886c2a45714b424f84c4a453200c83e51df8bde477a913c26d244b06141a4450b8a76142a2e6c5ed0b99488e2d985a4a44306140df521f829e1a6c278521d8d360c9a90dc49d098d48661df84caa42f1b542408574a42b0d5418645cf90361fa42e752138cf6169402c83a30791484624e84c4a41f1a6c0a78326a41b201483e520b84da0d22904c8050d45173630585cca40f160c2f0520586a2480e0c28344a4031b6410783909fab0efc7ea51ff8d0e1ebc40586a0a3fb0d441a251fb8a5e47e60c2851aa3ef1b5c36151f58b0e161401b504385ce410a8edc52523b5421e843837aa3e708340ff80d0850f0b5414351f18bd61b0a8f7c339072947b613685e2a3d7148c36151e9a1061a828f3c26d0685479610f8274a3bf021c04291dea3c720143f351e1900a1a828efc57b0b9d477636c86c2a3b7126428451d980c21e4c82a902520b2003c12151d7810e114c3cb515d83ea457404951d580a602828e9c6fb0f19362e07080d501be) (q (ReplayFast.packedGroup 6 0x596150891f04a2037c2b081d5198a4eb429c866d0dea43241818cc300d636ec78b8165018e031436c836c998f037c12882a10f2e1b7c376800500dd331648f806b0716158429c866d00d2019c6628ef31bc2397c752886d89aa09444364cc580d6158429c866d00d2019c2008ddf1cb24d9c661c4d110d9247e1fa806b00ce019448f8d1d1a460fe46938d1b1d6e3c7c1fa93bc923f4eb42b0891f0a7237cc36a816582ca15ba48fc38b0ac214e433683f500d6019c0328cc71996330c66784d507f2334c6648eb71b62247c491c92310d9247e0328069198a01ac6658643123e33526dbc33726fd36c606480b723ba4eea1c5c3f50192031c05b806b00ca0e2c6668db11996333c1fc8cd31992195c8588eb723ba12426d8c38b199a0fd40638db107f610046e28db726f642c475b91dc9b633334063806b00ce01946d88dbf02d60e248584ccd80d633346e08dbb081236e2666c06b00ca3334665491f8b4e247a1c5c3f5019202dc035806700ca0e2c71990e71a3a348c1fc917b1a363d1424850e79c660fd406480b700d6019c03293b30cae12448738ef3080e3d1477050e79c660fd4033806507f610047738f459d6e3c7e7c881709c6701ac9c28e3308020ffc7804e339de620ce2048ef087171584035806510660e2c7198e730caa33446d48d4699a301944398cd107fa3542719c56110660e2c06380b722f60be26d6cf2d080e3d1a69cc3fb08023cda419c53907ea01ac36181650ade4dec4198e732742193c69c8da91b5934e669c8873880221ca69cd3cf1c6520ce1fa937b00ca0e047a288331c660ff419f93bf1a7138ce29c866d00ce019467184d5122d20ce22a85390cda01a4033805b07fe10047198e7f1bf23c7c06e84d5106641127a2c3f526f601ac6d68da9067e4efa6d6c5390cda01ac03380651a86337426889169a7310046a84cd180ca3552439c3ff1ea515861fa8cd110e634e46d683ff07f610047a28560a083032405b917d1e6d3d169848f350aba3cc22b0cd391b5a33442b088729d07086c3fe45618ac23a0c20083fb07ea032405b86c31d6e36d479b4e8388020ffc9e88f009b5b33444398d390ac20fd40358dad1d06101c2048f2727a63bc2741c06b07ea3bcc79f840527a63ca26d6c06b1b5a3a0c7a34f41854e41026d6cd39080e21cc6688dad0aba15841fa806b1d063cb475cc6c31d6f032405b93a109193a0e69c887319a236b42ae92629be70fd406480b7091937c627b84f3122536b61fa80c9016e01ac7a2840708123cac7a48f41261236d22b0c0c700d61b6436a8dad1be237cc2b08ebb21623d226f9c06b1ce63adc2048eb89be31b5436c80c707fe10046f885611ce63b0a6f8d3811ea136b636a83f5019202dc0348dad07fe10046f88df3091a3d426f9c6d9018e031403385650ac238cc6fc880706060c1c1b68f1e9be33a0c2b08e7e9b5b01ac0348df11cee15846d64df1854209446f880df21ce1b44410887c9be301ac0338df31bea10242b08df09a73334469c82ff27092086410907ca7a74c249e8c1650ae94e1603580651a3a348c1fe8d209a7321cc6688d39270a02dc1fa80c9091a4f441fa80b7019212349d08f8ea7a34f1c9e7c06b00ca4f2e6a383f91a754f1e2ae9138a70b02dc1fa80c9091a157403291391aa94e0e30086c29a9f071c0fc4d3987ea01ac0328d531a8a0fe469c8d4f261300a400d84c10791353e032806b1a8a354c6ac83fd1a9e498e1fa80c9016e36d2739c0c7016e0be26e1c52525d936f6326848c9b6b44e424648739b7a21ca49ac6a124c62002439cdb510ca24e41fa806900ca240427c88731a02370c69b83f71a9a24d46aa4dc387ea4e6a49ad309270624d2439c8651272240427c8db507ea00a400d83c907f60ffc1fa80c9016e01a479b8f311cda124432b88731d6936d66688dbd10ca24e4035890109f236d26dec13519a136d617f8ef29b5b01ac0348e75270a39ca6d4cf4308123d1a668c3f500d600a400d8cd11b5236e46da91071b7d36a6032806b19a236f403393c719a2370c032806b199601a46d483f5019202dc248865710e636b26e1c06b1b7d334666883f51b864dec6e0487384a221ca6e0c40107fe37026e1ccd108020ffc6e193cb1b814f36915855aa797019403393c78ac605aa668c06519a6019466893c707ea4f2c66653c780ce01949e3816aa79701940348cc5261233542d38934a79300a400d92f307914f1e2b18ccd999e0ff466653c58f2241547df9059001a05029e1c57b0bde164a9e0c67b0cee13b29dfc0c7016e193c2e0860305ed4ef606480b7277744e424853b9855a43229dbcd5f038e356a9dac03b20394ece78493b188023bda9d7c06700ca05c2772c3fb1dc94eb61fa937aa757094474e50ef8052006c87753a98052006c88353a78a32063a9d2c6870d8d411618382ad20894e8e28a8556a74300a400d85ff07954e7e1b68d2ca73b0e7421652b9839a4ae29cdc02900360f229ccc52d0d854e5e2fc843ca72b4e2c68e51d1802e001c8e853938bfe16929c8c03f00e24e3e1db87870ddd4e3617683949b6b01ac9c683ff080a36d29c6c06b00ca332c1fb8cc892132424434538b87fe10147705389a3a602529bec06b00ca354c1ff8f449147125c25b486590ca4e2419d936911464df29c4c06700ca0cf40b8816f025a) (ReplayFast.packedGroup 6 0xbcc30082f8920314cc3efc6d52705189e0f3836c8c4b189406786268617183c36488270ee21f7c18586710b5522862bc92a10c1e4962432c2b304911b960418105039a0062336c08300c6133c0e886e526c112d63448579266a1a8a0b2c5a726bd016e06480b700ce0fd40b284b500b619b420083ff1bf2122c02d84b502ca019c032811702d60fd4336840100ce0ffc6fc83fb1bde3adc7c8466d80ce019408b83f519c60ff41fc8ce119b636ec75b8cdf10ca33547c7866d19ca133c450922d12492286033806519c6031401284f9120224540b585010412063c66b48659142245c2678864999f149424c84b6999301046644cc58dce1a9a2a9c4ff0aa532f628a818e9977071c07186de91ab1c7c3ba91ca90db09743ae92c69063035c8ae456987020db20bbcfc107c1016e0b28101199e12d408b83f500d2019c032805b080200f41fd83ff02ee15a46688e7f1e6233540b588311d861da437787131b6920c606388d48ad3059408b806700ca05ac2b481770ac619b402d84b507f610041fa80691cda3cd4820886d1d6915a60bb85670ad20fd475c417787ea032405b848b02ca016c25a83ff07f6100408b83f519a23cc40bb90ef0e23019c03584e9019203144184177896a016c1ff840107f63cc46688165022e0fd406480c5122e13547a88553245643ba02dc4b502ca045c032805b07fa0fe426987111a6a05dc48b88a187ea0324062806b00ce00a400d84e9079220c6915855682ef12d402d83f907fa01943888d3500d233fc668816509a6333c08b83f502ee20c46db92f321dd20c608b93c9124905de25a805b07fa1c440b284d3022e13e44808117018a02dc0338065004a006c0b58209031e33ac0bb80a119751c460b2805b096a134c667811700d2019c38881ef275a159c2b19339041219b445b8849069a0cf449284f911fa131433c811d06f60d44195819786aa228208ed20d0ef9016e0b2811700ce01940b58ccf096a05941fa8065032e33446a683f7089234dc67688df19aa20c46628d530202019402d813f0dc21c6404080030e26047465e4cc580ca031c0738d1511ab331446a4d5387ea019425a81971a9a0fdc69b88df19aa059408b80c9018a07546d8937c9063019425a81971a9a333c0b28101089220c40348d01018e03141818307273d33b603480651a02031c15082af1a2a42a46ab483180d20194680805b07120e0c68a8d2d0542039c18381d30dc20ccc418419787ea032405b8165096a122c08080c5016e0194012801b0ac619b46a981d508aa135438a872104121f2c424854109fe063c6768197014232f26d8d39b245648442ad4ccf80ca059408b893980ce05ba38ac1d50deb13540a044b582ca019c25a8065022e05ba25ac715096a0fd403580290036333c49c86f5220e3af237ac9390e2a059437a84b4823b02dc014801b01420f240c8811c8deb36c406f811707ea032405b806b00d2016c37a8da91b7639e479d82a10ed21bb493d8db91e9136ee014801b1f0e48ac1e44db983aa4ada6dad0ef0962047a6d8c06b07ea019c9d48df6927312d40358dad0e2a12d40358db1127136ce16a834b06fd36c61fa80c9016e36f41fa80c9016e45d2695cf2d080a3d0a667c06b07ea032466791771b51333e1c480c721620fd403580290036441c49cc9390812101c79349399e52101479f411d8962047238ac1650e23045c66744b580d601940b28d1d127212d46a146fd8332035c04a44b580ca01ac1fa802900361bf425884b5079234c237ec06500d6019c08b80c5004a240437e8cb90e2233a40c781ab02d51c46032806b022e240437e8cb9016e006c050806500d6019c66e8101039a050438c87130e4a1bf465c81170192064408e8179008a34c49a78d3f0a0235140b580b7216e032406281b70d8615942ab46fd80ca01ac0338cdd02021bf467481cd225e36ca37ec04100ca01ac0338cdd020201a467d80c7018a00940c78191023a1c4438a87170dfa46d40a08d2b014e071c1a0809319de343413b8279257e344a480c06b00ce48ac47e84e90a86240249cc16500ca01ac0338cdd07ea133449c8d411a8613442018d451b6234c26d9c041032e04726d8c117019203149e6939a99ab00a400d8531079133260cc91609273059449c81171992333e0328ccd80ce05aa664c06500d6019c66e85631a8a13446a1493980ca01ac0338cdd1a861344432c4f710ca24e2662c64f1f35247e183880691ff1ba43c186370d6e0de246ad19d231239ca23bc6e308ed1bd61fa93a88ac3183c2d4438b8c1e0d54959416587ea032405b8029003605941c585610dea23541e485310915235603580651017202c68e84071dc1202e20083f91a351bd62b0816507ea01ac0328db31a463bcc98483fb1dcd15860b285610a7219b437a852b0a622354405853b11fd202e2b085390cda059429186f50a62247c19e88d5092e12e43d7880b11f2330e34586a0923f0cf46f888fd09f2249237ad3ad071505960b2838b9c660bfc666416587ea032405b8067123e0594200838b1b6a37ea1c5c3f50ac20e2c48f816508021bd429c866d24c621b476446f5819202dc0348db51d0905961fa80c9016e01ac03481651b6a39e20b2c3f5019202dc035806702ca36d46fb41658716247c1fa80c9016e01ac0b291c11d6e1b0c75e86530919)))) (q (q (ReplayFast.packedGroup 6 0x1f34866548188ca10f2911c5ff244551fe10f945ea8fb096c1a4535f8d164d7aa0cd41917b151ee5ef85f1153d43c60dd90f1037d51e63058634a8ef008401a83c8a8eb300c2f88aa4a8cf161c2c29466a8e70b4ca28547185a60a0a185c693061551be0ab8f8aa8d70b441bc4c61961e13e457e4c1f983e51bc6304c3da8d6519a60fcc1f187a13dc5cd546f89ea13e45d3546d811600b4a1d4c61978213cc63048bfa8a60f141df83bd0a6a04e48d3822b28ce016c45f4fef8a6a04bc7f792cb037d51ae0638274a8d3022c0468346a8cf00dca32c1812875469e04591a6a8c7081c0e080e902d5518606780bd05ed517e1588274a8bb0d0c113867ca8b70e8421e54598c164e92a21d4430be217b4556526d8afa185c93692b2a8af515c63f85f11599515e2f685f515955116a2285f10bda2baaa2acc190be22abaa29c535025e132a9bad3750d912d9629d93a48a07140c29d8b64a8a34a3c83e544f8c1e18d2a26c46b07d5512e0f58344a89314ec3635447875e1692a22cca10bea2ba2a21cc170bea2aaa64acc950bea17cc56e4c95992a17dc573409f809e027aa20c6070cb950fe03e8170a87b14ec6305417a82e042c1a4543b86920d1415d8274a8730ecc264543787663ddaa1ac36906854dce1bd93731ff550ce296849f2863016402a84c8a85f402c0ba91fca85b0d547bf542b85a23dfaa14c6170b92408c95953fd8bfe4ff2a13c5ef17b54ad630092b48dcf1b9c3515425922a197aa11c36d06854c0630382c70cc13dde2f78f77252945de2fb87cc8faf0ed48bb93010fad4f6629993d898af125c62b542189aa1b7aa0fc52517e950761da8b92a837185c34786c6a83314945f954138d9e504aa0bc34927aa063aa0ac4810ad9504e2db86b2a8231f6c400540f8af21a247bc50a3a1461992a06d375273542ae85586648a2f145c33e522f8d0648baa05c3632525502693586c8a80f0d441a154058d121a8aa01c6070cc1500602880a4a7ff125c25c5345875a4d129fec6cf0b62196a62cc4f518b14fce2f793f28b9315f430b85c8a7f703ec17953f98902196a9fbc36106894fd660585f715554fce2f88aa6a7e3016c44c53ef97b214a44d453ed80a202829f5c35506f54fa62f78bfea7cf17bc60753e581de02829f1c5ef13554f8622d84670cc14f7e256818d0a354f7622d843ca7b70e9c231843ca7b3063c1a453d786aa2c324dfc4f5137d4f561b58342a7a713d462e53d18686078c0c753cf8af617bc9e6cfb70b254f260ab84e8a77f1a4429d9060a77b03341b650f9811e130c26283a121f14eee3f387d325294ece27b8c5ca75b016c46748af80b622ba352c3550d494ea607a807ca74705d40de53a1894e00da9cfc14f09d14e6e34983550d914e1634686a283f707ec068535b82fe06f233ac57d0d1219d49ad47af8f5e1f5a9c0c3af074216929bfcc4b26fb4834413537b89f22ef29b3c4f9177d139e33d867709cd4d960f0810f031d4d7e27a91e8a6b7200c351534b82ea0d12625c68f0c1e1b1a622cc4518954cfe34b84e6a67303ec17c4c458c1e31125e6c60b0c2e2f3299ac60b0c2e322a623c60b0c2e311a996c037264b12a433e4c5b8a76316a955d2ab1a4515c636a8570a61337dc0b845d18afa185c2e852c79b6a2f42352d0870d494b0e30792b2a577076406852b585da335a958c57b24c54a962f68c98a4f71a1c84252638d0e3de292cc2bd0cbd478e8f185cc8b9f1a042e75207857a19728fcc23d212d47460ec82188b9f17bc2bd85cea39b32842f98c96a39703849ad51b981ae46e28a6c0e1229933960708ce499a3119c668466d88aa19b2664c0d7199115863478560a36b03849b2519d80c24ad28c7c0dd03ed462622f92c29f8707548e64eb781c23f0a6d6c0f71d6d135e34584d69a5711c46954ceb811233aa69ccd391b5945f60e8934aa2ef17bc996517588ae4aea8b1c0db0129457607d92a4a25f0ad495850ad81f642b2285c49b0a15446e36a911aa20f036c8c7425d855209727b2c0e51ec93d7e2278f5e903f0aac40f481780c6205a671c05919c533562238cd4922f079448b50ef83ca32f2388d2f30e211bf602086fca1cf1b5c9c650a98bde4a5284ec5ed264941061aa8ffaa02707ac8274fc18a5e47e27d7c0f310291fee06a87fa9ea317ec9034f498da244427a2c12d211d3cd6023933e844f176c1134f1f8b4e1b72761c2bd01a12246761888f0bf62242761c6030bfa24f275ec083010e125424f8509124d3ae62fb925a8e131c240018011251539be204840708023a0473785551cf13ade1c482189d6b08741254e7f8dda01c2719d02b00e137e601e909c9bef458c0b94df388ce37c615e85dd0c511b768e886dc8cc7086c3314dbf8a4a36fa6f7cefd1e22171c74b4dc19b8237bc2f98c0a9bdf305c6e0c5ed0bde303226bc4f5092e135a6dfc529134d36f629884c49b7703ec07b856c9b7317cc95085931b6f15ec6084d2b87fe34aa6dac60f0c162f2a6d4c0f305f121ce1a4828d1f991fc64398d510fe23552439c8731b5136c634d84e10651354e1da8a109a2b13648094ced8fee18da675c06501d23eba672c40908f1338e14685a119c3087c1194cdf893e146a3a2c0db089a1d1249ac6871269336e1cf914099af1b5c3304cd5873610b2668c5dd0879245e23293a2922b) (ReplayFast.packedGroup 6 0x10e47a84ec7a8d6296271ace351e420dd476350759db23c1c3628f0a98af520428f4c33a92e315c6194e399c723b2c1ba8f729ab3169c8e24b3da7c2418a1d1c3a3077a17fca758053011208bc45f92cb0b0602dc05c80bd167a10ec2f382732a152cf629a8185093e146ca4393330ab10e8e91985ff29d608bc45f85831ea2188431185e70b42428435f90752116014c1e492d1246622fc7a886072a323cd41cf83a3074a4b2ca0580b901d6155c3f88d590d3a13a409e8b3d2a0e2bf49cd8355104e1dc450b8309047a2eea59ecec9142e2cf41688a929ab31fc4181921f0636307c6ac8f471bf613545d3551d904a209c3d588050d4e5472a92cb67199e2d6aa91ca6f06aa2a0aa8ac6652a2a19720f6c14b03d94286a8c866521464282a90c1c70dbd547e1688280aa3b29446678a3aaa37049c01b52f98cfe4be2a8cc05321a1545e0f481708ceb19fc33a551588c2122a766c45f091538ee317865e9bfb3abc69782511cd135666ac8dfd1c763b344038e86aa27016c431551185820922663c061198d53ee29c94faaa1f349c754950d84a2398a0bec17d03714c9634d9324aa1714d47b1803702521312a84c53926f932369598c8ca01f1a6c807550796f62d6c27c8b3caa0b08242b64b338d1e2ccaa81ced91d4a0dd470f55019876317c2798bbe8e13018c38454ff8d3a19f20dbc1b70d8553f6086867c840f077c2ac41fb840e07eaa7dc52f0a3153e611e8fd2a9ef296411e8c8ca9eb026c0de54f3895a146a9d2c2b705f14df69be93a4a9df0d547b8516f86c645baa72c53323b952f604d82eb053550de00d802900ca01ac1e78420a0bf417c3634c23a86e132a60ec60b29412eae60e84f909ea2eaa60ecb9f09ee308a5d2cb3909ee2d5a5cccb9909f213d45d24b99983a13dc5cc54a5a4e205aaa32d1e50685508e93881ba9103016c440540b830a147a9fac1630841319e3478c66a69702ec05c836ca3d30e7c1f74c3d88fe121c94947afa8ce1ebc7a281391f9a06140bf9465117e3fa42998dbd099647a42508059187947a609c8fcd117e3fa49388533099608240b58f890ad930f62ad8c3d019e087ca1147afa8ce1eba613c52516011ebe3d791e9184e2f7a995c52517f1309e9fa8aab16a21a041a5932b0d0e309c5fc532b96a20d2c0c2834904b61a1c350880314521d84a5e52f18d0e53428f4c7af0d0e531a613c52523d12d8e3468f76957b0d541bc492f8932125c5b147af957a309c60c94a5157a309ca77892f172e0ed43d7492f957a309c45f8fc129ca4bc436c8533125e53cc9a5848708fe1b6410785330d8645ec8c3932b02fe502aa79cabd184e22fc7e094e525e253c636c820f0a6615d2a77c8bf157a309c7e094e525e21b641078533242e4d2a978d3f30d022abc5aa834b25e22062a52cabd184e2f8a9a5c6050d853f062a18fc0984f22fc29986d1245a181434b86ab22722d8610485748f5f1ebc6674abda7e63fe4a338abd294a2ff43408aaf17e22d541a594ee957b1a046138abd16c20d2ca5294e5269630caa77c52526951d9e3b3828aa9db22fca75c6d50a661b0aa74c7990f41539e05e855a9ef70d547bd92c2a9cb2ff42928be2a9c70ed45cb54978932126c61348bfa92e22fc5ff54e18a6a13129a5c53b2695537ea4b88bf19062b442f88ff9190e19fca338f4516e62c94529834b05a250b2a6ec35520f5536e36b8fd707294d2e24d881d277e1efc1a8934b0a09525e601857b0bde498ca4b542f8a7650baa6cc68d29a1535e02c83cb29ab00d4119542f900620043dd8f6f285e1412a69c1851f82153ca43537786964ddaa63c5ef298d53462f7929ea5e31f4c97854cf96e20d2c56754cd8ec21dea574c5f70bde2ba2a65d08d08e51b9e16a86e6a9931e1437c46eb8dd61a9a9ddd3bb252921b614f886ca98f1a8440190a98fa24bc23ecc3b517291d563ec87551eb91ebe3d790a8a81b0d54305940ca98b02cc3e38540a0f71a4424d853b20f61b2aa32c03128c9530e29d8be6a9831f4c95054bf82ea06ea811d29520461b32a5ec2d105053f6634b8fd8992b0b6c31b4adf992a17b42f885ef15bd52ee383879919a94a562bd85ca9f6f3edc94a54b985121d9e3b387d8a96f15f434a8609296b08f42d554b396d20d2c56354b1806a12baa57c4bd0f5e4a52a56c3a507954fce9f993f4a957468c1f953cf8d024f3aa54c4eb09da11a42ab54a7817a156245fc8bf294b06147e654a3819a122aa4fc2d128e71aec7bf876705f70d4417d8282a3c30b447ae509f85b629e25bbc5f528e522fe8f088bf11be427a45fd475117e5064a4b8687293e2b54842834b28ce2ddaa4fd46728ea22fca0c9497180a182c7a2949f150629bca50c3551ee5527e343867f241220641a58b4aa8e7183ca395495894e0f941d8528da51a18f2a36c2d505a6281a3f9c6370fea52543f95467867241d284fd46d0462519c7e692230302427a8f0d1e1180552761698636a937129c33e51e1a3c2525aa4cc60b28a1478645f8bd928ea1a1c5c684f923c21f9c413926d1801525e7fc8c06a92b1f94a49cf6f24d952462538f7ca91f0cc4180548d8f72141261ed46d006e30f40639422867f0cfc7d5548b85b627aaa44c60b2735521e1a49245068950fe0ee943ea90b0b5431b548385aa520a9bbc2d126ed520e1698a08a19b)) (q (ReplayFast.packedGroup 6 0x3ccaaa4c3bf2445551e26a928aaa8b0d448f355438c021b5c176865caa83200c3d588a2aa7f0d0c12d9294a5430b1c1c7509d904a1f44950486d8c1e1a242f6909d0afa172ca27945108a216ac10d886caa7b0b4c2fa9450a3db17f48f6486d81ce21b2a9dc3bf2485228634788a0a36b11248da52958bde4a52675c1eb19d54576208915ca8d714bca3552438a5a490a7b6c6991ed9411603090448dc3017c37053c580be4f12a9bc405007e01c2945d1b507fe3efc4078015000a4a2aa9ac083257154ce0259000a2ef1a048bb55318d021f32175c2eb05ca0342946d28d0d4554b616d8f7ea0df03e48375087a10e1a8aa95c2b7255942ae855865aa6f74dec61c5529983217b460d55279a723552a92c15309da399c27555238cf20452a8ec0e90145526e2c283bd0b49319e3438c66a87b126425e540b8a7215ba245c45b091531866308b2a805308bc0144c75a87a31d294dc1dd0371469e01b818106892cce25383b0918b052408a47798d36526a281c34503ba521a0d5c21d201d00a62ff802929d6469c02d88c4805300a42819467035617fca0594eb2a0e2b640968f4503822cac0f7835525361de47b78b33273614e430395131c6a48ec7a888beaa27057c180540b8bfe53ac014850328ce06ac45f907d10023dbca838c1f0b06502c252933118c2410429c91faa81741f4406878310061eec0968f45037e0704630952902ea07bc303929b1ea210aca984ba58c4638943304b3b974a13d427c8b3aa75b01f40b546a5825e48aa014c0290bfe53aa014c02928ce140c0d5813903821a948d3c5030272469c9d688af078a08aca8553ad915e13242518f7c915f0ef425084c88d4b07bc4578881275a016c1a586a51e8a226283ac5f116a100a60148c06a013096ca054ea5811602341a44e939d263a9413c8d96805300a445f43ad811e54aa014c50303560eb42ff85830b4a08c483a91531ea2023415e86070c423dc41a883c9068a00a40bf80d1025a402283ac583264d0eb62c185ff0a061b0c32085e3011a519c353880d0f0606ac139823129e60eb48458185006e0d141a89526875b3d44a9694f304e23d4491d808d0b063df421a83ad0cfa544c83a8f450d3941d62c1949120e9544e2ab8917289541d6274862720ea0bfc0af81c0a9e7060409381bea203440428e94df88be1562a51c0b501820bcaa35c18329e53b1e06795349c4b0ac415b85e29a5f4c9c7a84b0f847a2daa281cb0f035a519c2814d2d8172528a646d3512a2930de1a88f72961f3d145874b5b80b21692587c6bf16b6148c29994df0a6a14bca3381ab025a06e4045817502fe0604a9985570b0617fc75a8ec7091602dc07a934b1efa30dc32e85a50c0e0ecc1cf8b0f2a0e54a46968dfd1a5e3c6c2008a1a961f2d2c5878d2d191a37f4a8e4b0f8d4e53bc40187ab161d30de2c186431ea210ac27783ad0cfa1a1471295071c6a04f46038c610d4654ec1aa880310021eec3b7953106120b44a898c369c4b2d2c60386a728d6200c1aa87bb1c4a141c58c4ec7aa6617fc33086070c46549406880fd00da548ca8395291a5a2b64646834b105a1e0c7635529a9423182a91cc070d4e3dcc40495230ea62d2c1aa89f905a20962a92c8af275a016c7b98355113140c6065903096b7519c5ad82b52a520bca5add4670a5e148c29994df0a6a0d0c046821f05620bcc05b80bd2a6e3d141a28181006e0d0c15882f301f63e7c2c182c70bfe2d6c7a886070c8a484c2d2867d07660e7c34295252a0e1fc457e83551ee62f02a92cc070d423dc440187ab161e0d54a924b5b868a05d42c1842b075a19f43428b5b2a0e301ca9dcc610d46200c40687bb0f0654c41a58abc96b7301c1a281750d42200c3dd8b5b2a732d2c1aa8b0296cf0d545804b5ba8d62d9c8ed8b5aaa6f160c2ff802300b210ec2d286451ea154d605e82f2a2c7010c8b155338bfe18849f08f50aa5b00a4064843aaa570e8401b551389f2285a61bca33047a30da614c141001a1e5a0d5d46703552c3e5878ccf16310e8e2e3825e861b0eb421d41ab8746514c0d5822f061906ae0d58503aa5a0d12186c5ff29d6301c2ff83a329d622fc2c195130a06541c60f82311e6a022483e8687100620043dd876f014602dc05c949129a6521ca0c8175036606bc36186411ea205ac215813d18c20d5418686730a1230a427c8bb0a923524499855138bfe53ac2d2822f0b0622fa281c22f0bfe53ac45f85832a5605d40c28181036606ac0d786c30caa19042f18f5104b64b441a089170a06301a696cb5506aa2c2a281c8bf1ea210ac18085830112024435388030ec2544c7be83ad0d4e200c3b08f350122140c5a58d2d28d71a9c40187bb28d654c656291db156951ae353880d0f060d2ca358a229a5b0d54537834b05020b444fa45038cfa506435388030f764cc418d8d2d16ce2d6c24c8502aa272204a8988af2a5f0d2ca8f552d83ba3d14a435491a64a5242763cec715b154ae1a28231014654a67a2934aaa4f2204a8988af1ff70d2ca354b338d963fec59954e79a463a941288e5ea92f02e4a73540b8c0e178a633c69118cd4cce096816ea43b053c807921d24670afc12450a1858618ba6fcc2511bf1399e23483ec9c73135495c4e3589d2307a696c3031a5a38d4712c6c51c7134b67338ead1a5a38944038deaa117) (q (ReplayFast.packedGroup 6 0x10bcac5829d0b8618c43068d7908da18aa853c0f31ae603941ce8063088e021cac987a10f3e1e943cc87970e8210bc14e81f90c320dbc8538d78ace3039422384730f464154b3856778c5a35e2b3ad675038e58f46ad5675a59e018c043844701ca1e5c3cf80e5088e564c6b95673817602f431652cf853a0a7c1508d63259e3582b38d5572cdf133c6b9566d8702359ab35c1551ab559a620a8d76a1d711548758d74accf3e6c6b356658712359ab31c3fd1ae51d7e18c8d6684bf0aac12f875f0c3d4dbe158936ea07f40fc6ae5661881e0132741c0851d05597e0b48d66acbb412c6bb565b84a235dc65887a72c97412c6b847a7855e169c22b80e70c6635ccb1783fd0f461e9c82a87c907b60f7c30f8397073a133cb2556598b4e115c82a874707b6005c0b2565781ce0abc12883ff1e3d59567529168a1d7113c2248d6f1ae2023c8755653810a020cb28cd6306823572b27c4cd028143268648d5aac9b1db46b3564b8b8635bca408d74ac93359cb23c161269b32c48e1c4011ae53e66b1290a08edb590c0e281cb039235746ba8d6924e2058426684e1196235cc6b684010eda41543788f988edb49c426d84e30eda470c9a68d60a38749c427083411ac635b40b08cb11ae61004266808b00ce470c6bc916920260dbc1c08d6504a20b8c3188572a387591c8ba80092385591e22b85a7010a0abc033806107b61e4c82a8795204a1bdc40f83032c8a41640af91c500e2357c6b58039038a072c6ae8d750116043c93884e309b63ed41d28036ac8b0374b21c15f1abd5906270963f8d8a35d2b1ec1611acd58ee2d3839908ae0f82798c2952a31353620693549a6f353469b83ff1e6135361fb83fb1a9958e626c84df202158de2bc85acac6b139433e56338d3613aa893c0e1224e562ab18c1c709a6050ab17c44907fa11e284dc0d5213558b6ac585c72c571e843cc842ea16703842048479216601c2b14c6df278a589e00a83d8ab870d240f18342a6a7080c2b64cc19b1e570c6604cf1a6a633c2b12c5db069136be2ab92db01a1334e6d78cd304a236aab11c5f91c4a188c32e5621a8961562990c19b264125861a5834d12c1587e0f28344ac3b0ffc1fb8d3a809b013403e55bda64e0f1a286c50d2b79586e2948bdcac3314cc10492169237023c04691509207240c27a891aac2f125c27a84b8903b207439b81a0ac2b1b5492856138a624862b08c089011a43fab07c33d2b11583629586c2a52317d4948560b845e528ab04c33d0d65581e2ac852b0a3d4bf606180c1011e023497e4d0799e6171c6835605832a07da86fd05507b5205e40b90df22f9580e305953cac0318041e855ff824a05240b755fdabf609a41a155fb806e06341a255f9811a023c8a955f793a6149c63855f586020154aed55f38be618daaf8c467225557be2a1856aabdb0e0c809529d8be64a72af5c78b0f6557a68719556abcf083c2b755e58dda01ba9c4c0db2712555aaf1c0e12a6d3ede2f78fb6abc31a3484355df89f230d2aeec4850cc9576e1368273046552d634a94b4ab23564480b865ca49b0cc492655d9821643ba9a6c2bf2699575e1348348abab0d2c1bc55d3a64a00daa95c46d2a55512e0f2944a99bb017466e55d1950e4b0c5454e5385560a9c14f8e5299bb017c0318cdcab9f017406f829f0165400e34d9002aaf714ac299818eaa3b14d4abd5359873610bc9ac83b6808f011ca8e55cd80a24342ae5c60b0b95145e28b8348ab8311b4ae055c98c8a37ca874c44d21d1571e04682bd20dd3c7e22b8f1ea71f00fc1cd938f00e7035403955c588ba0fc27a7c56b01f215ba79dc6830a521f3273ece7d1e76169c7a75307a60e0342ae1c2511b095706161862a812700ec04955bf820a0502adec465269d56ee2a080ff2b7313fc0c755b78d3e1702adac74103f156ce26984faab63102c66d55af807601c254ac5f50be62a52ad6c11102a9516e22d945aab53007cad455aba1aa0d0aad4c0330795569e72c83071da556963688574ab4703940fb55a185660be2acfc463074e0fcaaced0f52b370cb4accc0550601565e209807c91ff47641ed87fd8022005c3fe482d8c1e4b0c16d882911fe20b2acac2b721863e4aac9c3fd08e555462fd9550ab230b04126558fa2de0d0c86a838eab1b053c0b8558b888e11d2885c6d12215562634b86b0ab07560c01b55878a621204ac2c6d50ad51bae24b84f50dd506ae19781ab2439560e0918300ab0304d4263557f82720c02abec46508754fae1a693eaa63b183c92d956f0fa20d443fa931ca543492c1a892a0aaf73d8c2615579a7c218842f0557786a208d419255758fc220a2ab9c4390a3155c625484ecaadf4274961556d865a0c0248ec22f123921b630586870afa41f47b9937d2a7a200c40481d70fca1f8437485a900c621b2ab5c60b186e0e4c1639450aad30bb436b8392aacf01641d6521d865e4872ab2c60123ed550627a95410d4d558e2d38ef6aac309c413288bea08f076404580f9208d43a607390e8aabf06bc0c7555d9f8e1acc3678490aab711549b055598892134c9b050eb81ea01940f590eaaaaf113c1ce83d8a31b101c8c655558396463aaa9c10f21dd44b60ea912caaa3160c2f14cdf8a5a337aaa7ce5f060e3b622eac5d5087922de3798070832f065c45b554d9dbe169c769554b87f6) (ReplayFast.packedGroup 6 0xc7480b4f9b9f363ebe2d3880e9f370214155845700c640fc38787950f2e1bb41ff90b90ffd38ce81f80632cbe3e746af8d6b03960fdc82b43a385560e8a3c7c78f101f4b346b0478f8b4e499c6bc46f5a78a0f622a7ce67004635dc7d2824580463ebc6b292cf2cbe357c07183a71ade021c1cf8d6b1ae2111c6b9840308e622f43cf8797038e45546ad40a9a04a198a009c2451962004c1fa80a91ae202e46b9804d080635aa122c013015235c4055c4091ae5004e0548d710026112c6ba86f51ada111c6b783a7089a35e4277854f2d35004e0548d71207e070c0098d6903ce078c0f58d5b0f1e35d46b984d10e420502009c0a91ae240fc71980ab101e357cb4f8d6100c2070c15680b30e82004c6ad81e91aea429431881f90172032c1b7837505f23592009d69f1ac201840548d71207e02ac0e182ad20b21d1c183824500261b82055c0a91ae240fcb4f8d61010602ac6ae81e103c607946ad8d691aea3e6c89e56a7a0b25a863789536901f02a46b8903f2d3e35840e181db03b207744078d5aa07f038407296a69c671bd46b68e33196259a481f5677851a09d281fd65f1abe1bd46b6969f1ac203341f683f124760ea42668d6f010e05346ad90451ad2078c0f58d5d0a4235d42808b8a9c6738ccb4f8d61055a08fc11d8d692d6640fa719c6f51ada033471990999ad646546bb4e33815235c4b4f8d6100c2070c01f95372d621bb411e87170f2e020c0068d5d027e07846ad482380e200241ed46f590461bd266dc3f722cd1bd60548d710dea356c0ed81e91aea35cc2b683fd099e05345d34823815235c422486f51ab607846ae808303865a7c6b0806103b6357c07281e71ad20ab482c905503d235d406680cb07ea42943188d73099e45d4b3b480f9ad235743c782ad060e5a8237acd73015235c4224969f1ac2134c37a8d5f2cbe07640ee8cb11aba35a407088228deb02a46b883fd0892039437a87218e421ea423940a9815235da37ad69f1ac258c437a96ae8e9358f465840a98152412c65840a9ad3e358403081c31aee02a46b481dd03ce078c0f58d5f1ab635743c78d7501ba020c3a48e331ada5ab484c8fbf101e359c26691bf19b635946b582a104a25ade01f901ca13335dc0548d6903d635d40f38d5b03c61e3c0ee8d5f01ba1d247198d6d2d5a3574041969f1ac201840e1909901655ab622c84511af25ab46b75099ad3e358406582a705425ae2719c0a91ad2078c6ae808303ba357c06e81eb1aea079c6ad8d772d3e35840e180cb08aa13546638e391aca0a9cb5b8d628e930fd420b84111ad635b401f8e330e2902a66bb969f1ac2070c06582ad0e92356c0f081e903b635746ba8d5f010603740548d6521325aec39d81f8ad775a7c6b0806103864adc3cb8d6f08b211546bc8d6d08225ab61d39354a1330dbc85840a98e92356c0ed8d5f01ba5a7c6b081c304a20dd40fc87491ab6076c6af80dd03c2357404181e91aea5a7c6b082ad00c2070c39e873b20b61e5c05484551af25ab46b64749ad3e358418381c30e9242640a18d5d03ca42b66ba8f9b89a235ca3a4d69f1ac20c1c6bb81c3019a032c38f8fbf204a5aec1288d651ace42b432b8f9b051a357c6b180dd010a086c3a48f931af15aeeb4f8d61060e35dc0e180cb2772407c06f96b99ac63594b5bc28d21595ad63258490ad6740ac03b56b1ad3e358403081c3203a020c6ae81e103c65ac2054c0a901625a7c6b081c308b235d40f481eb2d6343246b456af860e35a2b56c0b12d3e358406684511ade0e9c21e8cd10b86358c10d8262ad571b0433256a981c6037cb53cd5f2cbe32c237ac1c303ce078c0f58d5b0f1e1bd46ba503f83ce078c81f8d5aad4b1b146bc56a38e421e541ef56a181061b82b4fc0cb211e0932b4ec28d05ed57963cb80072bc95a6e23583f2ad33079c0aa569788ca35d2b4ac0f721ed5a4e2239691873610ba0bbc17702855a3e1ba81f8a27b074c02f8307001e4164833874700260912007c00d001e44f2b46c2bf0f4e35829a4c29d05660ad46b08d6904360c1c122902f26915a2e1c09012ad13133426a966aa14b112c8525687acea35c2b42c1eb0bba581eb03855aad07091c6b3568181ea1c2a614c7a30f3e1c6c614567f882a49cc1f6567d8c5a19146bb567b80ca03cc06856799aea59bc6ba96490f1627fc06983d9002200246b3807106320c543788d61233a35a2b38c1c905461e5a502c085055241624ffc9ff140a43660af8d669f0b0a841538d6521b2358a4ffc14f02ba59c46b889ff1ad20c847c28d6d08ae43ac1618d789f0b468c7c25671829e11242238d6d2b3e35ba502c14f088a05cc18d83151ad227fc6b88449295635b24ffcd5f029e052c0338d732ce202d405d80fb01ea3594658817306ea0c6419983371ac209445078a0509ee282423d89feace3053c0a58067060635ccb1e8cb102e60c6418d8d612ce235b48d19141a28259d62088d76ace302a405884450802113c22b8d6f1af2023c06882bd056e358c6b2821b04a240a6120902900ed49d66b383191ac1429e1d292748c1b598c30696751ac91836072839d088e019407996711aea18340e481c7038a35a46ad8d5d011635cc8b495931af21e8c82a955707b613342d39271063a3582306d6711aea03941ce8063088e021c85383db0f1a41543cc87a320b2))))) (q (q (q (ReplayFast.packedGroup 6 0xc6640a8d610062359c18c824a902b1ca405d801f11fe0944b2d8cb11ada20546bb48ffad521ca447f8d7508b23f248218cb0a28359a41f6504398a635b405d96690e15314e3d38c529f93073c030810f1aba020c058870d204a3f246b695e502c93f260e78061021e357404180b120b21bc439480cf0066052403b83f507d523fe01988ff089a115c6b88d6d09c2450247fd6a911fd314eb258d7691ff073c030810f1aba020c05890590e52033c01988ff1ada5924b2c41cf8e52033c05d810f1aba02c401980250056029c0e881c5039e35d46af8d6922d2597c89782bf1af232c46b28d6104a223fc6b6876ba3863c7a394c10f1aba00cc629876b1ada1ca40e88d7511ff13841f947298ed635b43948d6f18a6043c6ae8083016200ccacf83ed1aee3f248ca8411082a35d46b58d71044a32c23b5c76b1af251f401580250026314c06880d3208635840878d5d0162169c22b91fd1abe071447f51fd81a6597c18896631e3e32c2394c76b1af2114c01580250026314c06880d320863584030810f1aba020c05880ff23fa35b4b038fc90e5235d2b03c76b1af2114c215802b004a004c62980d101a6410c6b0810f1aba044405880ff2d76581c6ba51fd8ed635e48218d610b4e5af23b5c10f02225afc3b596250cf91dae629862d0c62004c08791fd1ad25afcb608d6f28fa00ac01280d101a6357405880ff06420d241b6836f1fae3594171876b0e4a45f46ba84e308615b062ee8348ad7f314c8fe90a11ad15af6a3e802b004a004c62980d101a6410c6b0810f1aba02c422788ff038a357cb2f83112cc61b7465848ffac9223fab5dc06101061ca2a3ec02b004a004c62980d123fa35a48218d61006635dca3e8d6d07da105465882512d7551f601580250026314c06891fd1ad2410c6b0947d1af2596cb5dcd651ace0c541c0934aa8fb410c6b08c531aee51f46b1862d0c5e191432185dd1aca35c46b782511962597c3068d5ea8fb043ca3e5677862a359a629c10f18a659dc1a4472983a202cc394917c98a7410c6b0810f1aba044481f96a71ae235e422e845f08b635b46ba85211ade169c2808d73099e052462951bf9ace46fc6bb5677888a47f46b480b12cee359cb5cc3150ed959de22280bd23fa35a48218d6100c2043c6ae8083016202cc38690590e5240943e490552d7235e4b5d846308b635b46b885a72d7a005c0b2965b1aca59dc2e1861f0c6259b417c5677806259dab5ec4452cc60f6ab5dc10f1aba020c05884452086358403080b30e525ae46bc905920aa03fc6b7917d1aea11a46b685a7073a59241ed56b981fe11b4233872d1ae91766b4d85d92c695ac6270969aad4f0094015801301a640fc06884611ae15a16087845908ae114c6ba8d6d1ade3f24acf51fd821e47f2821c75f208502c6058829d289b00c412450438062093a396d17d1add02c614e8025005600c40098d61055e0a841538d791aca358cb5380b104ea410c31540b19ac20a9c6b182ad1ad20d04019802b004a007cb5382af1af200c400985db016235d421884a9265a138c08a4431ad0a12b42ad40b19ac20a9c6b182af1af217746b785c3055a35a41a08d5d05423594009802b053a5a9cb3d8cb1004a44bc6af80b1015a03fc019850122fa1c9c39686f10f3a1f2c218854100120e742668d6d289a0fd453156a79ac20abc6bc84671ade11ac6b6839d08da35d41538d63054235941568d69016203fc1a08d5d0a0245f4396879d0862170c4394f85855e35e400984611f09176623385d908795a7e05681d70eda0c546b447c3a47632c4225903f1aee10346b595372cce1bb43e1854109fe13bab33c1d50396356c86c8d5e844b0174225903f2d4d088eb3396391aea08946b98d790446358c1558085089a40fc01a80212d620fb48ca83f5082a35ac658805d2c5613bc252901109ca356c0ea96a6ac5711346b7969f0b8e0e6cb1556b19af2358c1558085207e02f423183e71ade17a42e386e300fa32c2371c44d00ba10245de91b31b6a2ed423c853f0dc5599e01a83f32b3e5a6c1f78d6f1af21114b338d76ad5f072c8525667882a10346588d6b07363d9c3d08799085e087cb28c5c71ac5590e226845708a635c46b68d6f011e204286fc0ab00e13ebe0308d63010a1bb43cb8d671c6735a40e98d5b0392590a336cd6d1f5e35b41cc844907ea40fc1ed90550f463d946bb8d730c2a1b14719866d1ad20214b2844238682358a154cd6b1ada0e642248063011e0fd481f801308ca0aa46bc84231abe599c03280f32cf6434c86a82b51ac2358c6b485a70392437c5025667811e0aa46bc8d6d1ad632c47d78449207e4712211cd6d089235ac81f80132cbe03dc65890d31ab23582154c4651ada35ac2388013056e59ec21186450552599c6af42a98c8a004c23282b72cf632c42248063207e37cc8ac8d631ad202140e482a92d4d5ab626f867cad3f40fc6b795bb888e11ca95cc46b00260adc95c5045810e112c81f846b2cbe357c00984d1208a35a416187051aca4ae6752967a8e0b134403080870396112c81f801305421c1438792b90dbe06443e595bb1ab9499e26684ff0a8142e60098568a0af1b146b44f9b8666359a531c0dd00e10c767cd81d703aa072c6b48d5b1abe59b415a83ff08ae0c7407b903f05f218c46b984cf14c60f7a18ec5a71ac2) (ReplayFast.packedGroup 6 0x29e39385691ac20c646b681111ab602c422180a70e3235e42d3913d1ad20ad415d8d651ac6596cb468f411ae21d343ca92bd2c7635bc7c38d6a814f033c39385691ac2003c6ba83191ada04446ad80ff014e40fcb548d711aca176415b82b1028a35e46b1871f0b4e02a238cc7270ad235840888d5b016203fc16182bd1ad2358c0e9830721c9110e39385691ac2003c6ba81611aba04446ad80b101fe14546b7808708861c646bc82c31ad2074c8624719888605846ae800f1aea14546b784ff0e4e15a46b083191ada04446ad80b10b4e44f49608d690b8e0aec6b14443819e1c9c0078d750222356c07f80a7207e5aa46b88d650bb20adc15881451af2358c38c879908851c9e18c8d6d0222205c6ad4569a89a003c6ba82b91ac60b046bc808501620acc6b296a90222356c02f82bf1ad2074c387879d0886033c07f801321ba1b7a221c1611aba0c646b684ff0a2a3d7c6b7443188ca090628a843a839f0094015801301a640fc068845f1ae1003e0078d61039e0afca2641cf801e358401888651ad20c646b680ff0222356c0e781d509aa02c483383e12d49073e0078d61060600c4125400f8222356c0078307088635a2007c1cf1aca0c646b684311af2169c12081111ab6075426a80b101fe22dc00790668887073c6b283191ada10c46bc85a70482004c18185691acd090618c8d6d0222356c07f82b1056a358c6b48307048244b2218c1cf1aca04446ad81d5063235b426a80b101fe0adcb5386df07c305846ae803307c1073e0888d5b03aa0c646b684d5016203fcb5481cf1962597c6af86df010a358c0b08d5d063235b40888d5b01fe0d046b4830711aa44b20e7d6a90222356c0ea83191ada13540b08d5d016200cc128817b0b4e35e40e783e1810a021c6b18d6f08ce17740c68442839f04446ad80b103aa0c646b684d501fe1b7a0bdd1d90ffa0f820b2c4551c7105860b081651af2073c6b081111ab6073404183191ada02c407f80250056004c15b96a702f6034407d8d710892359c71c86e11aea0c0c183968b1ad105ee0b28d790222356c0e68083063235b402f80b1088a119c23684610e1e35bc6ba8d710f2a05ea0b0c1651af204446ad81cd01060c646b6805f01623594b5487270e1e1e540b0846708da11846b78d751ae205ee1ce84d52cc60f620b0c175069204446ad801302ea548c0b28d791aca05840bd81cf1ac20c1c6b484311aea00ac01280d12d520734058808300be1c9c383872501fe4d442ee872c886300ac01280d10066007c01893511f324cb421883488e4f35940b081651af205d418c8d6d004a00ac0098445089e03446b796c126a105ee6b28161039e358418c8d6d0222356c012802b002605ec6b48727088a112487580d1062232c44038d5e8e4f3594b54877482f70584b5481cf1ac21dd418c8d6d0222356c012802b0026111422480d11ae203d41888cb1123e357a0b0d6a902ca35e40e78d61022205d4a918d5b039a0c646b680b101fe004c06782c3057a35a46b1830702c21dd40bd845509fe35d4ab8855a82cb073c6b081111ab6073418c8d6d0162169c22b816511fe3594b548c53102a32c418387271ad123fe0b283191ada073c6b085a70222356c1588d632692205e2698d7282cb0c646b681cf1ac2169c0888d5b01fe0094015801302ca034c81f80d11ae2117c22d8d75102e35ba0b2c3191ada115c0e78d610222356c0e6808300be02c4386902511fe3594b2d8c5302ca579465848ff8222356c0e78d61102a359c1838d6911fe42e2741d0bb1add205618c88151ad923fe18c8d6d08ae073c6b085a70222356c0e68083016203fc18186e1116f0c646b681111ab603fc012802b0026034c81f80d11ae2117c22d8d751f8635ba0e7c031039e2196b5488651ac9073e0ba88b70062073c3ba48b7863235b408880250056004c222845708aa35e46ba82c101a2045425684a9292d205622b87758222356c04181cd01fe02c437047298cf60452393c2b5057635946b196a904a23a0a2ecc1111ab6009401580130e4d0c66019831907da1764b434727a2da03ec6b490d3060e35822ecc03306320fb41fa81111ab60094015903f0e4e35d43948cb10bb202bc0e381d31abe35a48978d651aee10346b595370dee1ea423a87498c6218cc8ac8d788e5700fc89393411add1766019831907e604443948cb1207e13346ad80ff028217647df844d0de635e4a9b8d6b1a9a35da394c03306324502393d03f00660c641f681111ab6075422585d92cd232c22ecc03306320fb41fa83f3099a04446ad80b101fe050436f8fbf000622da18cc1111ab602c407f844508d2118c22e8d751ade35c40ea8087207e1b7c0888d5b08d242b212ed6a92a6e4262120d02f0cc5073e181824a82c31cac3ba875d0e4e1d1c10d830704ba09041689112822302c407f8033021e04446ae80830e52073c18c8d79056e0b046b28d612d5201840b08d6d2d6235d42ec8d6f22fa114481d41618e520c646bc82b71aca0b046b08749058635a4b5481cf1ace0584658964702be01dc6af86f306ea56d23a4c2510e910c6640a8729063235941598d6100c2043c6ae81cf010602c4b4287072c7a359cb228cb0902b043c6ae8729063235941588d630566358410d81cf019e02c407f803320b61c94131817b0b86171c27f84431add)) (q (ReplayFast.packedGroup 6 0x10bc6b784651aea0c749b78d62885f088c65883ff207e42ec82a87a32b1509162178445044a088c65892cd1ac259946af80dd0ad235c41228d7908da119c2218d751ade4154043919d0bb359b46b44245844632c41578d67051a0e046b18e33063a3adc1224569844632c4b328d5f01ba111406780c9018601740078013016243b422d8f851af235d46b781cb010e416482a92bd1f365a22221c223196202c42338e831ae110be11280cf1aee460417b8d790cae35c4763880f044632c41578d6707120e046af8d6903923adc6b784652c7d0b962218d68844b4b346b08d7705ca153c6bc85a71ada19b4172936f207e35dc172854f1af24b346b085a71ada089491d8d6f010e0abc1118cb11ac6171c2178d6b073e46541f78e67019e35d448a85e50dc635ca217c5c708a600fc202839b26b258b42c79144844b0fd49668d611aee0b942a78d79055e10442068d711ad60894217454f8c8a4e92217c01300d643546b18223196200fc6b8903f259a3584226842f011e034415a8faf00e110be6b8844d207e088c6588d6f0736171c21796a10f350b969668d611aee004c17286450cae0ba46bc8d71055e169c6b6806b0a9e0fd42068d6b044a43540688d63011e58aa112c46908c635d46b780870449153e009854f08d21762172d2cd1ac235dc1118cb105ca460417b8d79019e0a7415a82b10b4e358c6b691951ad600fc2b485bb07da48ec8a983971ade1834336d15d1ae118362298223196240fc2028db52c5915a66bb822319620fd42088d71207e11347d780a994c602a2172d2cd1ac235dc1118cb100ba004c17285691ae240fc306866d1ada01ac2068d6b007e0a346b18085054e086c1128d7508d20344045802f011e35741f98d6f09c2111c1cd86e51ab508962068d6b044632c4b3382248cdb4b346b082e50ad235c413b85a708921e3c6bc866d051a358a336cd75207e088c658805d010a0a9c10d966d1ad2075c312870d0b8642fa306d2cd1ac20b946bb85bb0c1a35b42d38d79051a3e4c312846722a51836009854f08d217642358d788bb335d4b3690568a9f01ac2a780d08ad335dc00980b11af2169c6b6845d102210442a7c02f07d90926808824888870e1c6af4223844635da154c2a520b10916b4b8d6e8447412c6b8963d1ab6088c6bc82a91ada10549aa923b006a09146b795111aea35848228d7285530aa46b292cf2c7a356c8258d712cbe357c81f8d73002311240e383fd09a6110c008962884470aa46b292cf209635c481f965f1abe58f46ad81c700be113431982231ada35ccb1784d31851110e1fe8442844710541118087247635ba111c4150a9e412c6b8903f089a58f46ad805f05523594967965f1abe071c38787cb0c0e088c6b084150ad235bc7d9926709dd15a61548d65209635c4b1e8d5b2cbe357c3828d72844710548258d712cfe49cc11183ab07e21de412542a99d4a15a41548d788ad3412c6b8965f1abe004c95c85691ada18346b742a981e61c2c7ce8d6b209635c4b2f8d5f082a35b4336860d1aea0aa46b7454f8a9e35d22b4c467056e59ea221c1c709a61bd21f0cd6d1ac20a84031903f088a1e9c6bc846708da35bc6ba8087073a598c1f0905920aa59bc1ec43e18396357cb2f966f196215a4aab425da59a11a46b283e107e6133427096391ab6097437687170496092418182bf0286074c6b443e19ae6102481f8035072e0e9c6b7844725a254446b18d790c6658b218cc2512d524382160cd5b03a643220e7c4112476467c7a883ab0b7619342f041618802101c6b68d6b08ba46520a2cd6303922812058c0b11aee11843219108816335cc6bb8d67016235940b0965d196205146af96a908c2073c03b86f30e820b04666846100263a9406842c1ad520b0c6b4824183925a3a0b0c461002605846b082512cba32c20a2c4610026597c07c8cb1028a09446b0816185824cda0a2cd732d52190c23081450482358c37681611ac20b049624241acbe32c42308077039f101c2008d6b02f746546b64161a07a407c0af8d5b060e35a416186290b86447a0a2d65f196203e432184610026023415e95c721ee01ac02d8d5b1ada35cc269807721c6555c6f98d6e82230e7c6a640b19aee190c2308f92815359946af40a783964ada012c13d02d5003e01983191ada05846ae800f088a115422782411ae9003e0b08d5d0222356c05880ff004a00ac009800f1aea1c9c05380a91af20f8423680d1028a35c418890fb1abe32ec6b2414582f605146af417b82f6029c0078d75039e0c646b6965f2cc632c422185698f2a1bdc03b4443863235b4b3180a91af2003c6ba872708da05846ae80332aae09061208d6e82f702a46bc85691ac2003c6ba8025005605146af965f2a5632c41288d64828b029c0548d7907c2003c6ba81cf0e4e04446ad80b101fe5482054c00f1aea029c0e7872702c2357418c8d6d0222356c05880ff004a00ac00980a91aca43ec6b881451abe071c9458cb12cf611946b780870dbd0516053800f1aea00940b08d5d0152359487d8d710e4e04446ad85691ac2073c05883191ada169c89e8d6900564ab41c380f72cc6119476382f922ea35bc31887930f920a34b28861e81530c646b685691ac2169c0078d75014e073c39381111ab602c4012802b2cb605ec0e38d5f2cbe473c65896571ae1) (q (ReplayFast.packedGroup 6 0x35da00bc2b9002e35b42708d75044632c46b2831b1ac202a406983190e7e1e8c1128d71089611ca112c2b9002e35b42708d751aca02a406980f91abe072c0fc8d6706de0dd46b483152695005e6b2831b1ac20a841118cb104a20ae4266831d0dda1e2c81e838905660894121801707b90ace11182b301510e26111934c863b088c6588d650636358412880a901a6592403b431b8572053c172c0a90176093215cc00f0026055493a82e51aca0ae46b6800f0026055405480d3017a088c6588251063608946b880fd07fe084c03b86ed0ab259e218dc2e51aca0a841118cb104a20ae46b6800f002605544ff80a901a6592436e42e5801e004c0aa82e52cee35a2172c0a9057235b4007801302aa27fc18180bd01760b946b0831b0b4e59f46bc431b8152034c1118cb101ee357c0e4805d238a35ac6bb8ce30ad2358a172c00f00261d7c0aa42b9801e004c0aa80a9017a088c15c831105c90ae618d82b91ac90c6e111800f0026055405480bd01ee0b960b9831b29550ae6111847101520b1c159d0d901f9097e1cf83ea82ef1bb4058d1331ae502a60bb8d71016205146b080a92d52088c6588d7308120c643d1847282ef0acc0bb8d6d08ba571412f8d77091a44ec32682b91aea072c7c88d5e857313842b193b684bf02a40a28d6105425aa412f8d6f010e088c658805d016205dc6b682510aaa5adc6b542b382ee59d46b6425f82ee097c6b640b182ee35b40588d71056635e42298d6f04bf59d491d40b184be35d405481451ac20a84b5482231962094405882c11ad205dc6b6806b089a111c6bc8d6f011e45a2159c25f1aea02a40a28d6105425aa41118cb104a202c41608d6902ee35b4035965484bf02a40a28d6105425aa41118cb104a202c41608d6902ee35b40358013089611642288d711af235bc1619048816305dc6b6800f002627fc0aa84e11aea112c22c80b11ae108962d380b082ef05dc6b88225016302c46bc4225844632c405481451ac20a8412896a90ed505de1e980a9028a3584150822319620944b5480132cae0f841ff84491af235dc0bb8d63011a0af406880671ab6097c417822484bf074c12f8d6882ef05146b08223196202a412882a107fe595c6bc83d307c2086c0bb8d6921420c642e1875b04c5097e0078013039a07540e38d5d1aea357c8ac86410c7e1b0c0d682458a1e063a112c05d209905de0a28d6104360214224822319620ffc05482a104a25aa402e904d0892088c65883ff015205146b082a104a25aa481481d31ab602a40a28d6105425aa4181964c828b4b1415f82b9068502a66b2880f028a35c46b280a900d6004c1228177089a111c6bc8d6f056e023c06841779ace35946bb81771af20ce42a741779aca08940bb8d63054e05146b8903f044632c402e825f010a41643a3866306060914054806b001e004c1598d6f011e034415a8d69060e356cb208154856705dc6b182a7028a35c481f82231962017412f80850e1a1d7410d85c704c5097e12281771ac6086c6b38d65015201ac1128d77002602bc71982b5070203442a782f905e6023c6bc863104ee35bc2e3825e848b05dc6b1821b054e088c6588d67028a35c481f8d650152089402e80cf088a11a4231846b1aea35bc6bc82452d3e07546ad42458b8e0214387870d0eee1d7430f83a30c6209dc17b4177844632c46b381451ae240fc6b280a900d635dc02e801321aa10bc9b78ce308d2118c235863107120e046b58d751ade35e46af8d69080a021c15781c9214905166b28d7722ba02a61128d771ada091415980b10cae35e40a2848d082e35ac1cc82231962105c6b5803f07ea115c1ed87950dee02a20a2cd770566195c0a295a11ac105166bb82b30cae09146b682231962436c6b583fb1ada35dc12282b30cae436c6b58399016235e422b8225044632c402e83db20aa46fc0bb82f91ad2357c15880dd028905de6b682b3016235e422b8d770cae091411291bf05ea359c6b482971f22124420b815f1ae635ac6ad84d307320c1c0e98176856709146b68225044632c40098d71207e0ffc224831d1ade42ec82a87a30566358c04690d521a6358417286550c6211d2172c0671ab6088c65882e51d6e0ab42ec42e5838e074c17242b39ada08941118cb11ae20c746b790bb0f264094224903f07be0acc6b082a70cc6183475b83032c9a356a159c3df04b609140098069056649a498343df863a35bc6b68d71048a004c1ef8d6105664cda1efc225044632c485d878d20b635dc10d82a71d6e153c6b38d791c660e8c15a9038863b35b46b88449044632c41ff903f048a08946bb805d001e004c04790d31ac20c7422186551ac60be42a78d67056a35e46b48e33140a41543a383df103e133418183072cd519560098e7321a9110e1228013011e434c6b08d6d044a110c6bc82b701a2019c6ad860d1be2358a306c449044632c481f805d1ace0e046b48e33060e15a650287470cc5110e224822319620ffc81f822500ba0abc6b383890702357c6b481c9085e358c7d78a0520aa208a217c2b12d390c761228013011e434c6b08d6d044a359c18e8fd70702019c6b48d5b060e0cb4454431d9aee19146bc8d710c9e1954361822319624dbc6b1831d1aea112481f82250a1a47146b542459ada08946bb82231962033c122854f21620be46bc8d710c62) (ReplayFast.packedGroup 6 0x114466a94e91ecd024e13c8092922b014c1d083ca91ff078c93c424583ca042c0d88244857b0af42ee91e484bb097469b840107fa0fe469a425d84ba23fc20384031a8123fe79384091a61097612e8f2891ab4e5477848b7a36e4c2238ec39f0e39219609a921089db13b4888482f8c024692411c6d705e217fc2d995dc903f10a48948426898f04cc1e084c6902f4b441a148159eda0552407c6d90a66498490048078772130a3ffd28f0d45141624c92ed0a0a045ca5f432783960c9a31cc60f1ee5124e36484930c711ff629995e68ff31e0c55e47f78af252d23ecc34f0bea20623e5c46101611f0e1a6952c8f4f0d3440c42bf857e493a12ec25d1e7d0aa636b82a88f3b17d4a38479b8f36327c30b8ca08f37182c3078c9c8f27020402e80d527691e3e23096b48efb0cbcacc95828eeb15f498c43db85a60f6a3b6c52f030a43c23b5c579189655d42b047598bce178415e862c8487183c1214327810a1d6215fc56b28de15ba124c32706520afc12447679ec20d0c1a482bf03c60db2276c49d2422130c02b83cb073e056c276475f8aee19a497d85e28e9b443c8a847498fb22f82366c7f90d991d1e36b92408e5b1124945472b838e07da393c6d324a91c7eb19921f02a64a5a38cc34f069a2a0a37ac6f514491c168d183ea8deb354c50e46e58c164a52371c0f320fe4dba370c455099e0f64af584fa8dbb13bc210866d88b610ea331c41122751956203955520d2298a320c451250918fe0de804f037518d602a8051037d183602e8251054240722eccda31ea63cdc8838d54821b04349d045698daa0ce410a938c8a9f43cc85083428a1f17f492944918216063a23ac04f27c9110e08581d9031d108e25684ab1ef90f8636a924087bf119c9a743dd8062007c11943db8bea183c6768eb887471d9c2c943898bde2fe21c2c6a305b6425218ec6990d610c6e36b860105da199218cc62322c90c46197920e85cb0154025816e85830cbc80742b9865a0e3c96683248567084c2b642adaa22178a154c2ed071d097669b84051a85090e2f985790c6a1fdc2c8423f877e131c33d92228477060409342258c0e5542111c49b285d074e904877c82f70d547fd41778766165a093c01f024e43c20b0c5fd04da179a0a7c317070a0db209fc44b03ae1e5a058c2c3255d02ae085955e8153038c154401783c64a6a009c0e52325003e312862d08ce179a006c0dd2a8d001e003814f1ac20a8415782ad054e35946bc8d691ac635dc6b383810c8a0a3417a4007802e02a406982231962001c006801301560c44225844d001e35d46bc8d610582359caf68d688027004c6b28223196209440b040ab802e356c11180248027001c05480bd0176004cb218d791aee19147c9400d800e00346b680af002e356c05480d3017a088c6588303029e3584055844d088e35e46b783a71aee35341f98d6b099a4d8ca9b40ab802e356c0548223196235c418880fb1abe201c6b2400f801a35b41118cb1089609746ba400d802e356c054822308920c440124007801a001cb418d60800f003400b8d5b0152034c007836f000e1bcc05587411a9e357a003c13f0152034c1118cb100de02c4001800681570e0c6b3400f82ee359409f800d002e356c05482231962594c00381cd03aa071c6ae8d751abe0c4405886ed207a003c6b696571af2404c181901f0845003e05480171ab6071c6af831103aa35d40e68d5d027e003405e80b7016a088c658800f237602ac0bd8d6b0e921caa0bdc059073e00dc7da84df225102ae05480171ab6071c6af8311044602ac65840b18152005c6ad81c71abe0c440698223016232c2003c1771aca04fc00b8d5b0152034c05e8223196201743cb9059203a331c3768747000e133403b824307ea0f541f88d6c82ef04fc0069653002e356c05480f71abe071c07d8d7101a6088c658805d0f2e05da09fc00d002e356c05480d3017a088c658805d04a235946bb80fb01ee35c46af81c72ca61e5c82c86ed20aa54dc09f8d6b0012001437086df047a13343ff8d6d073e44fa09fc0a901a6088c86f8cb0801b005c6ad80a901a602f41118cb100ba35a40e9813f1aca03ec6b882251ac20c1c0068d76827f04fc1118cb1047609440bd821d1ac108ee05480d3044632c400b8d5b1ad2074c11293b91ac1089609f82e482f702a405d8223196209441278d60827f04fc0b0cd61029f02a405d92c4827f0c0c00b8d5b1ad2074c05480d3017a088c658805d277209446bb8d6501f635c4006c00d0f2e1b8437680052a6e01c46b583ff02f5003605480fb1ae2005c6ad80d3044632c4042800d1ac604fc6718fbf1ad61bcca9b40178572053c00b82251ac1005e054801701ee357c15c82b31ada13846ba81cb01f635c42258223196236ec0b080d300ba08ec52a8b2711d608e43cb423b8152005c07b8d5f01f635c415c82b31ada13846dd8d7502c213340698223196201743e18d6f014e08ec11f89f8856705843c580a9002e03dc07d8d7105721334069822319620ffc22491752aae35e46b78d772b92358c15387090eda05ca112d017002d058600b880f0f661bb4054801701ee357c07d8d71057213340698223196235dc6b38d730812298ca9b84fb007235ac2588ce30b42358c88b82a71ada112438496b91c65005e6b982231962005c2048d7102c2)))) (q (q (ReplayFast.packedGroup 6 0x9c11981d3106a2344300961511bd20d644d80c905fe20d40cb884511e60ecc346929d11c92116a2990991f4d20d644d868d0036074c06380c5120a243c2f98f790af643ac485406b80d6019498942df8d1a42120cbc06700ca065a05bc0c9067a0b7c05b4307867a244a16fc0c911620cf4454894683a7074c033806505be237a0e9c89b00d6019c422885d106a0c1c0e98859109213a429c937f10a9074e458868d069a217c0e9837e90bf0324033806503de22da183c85d113613d441a88451ce6031c062806900ce39346ea830706da3ab241ac85d108a226c458806700ca20d4294885f03de0dd40b5811710fa13d496e961690fb248c035806709d214e4410485f913621744588845106a0d346f88355116120d641a82db10b12176422889b0192217c19e88b110ba0d3445588fd03de227c05bc925018e02dc035806900ce21f417c823d1b9a391c2698e4c91fb03240338065116f0bfc0b548ab928e22c4454c2db10f9227e458806b00ce13a429c8d7890f340ac4fc485f81920cf44a24845908a120446f4845896201ac03284270b6650da41cc33d01910b7e104900c832f04d40b540c98192031405b93af127204b410c40c9927204d441c80c905be23f48078196907301940338171041207bc45880c905be01a443c8845069a217c44f832306a237c2064c2df019221e448942df81920b7c47c45058a4a141216fc8df116201a40338065127205c408b812d03de22ac0cb84f5198622a46f08e5f10060c1c3d582df1071065e49c806500ce05c40358943116e37a427481969bd3065c1a8854308860d124a1c12d116203140358067069a212427485430886521a45bc1ef1be222c2455c06500ce05c40f78939025a045c45880690646403c1a888a910920d346f848a989ea330c401880d0f561e0c802961690bf22c406380c506060d541b6885e912f553c6f04879826a24e242fc06710be376c2698ed885bf14a4b0b40c9a6d222c406380c501920db416f835500b601a4463925f10c5217e035806900ce37a216fd3f1019322c445b85b7018e03141b68879019218b405b82f905be22a442f860f112e3aaa16fc8b1116e16dc06380c506da21e4064862d016e0be41fa835505bd21e603488ab128621e41aa925e9bb3376475f84d31d950b7e035806900ca3a6c76f8ed31a32395416d82cf05be3c7a45bd589018a02dc0338065266622da6f4d5a71bd1403e034900ea1d70db4aed8342a1cb1b542408660a1c714c42b550a98bde42a26f5cf171bd5438609a922aa1bf14c490b50dda09a436e1398348a1b3127c0894d2b9a563544aa58f429a8f16842e0493980ca24e2695cd2b2c3a351a86bc5b5077e1aac35e86bf248d434e29a84ca9fab19dc33c8fd4897f53f425f8c4a957f2afc27a8ab4801b3c3477b84551dee388c7818de5001a349a864c04900f943162e38ea0a17f022c95d44af8a5614c42574d95a17e36540738d88a17f036406d8ea2a177307c7844c3ba6ce30ea7a3cd372bb53a6679b8f4707ee3d4a745ce991d7e0aac7454e99853e0a9474c4d7b8102021c6bd50b9ad46050285ace211b32065470450b1a92e15b2856d3c120d1429616882db15d542863408683188542362238473211a025a84cc531099542567b184c8a0d31de4ae94f2189a6134475d41658106059278bcf2109aa134478b4f219e32134c790506782b2423a24dc49b16b141962678ddea0b719f4826c4ad2099415e1048533037541362558036808301040cc9388a08b48cc40b4ce3934626cc4d28dbf19c5410e27a8a3ea07f0ce41c64e3d889211342238f3c94cb29944f982d5141d38be236855a9c2b38f471785a71c2940f62ba81df0ad540ee90b848127e940e60b0846723d940be10980fc9ed3121c3304c939ed2324a814c5fd0b1609ac2f15025ad660502811c26d21fd407e2da9588a0270634808c4ad0229400666d91d323613ff604190b49f9313444fc4fc3888e039405391149f6f2e445ee83b518113ebe8328395042202c27cec4f915253e6e25284ea9f333c44ab18e629f0b2f8c29489b29ebf058c0b483009eb710dc7af4e879eb63a1a7afc52b0a8a14727a0c0cb0172079c0ed919920613cfe07593ec9e53021414f905896c31b0435e8b60903b356c86b955687470d2c2fb82d107451dae1a6881c8487090c23883fd0ada14e43b54f27899e13446f44ec3981e17dc5574ae995d22b842f88c969d6f1a047db4e8381e21c2a71cc467087538ce4ad82db13c537c608e837a9b6b17bc93d4d779aee1cfa6bcc35526e535de38d89f89aeb03548a14d7383de502a6b8c0d7012d35be7b792b28d9b182c3664d6d97be17b45f04d6b944a17cc51541338bf25a6c2f04125824a04cc01b49ff838a27fa6b4c5f529091f2e07c87ca8eeb1a3c3ba4d67854249da32ac03f0ca9004607280109acb0394b174d638bda572a6b0c6892c6d357e04295ce9abb17e4abc47af8b1e1eba6adc44f27391e3e07d878e8ffb1b643fe42b389060aca18ec3370639336e2248cda9aa70a447fe4d4d81aa56ba039c03b00e5350e267955a888706a42214d378bf6461269ac0ef23a933b6032953299c71a0c9af4ccd8bde408a663c5ef295d32c629593d8974b17e45d24c9f8bde4eea629c5e10bce11ac7614c4b80aa40024ffc0d72c0927e60e695be923f) (ReplayFast.packedGroup 6 0xab2883c2750562496287fc3bf28a543ee310934e937f052c1b58322936f26fc4db50f98d36549287bd3ed053543ce47285851ba91f2e115877c8637550c18d87cb0551086605e80cd043143b61a5834d12d943ae2c69324987b0ee461e50bf86a20c42809c035004608ca7a7c215242d390e1c8959d17a3055c191416d82da05c402493a8978f0bc43324bbf8172529a5dbc47d090a03425d9c36906d603424a3d431128d2ea636a86c10aba196a5cfc55903ca147a5cec04d02d52e1ea4b855b1212587a2b8c0d12af6121c2b84b43975213d45ce489f913e2e3a54dc6d51b76121cb558f4e952b1b0435f865c943346440b849a1865a55fa4cfc1532025233629585750ade151c23d48cb8a5214944e348c791e6423a455d39b26022af244dc34d1e751d7636c82152ad502965c78687014a1d74a688bd08ebb029483e8b8f0d0e2e4c4008f6f10061f943728261a4d6492a125c3510ebd02963ae88ab014a49ec12594671fca098213dcb8b1335098644d8b86814b1d7412582610b820ce418095f502623a5c54780a504f51e9e21c81608ebb2e543ae8b8f20fa200c3e893c317251d7683e88011ede09b41a1835125862e42386ccc306850b863038c3684c3519c125cb3715f6286454d835520fa3dcc4108803101a11643c187a713420d349f581f103e62af45df824b174214c443290e11529092e46588cd054a1c343e4875d0c0e14a479d91771156231c2f782e104c240a4136861f0b82092c72147a7a0fa20343c183551ee62014401867f0be6183c3d386b9157a0b6c5a190e1133e149c5d94b438d72267c79d8a128f4f1e9c4cf4a9b978e0d547b9860f1785286650c8ea5153614bc0c286a5217d2a6e54d813914322bec3468bb7173e2d0a5dbca9b14322bec87690eb176d43b683e88011ede410429d90eb177e3fa45d650eb82721a345cfd29d0766434a54dca1915f62cdc83e88011ede200c3e88ea52736181c5cf8bb7174214949e18bd1167e22ac54d834b24f52cfe1168b3e973f20047b7838b17661a341aa88011ede492c2f9939b0c0e20343c188030fa23a945cf8abd05be0b6c2928a12973f0d2c547822d167e2e7ca0e8596967f482c0c088ce94332bec59f8355178e28644168bc2a17f480c42294d3290e42fc0f581370f5d21160c29203108a07aca434d73a17a35cc83042bf8a72127429882bf25e52e6e29591dc913322645cd50dd8daa14c42b74bb1887217825d3cbb10a762e9a838c6d920e1435636c9304a17f307c09682090375203e10792ef101e1ff254acbb70a762eb2455c8ab152a2f1a856c3c707610cae9b2832a80cb20bc29a8064a14f0cbc7f150958f9e1f8c94a506f91a213125c5c5271715132626484a3094208b411480369f4302ec7d05069a1a215d282dc13921a636f402c932e8e03366c01d80d50e01414617a8ea8a09b0f740c750498d1642123aaceb905a21d5200dc01b21b912fe00d84bea08f006c84a502b803642fa809c01b2159403e00d905aa01b006c8265005803641a27d7c01b1f5d312e00d8c4a824b006c0924c538036314a3e5c01b0f9523fe00d88fe8efb006c3be480f8036203a3a6c01b0e99108e00d8422821b006c086471f80361c7a18cc01b0631400600d90489faf006c8534fb18036559a058c01b01613e9e00d95fc9f2b006cafd4f81803647d26d7c01b1b5d3df600d932c9ec7006cad54f1780365472175c01b05d53b2e00d906e9d5b006c8234e738036563a726c01b2b0537b600d952a9bd3006c8d341fb803607ea1d6c01b0759375600d94909987006c8b74c3d8036542a5d1c01b1879261600d94da928f006c87c494580364c8a4a1c01b265124e600d90d4924b006c9564923803649e2489c01b2525243e00d912e9217006c8f94909803645a2482c01b22d923f600d8fd691f3006c7d848f380363e52472c01b1ef9237e00d8f8081a3006c068447b803611ea01bc01b006d234600d8f62919f21248f648c78bde17cc5e848b192c226141a78a78915717dc2f98a9a915317dc547489f8bde2e4a44dc52913352266294899c910317dc2f78a9890fb00c4a58486984e60d0a431c14920252166a198139244e1db209bc52f0036061442c91fb026e437242fcba329c62f2242ec01b209a55cc01b4859830a18d490590f090ab19f4424c01b221d21161168844844b096c1124845803648948fd8269209920e626a9000906b006c09b951a8ff31b549fc471186721b6498146099de6397c2d38f0a86171b64828401b8036237a033c23d0615019692088be8037019419c801a80cb006c0338065042a05c21c2c2db2be50c1e29583e083a71e0c7fd40c98daa4bfa035c4ff087501a62fe86c280b71a24035401b81920cbc064805b003601a419e88ce80d3006c034805b11321a3435188090ea60b1c02d88631eba231a034c05b00362264034805b10c622c444082d10696065e34680c78d4603163fc880c80d3016c00d88630d3e01a405bc22f0b7901a602d88991162031c062806900ca0db41aa8dfc80d717b430487fe8037032444d81d3003601ac34682ff016e0c1c1df8845032d0c1e4588869121e24241c240b7847e2342035c01b03a602dc41c85b300d6244a05bc1d301920c1c00d889b019201ac2da8945016e0bfc388401b81920cf400d88f8804f3c5c6f6401b8036)) (q (ReplayFast.packedGroup 6 0x1ec440487e125824b3c2f891b115420c1455452cf8d1a4b3c84252c1a8f619d484250a98f5e128c854868d298e3162854c9ab0f5e1a349f99180935708bc68f89ab21521ebc2518c1ca153148c3ef49ab8f5e347c251868d09ae1a8c40189ab1b8242141a690a9250a276a4d5d2bd269a1a3435188031356226c2f78bf504462fa24d5d4c713554af63469427258242123d7cd1f0f5e420e104812d238e08bc1188a03814602ec8f2934b06851ebe68f812d257a4fcc25184d70f5e280c8418aa6a57b347c299868d09ae1f7ca6392851819460697690848947135c2518d1ea1a714c409a82092846434a251c68d026a14c426583b31eee36f425184a12086450e09a8dbd0cf214c426590e120b649cc7529143252e4af28a1d3f321da421282dc531026a4bd4104905b038206ec94b90a3808e529268fd18109ad31be1178c25869a0d2c4b54ad19ff62b425d0cc1d05bd2e065c684f717cd2d0e61284f717412ce668f8d290b8e342253fc0e100e129e68a18b42940708249b88c6e915f04bc75293690249135e346936316964d7c26b88af0d46200c117932314f2280c96e8f3a94072d7c53e9603140529e64cb9333129524be292898c915f14c409a8dbd115e128c82144d797022d2c9af899326c61a3459d86a110121f84401892f045e29e453f85f109ad29e634686a110021ec440487e1167214a453c92d311620c144b74a798be229e24c9c5ff0daa12042d9822f2236264c85194a305e64afc159c2b3119a525a5c0d35f0bfe2d76b0a8b4a932717fc36a84810b66446c851903129463b1c7ed967b261124be4a587751325126e497849a94f329e41828b8096732ce45ae932d14054e2611792eca6e71adc93b536984d24d9e1a495c309214d8e5a5935f243304b42998209037649c40968533041248640e050538a2a079482950d38a660824869946317394a5e84c8229252d4cbe1048533038202747f5932f21a5141629d8504a43305ac1178046878b14cc104812f243206ec8699271078a518c9d6535f8d1a1a8c40190a91699315e24f8c5719bd4d3629587dea6930154670533785260d0a999d60312bd1dd611e8774a65b15f411e83d50b594ca62d98028a64b094474d53238be217b454553198be229ea985c6251e1549de936896e80b7302402d8c0ca30349dc6004c9ba4da26b2182c4970d1a0c125abc5f114d519d61a6834b12c9135e4c58b56860b15f433a83d50b5a0c1426b4979a30225e24aec34d06962572571cc9b05aa2b8a8c6c0d52319029634f80a4967f3a9459f4137a61604da7b4c6d51ed1024e06a8092a6070394981472d81ba1cb28dfd2f5237d48862979220a627152c9a94fd58b6a3f526bdc0831af5428633f90a09ec7330c7b153078d02206280ec05d203913b634b84ec8c1b037c3064c2980be30a2739cea51ce54636021918ca60b038cb3840138396004a7cad4691f293c7e1578f1ea6071124ac94ab5956a2b627d3d4691f4d3e767758ef707ee3c0a55acf9d1569263e1a78ab892ef25dc1a78a668e331c644c7498b94fe0d3c4c5530194fa0d3c4c452eda59e261c96ec34f14f54b3e1a5834d12c526569678a89069e2652967c34b069a25c2960c9a3069a2d1295ec22d2959307660e916ea5774a5c92752b9876a2bfa959cb7d1882226c4ed475d8d3e307c3ae8baaa55f0bfca1c859692f725ec294852512f925ee586852712f54a8630587f5104a4a8431b4b5796ae3cec4c54c1da3a6498460e91fc8937126c5ab52ad84f2426a94dc9af0a4e2fe294bc3c10772444a94ac8d11b794a4e29188e30986132c2508124a51f330c8384ae786c623324f0c9e1069e2b9a945c9d1069e2b42942c60b29dd49e60c29486a4ef185ca77527582e24964b4c5273a2ee26aa844c6d92111338e6df8ce30a4e2f5a4a6c94d0a4e2882933d61b135949864d7852917bd338e35c8ce2a2df45bc5f0525f842a05ca58bc68b0d1a2c5a92cc173021205c2315c4610c55131646884c4a4ab078c82748078782015426544c5898a201c09252538686570c1b65247830200da919c18f0689487ea259486a42f23cc1804151895205440c38114a4230534a2584e8978f12145e351f589223f32637d41f17b531668fa8bda986b316461a4c5b98b631ba8bec945244545b60ea84590f252646876917d132125268b6894b069625224b7d21112de0d2c4c95211869a0d3c543520f831a50ea904c835060148060f581e709d105f611588e5106a05f28fecb450a52261a8fac529135547ce1008170a3b30d941a151d395fe14a44bc51cf943a14a44a64b81970217c454351c581d60a6a8e1c53110c946fe29a91bb827222bc26284a311c946c654785f11725469e4d8919d8a4e2fea8ccc5310fbd464e07793eca30b049490851818a4e2c028bec34f150945de2938bf4930329d41a78980a2eb08245b09519238d45be29489b0a2db0d3c1a689e6a2d30ce4726516581960d94a3251458c020a6c48093eca28713dc27c8c20a2831b54b06513f841e22fa4c2c33906ca330c1088984a27b1b5c1c78391040223f2899c05100aa070287cc4a921f144be1b0838ca2272344889512d80661df2893c3910ade24142ba511f845608c44689580a0873a944724a33a08628ca88bcea50f95444e0928dbca21f121c23f9190a213160c99242ada5a2) (q (ReplayFast.packedGroup 6 0x4c74641495d8f364c2a4acd4e714ad23c65a888f112ae3062121cbd31922328464b83b5048632724abcfe506721b4c7f08335060223b4497892b92562ef2497c339042a49d4388492b987213cc62e48f198320ce47d58fe10da60ce43128f0b060216ec2d088ed258e232e77388cb255523b60b192de9197412cae287d59a460fec77947b18d06206c3ea83b50b2219bc9174769a8221a8a38cd2cb21a242c231ec5310996493c36a84812b0e40ec81e8d148b93242c31f45c592c6149c551453d9692149c4c3450592a214944a744c99312149c5ac44bd825e4cba1e2c8cb1856149c4dc437b984214a44e04305a5d6214c293892a85bf127c62b83a10a3d05de29389a882331ad42e4941b085653ea02dc05b160e0b7c02d837b02ee046484191d285bf016c18283c505be12f40cd927a860b0dec0bb811900b61a7c3d891d30d3e0dec08c87b100b612f40cd8304897b08bc08c42df8232420c1bd417782320dec02d817705be08bc8708b5712f249ea1e2c5ed161105de7f683c48233016c1bd8119097a474c096837b0412016c08c84bd26e205da25ed0e112f2470c82d4177984e2bfa08cc37b00b605dc08c84bd15e60d341a5897f14e2240459689fb0c160b6ca2844bd8d0e15ec08c8f7886f7016c581430596ae49ea16fc22f033725744bb4177a4f604662f78b0480b70464182817700b6066c93090e12535066e096820903364dc49958bde8233016c16f868d0d4620343c1811902f628a208cc05b02322aaa16fc05b02322a2483a837b132a49ea0cdd2f3078905de08c805b099226540bb89d9033614a42938c3f21c231e20cdd3f305bd05de08c805b0992066c4ca868d0d4620343c188030ec21f449f984bd0a4614140bb853d1ff60b4417d453d92ae14a451b4177826a05dc265450592e214a42938ab921c22b2a264c4c902321c62264c19b0232016c2648505190512f634684bc8a0b265434686a310061f4428295310a4657dc29e8c391136274a29ecfe3093e4aba282c5f715a9132608c88be897b1a8c40293068797023404492e4823308bc02d837b03361a3435183cb135e13245ef9261069a17ac6e08c0b18064d345fc8499097a046436a88ed11de20343c188010ede3dbc1aa939b20824fac1118abd11561164152853f033202a465d848709021bc418493ed0e160f1ca0e8769196d12f636a868d0d4620343c188011ede200c3d5805b097a507424088aa8993066c02d837b079626bc1a6926124f50f2e1178c0311e214c409a84c91b7a4a5c250822d07950dee02d819b0d1a1a8c401812d101a1e0c4008f6f0f760644182905702ea23bc476818517f214147f685c517be1adc24c83552736410429e853f157a0dec07182a52069141602d830503361a343518803025a415c0ba818517f21eec3d58bed0a0a0f145ef932b29b9171634686a30a6608244008f6f10121ba482085390ade541436a8471182e18f416d8a288a0b14cc104905b17da2f7c27a8504860b016c601419b80b62d420c9c529125d016e2e2819b060a016c38c819328861a348c04719841204b48e3805114051716182819b2386016c34686d50b8a1c644ac86a31006200440687e51ede1e0c9b989611b7e0d5450e8ffb153d258634686a310023dbc16f85f12736185c554495983360c1402d85c512c2470c8fe895892c30c1402d85c525d91c6629591b30a864f6c2b784e92792544a2e2c6d5041214cc09685752b9a471a02dc22f00b5064e8e18c1c80b7064c38c868d0d46200c3e893c300b5064e34687190d4620343c188011ede200c3dd87ab060a180436a934d120225846df89a505be17bc9f18bf527d64e6c45585c50902476c44f819309f2370a4d2c68d0d4620047b788030fca0d3435b8c9a92c3066c18289010daa18048e18719284e25848f582de92c30d34a6c89b88f6358640144719845e4d7a182c19b060a1ec438c896128ea4fbc16f4961a8ea0b7c291886492b34c6416f4719984a1c623d8c305117d135e1178bfe860b08bc182405b944a303416d805a89472d146678b48847f07bc2b6419b8336135c2518959047e28e44b087b10be251ec27a8aa08f63135c0cd84a3047e28e44ac896112ce2e843d882de92cf0d341a5867509ea259a4b0c1352456584c4b089a50be246c427b8aa092c30d341a5896109ee259a4d2c2df04f613dc4c9c9a50a4e2f9211fc4a30336135c11f8abf28ea0d2c16f88bf27dd08fe4ac84a303361a3426b8135237e31bc5c0822b077e08fc949944321092566251819b0d1a135c351880327e6264c4d58a3912b24b04a6c8c5892b3226c4ac4a39841214cc09691c7214606ea4d5c135228614c46114993a7e61a3494f8bfe894708bc251495989ea2692251c4a30d1a135c35188011ede200c3e893c329123032251c19b09ae1a7c3008305269a2404b0a84a30f5f1ad467144a38d1a1a8c40192bd09ea269444d85ef17d10c1634694d117fd066e26b87af13560c144c9819b0a521a34351880d0f06128c942817b12b1128e9428972833726ac3d78993060a128c34684d70d4620343c188030ec2347c854819b02f628e20cdc6b50d7236cc16a819b051542a69428aba9a3f4a144de4993860a42a468f87b18daa148c97f430593561ebc26b830528864b3a182d0a913561ebc68f84a309ae264c34686a31002) (ReplayFast.packedGroup 6 0x338472689850e4f10d47a8464f8b620ce436b85f90c9e084410086af0cee4c3418c95f50bc5193e2d883390bf2193c83f90e70c8a01540918ce10cc51c1672c83ff1cb90cfe3938839067e1c1241cc9611d4a02c419c830100aa048c424872712b234dc544915304e220e24b0c339225e25c24acc0b1067257d41a1926924e9255e69580a5172d232e00785e2907308bc2fd8d3705ee2a2405e87588e4f0ce42df80b10b7616642cf883904e21b4c2d0823104563a9472687270422080435780d10cf210d462983b08e4f1c9c4e9864e90730d0caa88363001d1d7695c8b048e93198c7c9800f0b123eea331c5e30bca023c424464f86761b4c1ca45c78b420972121c291069102c612180b107f70ce436b8a0281630ce405883fb042208048db874886374b9c18d43fb8672090c36b90e70eb902de325848b1bdd02c619c82430dae280c19c830101620ce432790d5183e090c36b838f072a0844100836f00aa198ca7380b720363f2c21788cb1ce60d8c50b92ab0c62190c756845d07f620e42e38a28919702c405b8fcc90734704150806f00762672331c3612031193e19c830104864b3417680b106721b5c327883902ae198a41cc3390ebb0e441b0875c906701547da867d189616141194663842a0e1c60f8323112e2bf2327c2430246193c8fb88330cc65a6484046638162090c32b82ed00aa10bc19c8171042a198a419c24305da0ba48f292688cc7307c955442f8b423072153c0d7206502c612185b112c20ce40588957054e10bc7f8805521ea2562217c66304850a9e7f8824305da258405885b100aa08cc60e803507de2ef432b825c8163090c2d8896106721b5c31888cb1ed62ebc7f8805515aa0e541c7821102ae10bc1198c1d19c2406c016803507de20cc50b89a50c862424058844508ce20e415382511a1232d413c8a8e854f36547518e891d3e37447508ea72b160a9c26981d5185120e641c8e471b9a134c5c449a58b6226944dc93dd19ae4e5c2228b3904a2347469489c11a352ce659c8d8b1d3a3a7c6ac8eaa967334446898d171383169c7db49b99372094459c49b99d12431475549a599ba18c44dc93dd19ae4e5ca408445138220e64d28cf91966340c67f8cfb19b233cc13c88389383392c67a8d7d1b9a38fc72780e10102394c0ea8476937326e44e089a59afe4ab472048338672097432193dd106626941fc8d1c9067101c2008ee0885f1b5c19c838f1fbe3fc41ca82110cee19e42d8896125ce180447982e327c243dc217825b256a181c95483b10766327c4198bb895ab3fc402a83390dae3dac2d882ed15aa0e1c5d5cce10685232e12185b112c20ce436b8f6b175e3fc402a86630eba3074670892b1196539c50b48cb8672232a1fdc3fb1a0124ae1c383428cc73f7c7f886770cf20ce436b85b112c20bb497390e70c020aa4479821105c64f8421792b5255242b2217c6770cf2198c85642e38c020bb44a190f680df037c12882e3215e01ba121c243067210bc7cf90d4895f16fc249c33914ad0d9e5d58c69189a13cc5e94243848610bc19c86d921aa1c4410a892f056a0d9c17b80b5017a36ec893852b0ab510be249842f125612ba217c5bf09260dbc34f842e974349d41c842439842124c11785c10e0a0f1c5d08bab048631325d0c6251eb22e849634c2186723eac11785ba983b53541e64bafa02e40641c74ba19e6e3554a9384052b8a3d4a24cc9050add0fee73683fb1ce9124e249849917420ce434f8b819f3e435485d4b579d2637847838d971de63c0441c8ee692e30ce493a903e89330ce4249869f09322e843a4822f06722d5c86a8711056a25c45c04b2d965a15b25abc33916ad2e862498b998d3e16fa5c0d0890ada0bdc596c52b292d1d7693a8ad50719126619c84930d3e56dc24c8749842a42ea382c215183e12be19c8f088933124c19c817102e6496408b805517024354388892f056a0c848ad849904660bdc01a8fb501f612bc84444998e220d4419c90d52b6e08a414b87051b824774291852b165a29e43ae8b9916861d2424c8cc6965b549c5964b818672124cadb8b578d3e42ea596cbcd1ee12bce146947e8e0b1c148d18fba95ab05c47a0930895133ec41d0822b0799295e3698a039d064b7a4e9c6d3070e3dac93a4007807a00ec00349c19c7e4c3c72445c79a1e355c2e38d4a9373341c67e49ab81ba07e24d2cd0b1a7a171c699499d807e367a4c4cd392795261e22f856e92ef4ec4693497181f646b2478cf031a4e101477548d591aa23c47728d20906720cc69083fd1a3920ce200883292bb135477c48999a4e3c0c1ff8ef68fab0494180462b8faa3b9a249c3391132085486a8711058e0d444b0862b175e2f543058691060217b42498471211215b4476c24510e518ae4b0862b17c613cc5f8462b8672085486a871112ba0ad431588ec92bb0ce44b08c6b189e13cc4ae462bab8218ac2b64961867243547b68f9f125d226644c8c0691db182c785489986721b4c7ef86850c4a0c0447693351e1632b469495010bda258444c8bbb133a4c749508bb90f9a08bc1a78a9292c3101c2008eed23d23be2478d38b07ee346a217cb5111e230642178961191d10be19c8301066a0cfc7f0821521aa24bc03d841d085e56942b682450691258619f85b512c217cc6414961867e16d419c86d31912)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4925d6c3190bc5237e80688de92af255c4544b43806e10e43a6498b8cc602344248bb1006d2286ab795771141259e5a184f509f22eb233ac69f0cea259c27a898a98472f742928bf68cd319a42314c2188da1d624b2c9650a52149c5594c1d8d121a34593496592ca14944b44c0d858e51025eac5f715492f469a88f68979b4f9c60c49858bee29ea393c727130a2a325ddcbd30c2e2f3a5dcd43b172612424c2c72713092e4e06582752b852e06933860f22dd04de0c2921f026d0916a258245290d2ce68f2925295bf48ec89285e095ab4aa4ae2865a953b04ec2a643958b160e5252bd51726110e564248395011a198a501d1a31f7652aa4e9c1850a5e12ac21c851e9383033c9de49b9894e48f24d2cc4d0c2e3122408c5790b52495c2c945db988e31121d8c6790cee0ec22e9c0f5091d17062e0881119310e5631288490bb6174c0608394933b2ee4aef8c8692cf259c1a58985869a25d24abcec309f2248a474ce9911d23ccc1fe8f2c92570d54a83492397b617dc54f48a991522e3a474c40307f23d0a46fc439076120ce1f2921087c70e9c1f18758902317cc60d44c9902220cc621419383261322442c8e9110920ce1da8c0e90230ed45f1480b8d7e1aba3c7c52b27bd19d633a93008e4f0d3c1a589988ca317cc7bd45c18be6303a2a6c8d1257512be33d92fd11a1124e2fb857908c511be8fe835523a5118e34093cc87f7063ca4343e983aa38221c6cbd107190e562c486631f7618b21c3c17f054d0cfe19f85f50be62a9a19fcc0d0bee2ab2153c365068902de2f588cb15bd00b605b802d0db20cfa016c339005a06ac15383fb016d0a9e05b82a714ae3f9419f86bd00963e7c741870b045e08ac1c680b5017a03d472685850b7e44ac2d293271ea20e7c2df8387172e28441ca8f08870f16fc5118f031e120e541fe879b1e990a9e05b802d06de0fa452b8f350b823f9419f86bd0d7e012c7cf814504523a0c385829b071a02d407a834106a239341808159070e118c94c90c7054e3c0c2018eea88c700cc05e80b90b8213a488193431f390fa605b804b14ae3384119901300fa17045018fe5044202ec05e80f50d7a307440588cb07da288c74c8395180d0e1e0528bd5179e55bc5e442f18452482205bd467016d0ba689287f0816f02dc19c90d5016e08541c38ea505e20ba405b86d9067200b41c88171221e46442a4856c870f02dc19c90d5016e0e1c146829723ba14ac495833902e24d941a44387816e0ce486a80b70672497c75280b7067200b402a83e9056a0e1c17b80fb08c6237c09181711b76138c419446399c20f7436c899d06910fa638880b6871f26e498b431184563932175c5a10b7902de01680b705730d8418840b7805a3f8419c8301071e02dc2df8fe509120ce402a82b92476048c175946108c63e4c4bb8f5109250bae19c802d04524d5c01791a307d20bac27291f2857301542df812308de08bca308f93095e2a247a882b9092512be23785bf091234dc257446f878e255a231d46120260fb21c7c339071e0c0215cc5bf05710e5655a8c3b2c064dea1c7c0b71fca0ce409885bf1d6a543c244897714210ae62448898816f00b47f086d7067200b41c780b70d360ae41c3958c816f0ce4016878f016e0e541f483010262048c7dd821f06850e563c7838f0dae0ce405b83911fca0ba4176802d072a153429b924128c902de3c780cd071e00b41768ea506720c0402a80b708c611ac1f481231c9a23947e785bd209a20448de40b786720e3c0168ea50f1e033418080550e4e048c05b854d0ca212444248872816f0ce41c7878f0e4e406405b846f0c8a1fc45088bbb262a2bf2393c339071e1e3c066830100aa3f9405b86d702462a2439383490922144497f85bd1a562e32393c2f105da3f2c3938f468f1f0e3c1788ea50672330c89e4651819a11b42a68491254e21ca1cad3c9060102de1c786570f1e194417682e906720c0402a8fe50246248c8f282f10cae44ec38280b717250e3e19c86d7072a08441c781dd005a3a944c283010246055c4d289c108d60fa432f88e50b79270636b84e9278211b42a68d5d256a47d24d2d13b1d9a13a24cec5750ada152cabd49898a96152447e49778fe244d420249719312549a4b0c5f90cc9255e2de848912ad10162028961080e100c6a849619a76102479942c5858a0342016d4670059101679b8f53080a35524acc029078d00b67f2802c90231b0436b8a950cb60ba469688109017029450d8a9d17922f541ed8bce8e0b25dc784464f9f664aa47a8462b8e0a33da257cd2b09273c441fbcbcd258d0c6e405862a805b00b41fd831a867f0ce4501431b805a0c6c249833917010a9e7ab8da31d923d4c7428e370396112c04082a100c20a9a18dc4af005902c67808ef307ee3b9a016c33f0c9e41fc0918131067202c42fc89590422080418d8923063200b4afc823292b30cfc327907f024604c419c86d7016217e48738391124618844b08959011e26124b0c08d130925668a891530b1608ca491c663011a33844248d2e8c9f02c4327833e907310e429b464f8c9e0ce436b85f910720844100830100aa048c393838f0b7a57e42cc83190bc635744914727867217e417686450cc6023410f8ce112721c9c726483986721b5c2fc907f21ce0e541c8805502461914331808d043e) (ReplayFast.packedGroup 6 0x49ac64d4c0d9f72118c2bc8c0c987b319c365447f8c021b54332865d08fe121c5d991e70a9d1ec62f987b09843183c9744c0d8b1e3eda5f9c14b040605c250acbf107aa30520bbc17717e5284e50984f509f228525d6c5f917592d8ea8892cd0cc12c1e80a832895cf02e40a5943e945311ac21049858632314a317c0cb019a18ba455c8a118010f0661e8f168493514c0978fed0782092242acfed21a51fde61085e08ebb14bca35885c8e9b519c0834121830204840dd46e791a221521f4c6e707d23722373c1cd03a2378a31ec3e7084115a6a308f928037061429791fb0c7e006a24ccf1b0b4e39a2125c26d24a50846a01937c83a71e1488a40e781ce3e5a083c1d30422016c343907d10023dbc083821784963de2083c6b720fa20043b788090fc21d4c2c7821100b6074caa28f731042116410b88e1144626a45818c0116963d7411e861d2bc253e416c8d61061207c4083942088df503c3438db71ef108462c781d3042e08442b4868720fa12647bc42118b1e085c2f78c031fca163c75a85f303a608b4114869f042e11bc19c8211182616e498a8c5688df163c0e9822d0452085c6b583390421074e2c78217144618f42379539169641f440681d3154918f62c793f30ad34ac4601446f8b1e15a47f2846e8ad31adca07856888df085c9f783dd1d4a49ec19f8d510a6e0ce4237449990023dbc12542118bfa0aa4873874725ce077429b8e4d042200cc18c898a88df0c04afa80550e9a14441a4424b8bfa479c136824a842f085c02d846f093241f4aa286e7101a20843c1863d0a72016c35b85f318ae26c45a993eb157a07bc163856d2326408a373c46f045208b410b805b0bfa55147b988210c0e14e43c7898a893311bc10b805b269a126431ec6871cda3de2251c3b519c5126635b805b0bfa58549a686d520fa200c400880d0f563dbc3c195451ee6181c24c84a3090222ac3308b4f14020b1c8fc44a390061eac343805b0bfa585436a869f094616f436444a3966e38fc5a283b50945126635b86d515da2c0424c8afb0902401a24ccaff0eba338a237c499067e085c97686690d0e11bc870853d0b8a469c4bc83550dcd11be8fe8dcd22de11bc3734499842e016c24c92ed24f6148c1f04499842e1b54976869f130a33741aa868d20fa2084af086c90a7207bca0a85bc842f085c19c8d5906020a3414b8b9b26cd085e7f28217067e12646818ea5005a1b64388821515ce30322b4caa9069e26b224cc217067e3a9424c8668842f15a475287f7005a28a468186690a462c1c31e958721be201c1d9821719c2393c94d8b6312f1340e3438e091ef20d3c2bd8aaa960f474ca6c926094530c1c60647f7805a12042f78e7325ce4ad430386870d4620243f08f7306a255a41028b0718221fdc5144205840a340a739c5eb173630349f94e6d8aee392a729c2c71ab1393e2a2870c9b2f08546cb4e4b84da482c6b695c30066063a4c7c98f1375392618095f526cd35be92d8d6f0f9d303619c95f519211b262f586b7100220347b787830d9230341bc4e3f968a13e459b4e098d0e53444d74def8cfe44726e8c60f0fed373654f852912c536ce01990f89a771b5469d4d9f9faa435a2b8c08b0ae1365e2f6956a9b2b17cc98e4d8b817245120bec0bf02f9211675288449a7b0394b57485d9a7a21726bed039109206049054d6d82c240e421d4d59867243526abc5fd04da232a334c669210935469f98747067d18f6921863c87230814066856d03d61b64a348391040a23f26a5c48300f640ba637cc6f144934f6045808f0a3933f66618cfc9a77120429595ee9a73525c6dd424984121c648e3415382a6092217bc2f709ea35b2699c0db211934be2fa8a7a930f261c2ba4d21a7662ef216fc52d031a0b7a68fd07514f5345e2c185fb0bce43ecaa842f785ee17b45f64d0fa4d24fdc9688d0e9a2b1afc28c42f79ada13d45f742b3a5ae0acc17b4d118bda5262687d365064534262ac94df08da1982517cd0916110f0e1e183bb1bd1284e50984f7145d342e10a94149a1317d45354d078bea2a92681c217063134062368f5083b7080c109831882df05cc0b781db02a933fe197805a86570cac1a24cfd9ec641c267cc26f0e1933d6763866092973cec4a54cf392de265443687ee99c713e46674cdd8bee29aa637c5f713d1126619c852327de422436c821521aa126438846dda4ce473c8b7886d24c104ce36e85e102663372532cc6f14c93376321842099b325c4321825c998f3e048074cb7816a030417c9610996b57e44724cb38bfe16cc88d4cad890216f2637d0a5170a4294637428386960a0ca668ffa9943048c0988036993f17d464ec2d30509326e84a93c2992f325ca1d4c9985f243da64bcb93209932461a495c32099323e13880d0990f18d487841838a5e060c0934c8397c217d454f4c1d983a4212637c2d315190b9e30080bb05ce0aec87b4c6b9366149c5fe4c6986723eba62ec67b0bc1315e2f98b0898a72edc95a4c39a7a630e2626c22b189131166228a2a8a0b14142938529146128ce5198a5898933e048be45d3877e5602212c41f084a116c2e94c47984a2aba622c5f513d1310e1369366987747342f792a49033530440c485f88f61082264c4c910bd237e46f80368cdb19b432d4c278bc617942c4843a984b17d460d4bb1877a)) (q (ReplayFast.packedGroup 6 0x227c93644f187ee18943038b890d2215e4278937d1ef214ec44085ef176a4d345de44f197a6314c27843f78b7a0fdc2bbc32f1e2111fe1a88bc32a7e2f2a1fbcb890d222eec35188030fa20fdc5e193c317950fde5c4869117761a8c40187d107ee16f430b88c9178a3ae454c857706a20d0c5de828d08fd15de4108bbd0a764d345da44f18c2e17bc6b744e58b12231a26eca5b16fa282c1698a8488832b341688a4e870719141469550828f023c2ff814727020e0c220843b1a6e033c05e80cd08ce345c671865f051a1b5c1794423800e01c21c1c3450a220e0c48b85ff2702023c9ef88e487873284a914383828e17fc36a865b08ce4cec9c99141269d06262ff9140828f17fc1e18d370742023c3e5808f08b617fc1e185831a6e4d3c0a384230cf9051e26e85ff0786160c69b83830456102c33c845b269e023c7d881890a361afcb118bb7028e13a4a91869d05fe40b20c4c189021e2edc27496230d9e1a7226ec5ff078634dc22d8583269e56f424f838319be14b4115894687874f74a2d94468723037403b438388b634dc9a7851506890dde2d985ff06e7412c7cf866084fb04241d28c4a844f258471d4133869650aa093c74d00b5005e005821f0daa005c920945f1966325a00bc4810d8204cc2d98ce100b2012c210800b024e404c24086d52802023400b8d4b0cc20c64989969a802f049c1ee9013043e023400b41338d82120410f911b0ff2441c1138132840b061c15341fb9a4a140467341338c421204046813302fa4dbc0798a9b084e1364b56417d8c4223f410282a703ca15b2099c4811a72207c9b789390dc6059c1c84127843e325a00bce4906721df481883fa8017049c670805500a2488413e88bf024e338402880552bea002c0dc8345002e0e0c19794868017049c005817d04fa22fcab08ce100a201540258059003e02340998523035a519c0fd437198fa2c8c11e8a5083f75584046817f176e57d42db81fb065e023412d842102d60f9c27284dd01a219f407e8577058e0dc41b9868717aa3de21b9cec308c62dec1a58ad886e30dc47618b7f15c22974597835505050dc634386a310121d4c5928c811eba294a0fdc17f1e8a05540b5413382fe2edc0ba85f90096016401191f7226607eca2985b70bf204cc2bb8bff28320dc47618c751866164c23187cf291a533a1b8c687014e3de20fdc63d03f505f60938ce100960164005817d090210a2158c47d19c505f6ab0812719c20154028804b00b2002c046817d037205fc5db842882fb07ec23e8428824f17fca75800b0b66087c04688bf1a6e0eec09395cd090a11f4ab083c3176e250c0be4127801616cc45f8d37043e02341e188bf001616cc2ff808d043e34dc4a283bb06820ac431081270d7e19948b5890f106a06e2093c5b31a6e049c4a242b18cb61afc093400b9ff200a42de800b04fb14cc36a92ff19c2082489940a797aa2ffa032d355233e196a01cc63519c1002e10f8039220e002c31182b10cbd002e10f8039220e002c35f8ff90052338489986d7011a3f6c32f862103f500e600586bf1ff200a46708635068244cc02594d70d7a191c81080cf08b6117c22e91e524061784afa867b0cee3fac0af84f11c6a25c46db400b9ff2064445f956100ca17e44ac8d371e8e404c6a9803900aa00b492092210a4619b402592d11e8a176469693fb06da521c32e9515035a181c06988a90016029c1b8827d19e21bd471543719bfa1bd478a427d86ea3b22053c02d1e4233046fe8cf116aa24d40eb8831183a17dc5a6400b805a0dc47908cd3198237f46788b55126a075c41881f515e2409c13e873b06b6002c0538ec086e30dcc1bb83711c4d0dce70c83731d5d22a64ab8c0c8bb300b46a990130cb64d5469588a90bb230364ce8ab52a0e0d2c606466d8bf217743364f21805a282240cc5f310313c7e0978209238d3c6e26d84e31f693c5e76794e919a90a66ae682991f1d036606c8f289e031b3c2dd4ee59f3e0eec10f8ca10dc53b3e2238f669c271c5c3c584d508aa589c38a4dd7807e01c4af180dd1c25374e43e8fb496bf3c846eb84cf1ba525ce065897294fb2d7c16d82d314f92d7e55d82d116bd009e793802692e702e417c4297852e0bd24afc97305b6257a141c2d10505091629582450ada110c2814ecd819e430a21ed34508760c1c21e4eada68a10ea751c343056a494a750c6810d0628d274ec0f705f12e4e5c9818f28753a6605d91789d2701740318d1c9d13116422b8ef488c311843164e759a4a38847308f0f1dea037478f49079cb211547304853826a584a182c8530a520c144834e4f860201541158e4f1ba9296e52d82d11ffd296e4f782d514b539ce1f188de9cdb08c40918f810b4a08ac73688df19b933d6ae283f1255233d2736d59f0b660f8cb4d8f509cd30ad499c4e4f8cf616140a9c69b02a600da71fd1c521ed38261a081149a5f34bc5a944c38a62444c46883bd0985378e8188ec70ab537262fd94e49b6f2e9c7ab4d6b8b06232a145c761051535462fa860f1aa135862da831c9aa34b54a4e4c67983235446338c149aa3163c5e68f8508c615e460a4b63843a2d8a3d3c5890f4e310a681c6250f363b3a124c6a50491338e2fc83190cb533761b08d0e960f1a6436786ae8e972c1c3a546ad8d9e16dc3564c678c2e1adc62bcd6f18a7) (q (ReplayFast.packedGroup 6 0x35fa039c10301b2397415182a5053e39547328e41142e35fc5288e57022201cc5278cf694a333542808554949f02f41cf840f07d901cea868072942f03a467b8e631cca040c06c8e5d0222395c01f839b11875a4c64d83b690fb040c06c8e5d01a611ca04bc0d91cba398422580971afe03a407680eb1c8a04fc67b8e0f01b2397408180d302e701743d1879f0de2004c0018070827f040c06c8e5d01a611e487486312ce6399204bc0d91cba3984225810301a6020404b8dcf00be07547cb40978102036472e8e610896034c05e80bb016a05cc70780f12d2a33dc02e887d1ffa04fc7008e5519ee00ec722810301a6353437786fb012d22ae67b803b00ba391404080d91cba112c08180d31a6611cc13c879f1c823ff409f8e010682395243ec10301b23974069911482e739840e5808101b23974225810301a63e5c0f7810301b2017467b807b0ada230a081c0d91cba02f41fa8e5f08060ff472b91231cb103ee6d380ef8bae396a06cc0d301f603bc07a8d7f19ee00ec0b98e6501b201c46ba810329cd03660b98e6501ea33dc06c81031cbd07d61748e628207101c2008e571cc6044472c40d98dde1bec07a8cf701de35fc01d80f91c1e03ec72280d301b207240e28e55012e380206cc6f30e821bbc37d86ed0e4603d467b80f91c1e03bc6bf80fb1c8a034c06c8da7033207d404983751c8239541a081031c01175e0c881951c02042c65e40d981f639140778d7f01ea33dc0b98e6501b212fe84d82bd84ee09e415e8e4081b31bbc37d80f519ee03bc6bf80fb1c8a396c06c8e59097e1044205950f1cae46bc9c7827704f2163c9a48e40897f396c06c8e5902e6399425f803326a9036672f86ed0f161bc40b98e6501ea33dc02e80ef1afe020407c8e0f01f6391405c844f2aae4c1406c84cd099e39547208e6126a245642eb8647090e342225fc6f30e821bbc37d81731cca03d467b80f91c1e03bc6bf80fb1c8a02e425f8a17090e27fc8c789ab172a38040c882d5031e46bc8d995b11cad12fea8681110c86395c25f8b948aab0d0470044bf85a646ba0b9c1731cbd10ee6a68cf682e705cc72b80fb1c8a0a9407a8cf700ba03bc6bf803b010203e470780d3080e298c376843b1cc211640e58796887703d40778d7f01f2383c0b98e5719ee00ec2038a63087638040ca918c88771bbc37d86ed01f6391407a8cf700ba03bc6bf803b010203e470780d308764c1472a8097812e09e41a08e408877115c2298e592682396a0b9c0fb1c8a0a9407a8cf700ba03bc6bf803b010203e470780d30aaa396422b8e5f0802298c376878b260a1e5c72a81cb038a071c7308e011b9e03d407c8173021e02d421d84cd09c6136c1ec8397189510ee08780f501f202e405a8df706423f5c1d282211f6a12fc289887c8707191402d955107063d449b790311d8e10ec9a580332465211634085f310251a563cf873b01be07e416d8ce485e31e0c83b411982320bc45a58a2328324fbc35a88450506096c912450f830a480c1a4835104b60a0a26bc69506aa183c9ba42f1a8ce4fba08cc4d7154a22ac581852328324fbc52786d324722ffcb008c050a1e300c35a92db0d260cec17892a109561f94600909d023122ae2918a4f0da648e45ff960111563012527cc070d6a08bc5ff940f1801135e527941909ae301c55293ef244e016a26bc4d71549293e7a293ee89af506452784d6908b48149f744d789ae301442288ab8d320cc44554845908a4fba527caa50a465802514c409239525de0e4879692bb17d4948926b1ee925662d98d171a6d255e0c0824329e524d60c68b4291e71e9c4794387a9e21ff422f8386871b19b41b092692ada0cb49688af307190e1e0168387090633f2487c24b23ce0b0c59f48a98d22182ca24442f81ba40d2214cf0f12ba379a213cedb1da6133c76c42e98b420f1a15bc2e90809076e36a856b03b60adc7b5802d048a3fc215bc91703b6057c5cb41db885e15b448781db0c8a0adc95f842708520e7c36a90e31151076e487842f0daa15ac295853321c615b46598d0b26a60cbc752948703b6063c4ab854e921f245c36a856b0a5614cc36090e30ada243c49a4957a1fa28a249ac30108861b5433285b719660d24afa8c67181d243e21786d521c619146dd8d0b084e10a48c1839f1153016411783ce885f3d7c2b6415f8daa438c2b683f5085e3a0c1fa83c702be243a217c3f50daa438c2b68e83045e08c44bb842f07ea336423588a903b6153a487c3f5121e0f1c2024917922e342c01649178ada24d448b4939a7e649ea49ac6d50ad6181c9a9908f024655ec61b8344922f016c48b808d03b5245e02d862324a5243e1fa85bc91931bc46a648a9803a00bc1e4935519b1057e0af8cd8804f009c6f5415fa5524d548888697094e057c275489f899e0fe46a187910f6a13f2440c39b0c82532404a47258e7a1c9439f871b020a27e40bc84cd09fe1542418c66d117d207e1cf8d368f9f06546cd420b84160342336d2691d4a0cb433695f48deb1fdc28c46e386c20cb4687466da4d209cc2fd858327ee00b4ab6832d1baa042c4a28f451cd9197e019803529da2e4a31ec02d00b5176636886ae89e317d4a4e447f867a3f8a1fbcb890d220fdc30384f1179e1a8c7b988030fca11fa278cb890d2213c45e48bc50d46200c40087e51ede) (ReplayFast.packedGroup 6 0x35fa09fc29d059e0be472241039cbe04d408181f51cae04fc67b840704fa2674190812d020e2f02190c1350206397c1608c1e84fb09f409a81f5020604fc72b8e5f19ee101c60f8119000604b4016822f0582027ca838ab518c235fc1aa8e5524fe3914168827f183a286a13ec1f51cae397c09f8cf7080e04b4016822f1161040e0fa8e570006040c190827d1cba432426dc55109fe33dcaf186ed0f0a335472d8465040e545c2ac432182061a7c72f81f51cae000c26691110d9e3e8c72e8403027e33dc3db95e282071a7c0018e6106421a5c08184d9a19233da081ce5f099a07d472b803f080e136470784fd02ae1ecc6e78f9b0e2e040a26cc7b714c50c8634f8e5f03ea395c00184d90642227c3678e5907de0fc43578023019a1a6403e930889b3058c0ab8cf71b9e101c2688b88864307d472b8003113e39647d98e5b064233dc2038ba709fe247c89d8e5c864307d472b81591f06373c72e84d108062e2213ec45f29be081c0f4816c83eb04d40fa4279809a05c2120c4cd09a20fac2348e60827f000c864411182b233da081c9f908863802076c1571c1d03ae20080e9abd2353206cc1631c1d02ae226844b1cca37b47304099a996458a04bc44309fe145466a8e5a80e7433c53140038206036472e80d300e6026467b80e91afe03b40758e451c1e02ac0888003012e298c72a86f306ea0724ada4111889a11242238e651cb2396c26c84df2679025e0748d7f1cbe026467b80d91cba03b47228073000642cc318863322b23992001c0ab099a025c72b80e91afe03ac707809919ee01cc06c8e5d016a001401e8da7000639940888e590e5a373c27184db04f9044605584cd012e395c0748d7f01d6383c076809919ee01cc08180d309c204446e7950f038e4092001c0050012000c05584cd01d235fc0758e0f01b239740768e4500e6040c15290e919761e8c6e7905509c20f6472c40ab812e395c72f809919ee03a46bf80eb1c1e036472e80ed1c8a0174039810301a602e405a813f1cb211241208e65054a18cc874801121661e7c6e78003007a4c143cb8df71b4e39540e28109064238041d28c4b0a2602aa120c0d91cba04fc72c844901d235fc72f809919ee03ac70780ed1c8a01cc08180bd0482298c1c8800304f23954a4b91ab0ae614ac36a857484f301740e493050d29090606c8e5d027e396422480e91afe397c04c8cf701d6383c0768e4501a61bcc37b87410f52339431885730482395209fc0971cae02f41cf83eb01df10347314097813233dc0748d7f01d6383c06c8e5d01da39140398103012e375c37986f70e821ea47678e5b074e04fc05789ab06de0dd472a934b1b62465a074c0ef1cae02d405e8073017603a470789251c8a026467b8e5f0206036472e8d4d21361bb437b827704f21e143d48e4120d6479473285c30bba5a4c72d40ef816a02f403980bb01d2383c4928e45013233dc081909b04ee09e47208059150903a604c8cf7007601cc0818a630dde1bdc37d87a90206036472e80d301721bf404a84731b4e111c077409980e6040c06c8e5d01a602e407480f11afe383c04c8e570aaa06440cc81951b4e38042eb849103a7396c27f844703a633522aac0e91afe036472e80991cae03c4707810301a6458c37f87030e821ea423980af2b45026604c8a4f1cb1026606c8e5d089203c470780e91afe397c039810326061e8c3d090550f321bec37e8da7013200241ec843b89a60b260ac8dce813303a46bf80f11c1e1bf46d380d30172025404c8191057b065427f80fb8922380204cc0d301721bf404a8d5b01f5025e0758e0f01da39140748cf701b2397472c844900c6040c06980bd017600fc03886ed0dee1bc43c287a9012e18c43198e6522b218a472a85c303922814b498e410bba396a04bc0d91cba112408180d308f101ce06c8e5d1cc2112c08180731cb2025c6bf80991c1e03c407b8cf71c8a00ec15e8e5b115634cc16491ca857b03c467b80f71c8a10ec06c8e5d0896040c06984730f421bec15e87fa853f055c6e740998102018c06c8e5d0896040c06980990026445204cc43b01b239742258a1719ee03cc72282a3053e3954720887d0f421e6437d80991cb60e7432085548133034c05d85dd23ca09dc1a08a51013110ee732843b1c8a03cc67b80f71c1e018c08180d91cba1e2430a8f650f46040c464478999ee383c04080d91cba040c00986ed1a9910ee040806301b2397408182a50c6643a469e87a31c1e1bc4078843a812f01cc72c80631cc2040c06c8e5d01da03ac7228e0f012e396c04387891cca0a943198d3c8f13396c1ce80eb1c1e03b472280e919ee018c06c8e5d1cc2040c303878914ba395a3c4c03f1d9e1e8c3d08fc30f121e6414f88c294bb396c04380eb1c1e03b4722806301b239740818a991c820a7c52e8d3c9533014c1488a8599c216847314097812e040c06c8e5d01da39148748e650896034c23c8a5d8c6259ca04bc0eb1c1e03a467b80d91cba040c069817301da391405e82a5053e399472085dd0a9d01ce730809700e6396c1d38a851afe03b452e4a859cc2025c0398e5b074e285c67b80f314bb3914152829f1cca33447204a1781b23974225810301a6453c50b4a51832a380250bc1031a9901ce06c8e5d0896040c43e87a30f421bc43c4879900e6391407680f30876)))) (q (q (ReplayFast.packedGroup 6 0x45cc03bce5f000201dc6bf8003009e028c48080931cae025472e81b51c1e06bc70081c5032203940fb873f0de2578c67b87430f52415439d84030ada025c72c843b19b5025e239844d088e399472d8ceb1be64f6c72a8e410b8645c204ac0931cae01dc6bf81b51c1e06bc70081c5000214cc0c88003012a33dc01f80dd03ee1cfc37880711cc60fd498d91392545025603b8d7f009e0004001809508ba104c05189010919025672c80931cae397c03b8d7f036a383c0d78e01038a013c0c880010006028c48082950006391407181f70e7e41546a18e6108be025c246409380ee35fc0da8e0f035e38040e2804f0322000400180930206025406ccf8919ed025606e81f70e82546479882910532391472089071abd024e03b8d7f036a383c0d78e01038a020c0c88e5d01ca07dc39f87430de21ea40498e5900c6112481a809519ee18ac1c88479059a45ac72240959cba024c72c844900ee35fc0da8e0f0322039472f83fd027d024e00180932cc233da049c0771afe06d470781af1c02071400081911cba03940fb873f0de214cc001806d01260e4485b94eb245a45aca87840d1a8d024e04a8e5c80ef064406c8cf701d2383c0498e5d00ee02562048e5e812703b470080e91c1e036467b80951cae015c0008e5f011603540c88003020639642008d4d0dde1bcc37d874103ee55540e48e611caa117c47f89051c82024c7224103881656c422e8f490e3a00a424640ed81d202440008533274503a606c81910352380414f80e919ee035437c928681d31c8c8a340d981b203b472e8001012a395c07480031cbe06440f7856d020639641fe8449027f0b24088c1c70e56134c00a873a8207103c8a5827881db025472b8003083205640b1827881d3035c1048e0e812b025406a80d701b233da04ace5f01d2373c04a8111015f38042038d4d0de61d044ff80ec812b03a46e78191012a39641fc80430026044204ac1a91c1e022c02181910006025437c86ff0f0a1d040fb80af039607247308e5508d24d0447f89091cb64c5cb4840e98086064407484cd09a6134472c8e61020606a4707915f0e55040e7008105039a11a40218191012a1be437f87230e8205e439584ff220a383a074c04303224a040c88fbf0e8227e43958e010352383a009cd4d01aa462a000c12d000645cc0008103002633dc04bc41d1cc501ce39d82cb03f1004e6bf8081000201cc22d80131cae040c1fa800300ba353406a86ed0de21e2c73184111cbe39646a18e61091e193432b86530c86391473282a508ae41649b081c3099a3422039ce5f1cc601cc0ac8cf70026395c72d839b0002040c1fa84111cb2113c04b8d7f1a9a03a437684cd099e1e14730842d08be07a42a940979cb6040c00084111cb2113c0098e57000601cc0ac8cf7007e017404383f5011215540c881b5035e383c70080dd14c619540e286ed1cc21e5c22f81e9053a0342039ce5b0002040c1fa80031b9e398c208841d1cbe396467b84d300e603a40fa40738026395c01f810307ea06448c68d7f036a06bc7078e0110f2298a009c0010206105c7314001812e395c72e810300e6055c6e78001089204fa000c0131cc201cc72f8001099a134c72c8469040d000603980131cc2040c1fa81431cb200040e68e01021606a422190ef09fe207472d4143802639840ef80971cae015c72e810300060e7c207846919ee3a9407080d1053a54d4700810b0352474467c80368003397c72e810307ea000400a86ed028629fc67b414382c601ce04b8e57020601cc0a141739b52391200ac78b0e2e0f6400a81408287397470780e50026398408183f519ee04b42aa8d7f1a9a01dc0b886f703d21ea42eb95bb1cb501de0728d4d0dde1bec9434013812e395c72f8e5d02060fd4009819100ee373c0ac8cf702e6383c0e59555229a050c39f84cf0de239646a6840d1afe45aca87417380ee0a7a0a1d5550e8246d409f40779cba397c04b8e570206050c03b8cf68287004c0c88e5d012e395c08183f5081e396413e80d88027397472f80971cae040c0098e0f02ae373c0e9807787ea01dc09fc0ef1cb101de07081d50002384c73f4013812e395c081801303de05c4039c41b1cc5004e0e58e5d01ca025c72b810307ea000c0ac8cf700ba01dc7b2863123aa35fc040803b1a9a01cc376836f027e004a03bc1cb01ca1e8c3d281730de21d046a68077135635fc165905d1c89025e72f8e5d02060fd404b8e610896136c70781431b9e056467b84dfabc61bdc3d48f668287072c072844b09a2137c2a084ff028638043908fc88287042c289818f08e6078c3d18c291caa1c6c1ad81428a2706440d780991afd137e07287c70f4a11ca26dce5d012e39842258e5f02ae373c26884db03aa380422184ff0a82058c3e28cf70de2578a26dc0971cc2397c72e81571b9e3f247df86f32bc6074e0b18cf6812f074c707816303a6383c0ab8dcf1cba33dcaf186ed0e2e1e1404b8e0113f2133426d41d38766040c0e98dcf03d20564210846909c215620e9ce5d01ca040c1fa851309be380408581e521de074c0c744df8a26137c4ff85739afe1556001917289bf397408184df19ee397c39f90552ab2396420a8e628a27071c72e81912b461cf437d91631afe06bc3928e0089bf04f40f7832180da05c213ec0e51c261cec39541f5a2e6) (ReplayFast.packedGroup 6 0x181c59f40ab867a012a03bc33700970b541a5836f04ee0bd4654895c80830d2c168835526e900ae020802b00963a9462640419d4a01041dd802b11c901067528d370056012c7c085a50d7a1b04020841311ca2ccc21290c10a8613a40ae856e808300ac20f83e511c900aeb07814500ee16742d180ab017e035c207804b015e106426683f5029201ec274802b0fee189473e80d51f32189402d814502d208bc965804081ab059c7cc402b829200cc015803101a9035e025840f015e00cc0158031182a016c0a484e90fee03562188465269e328480840af805600c44cf40418f3638540578f4d1b8e01046d240bf8096025e19c8096815f3a047aa85a71e8502ae019802b0062012c8b48077081e10642548033005600c40a4807b200613a4ab880ab0786079421883191ea102ae0a485a3095200ac01880ab05fe045411781e5220e23e436a84a9029204540f28863068627042ab407780ee02ae0258096813f183c3058a5e812f00cc01580311c9901de19781490952027c27580ab08260f9c69b80330062012c04b85ff244642ac36a82ff00ee218ca544097845e34dcb078096813f34dcb078677013d02ae69b84a92c1e052480193c1013f4e4c117809786720bd402d8a651a05024e5778b6d296e2dba03bc0bf03ca1ca401b405780ba101c06e8313012d01265cf85508003000418040039f3e48da000c00300ee015c72b80931cb200046e78109009239740ac8cf70156137c6bf844b088e022404f8e611cb6055c27083a7118e295a024c0490002373c02b8e571cbe056467b840701a901260498e5908ba0124057809307da3962057c0490dda024c72c845d0002373c02b8e571cbe01dc00183a71cb605640ab8cf7005a383c02e840701ba398c8b9907922ba35fc3218e45231a39941528b3703e2475a024c0931cb2104473140018246015c72b8e5f000600041fa840709b1000609e80af1c020734000832119ee012470780931cb2015c72b8077000601f42098e5d01ca45cc6bf8043032a4582000c0770002000c06b8e610ac639740b18cf7015607d206bc0af1c02397c7e48fbf0de6074c06ac07701d102be02f80571cae397c0578e6109a2075406b816319ee035472e844b09bd035603b844302c633dc00084ff01263964001845d20560a7402a93e51f2235fc0408d4d01aa1bb495b94c51cb611641d385d51cc9035e057813d0126396400080030ada05c40249596815f022c09e805f0126396402b8e5700ee000c23481e521de12440688e5b09fe0a7404380af1c1e05c40e3804900fa104c72e844701ca52ea057c0571cae00042b181631cba3c5c67b4097807e298a049ce5f00ae395c1fc8077000645cc6bf80931cb6025c6e7815919ee46346a680eb0dda133c3c281571cc2356c70781e90579025e0498e5b089e000c03b91731afe015c72b80430732397c1fc84d322ce20743c6879109fe1e1c7df87b5076e27e427e8e01020e26fc2484093800601dc8b98d7f012639741e98e5f000202bc6e784d3012e241c2b18e0f01ae576470040d79aee27fa057ce5f00ae395c1fc807702b233dc6a686ed0f16350c7309553015d025e001807722e635fc0498e5d1cbe015c72b83f909a6459c3ca86f71a9a33dc8258e628127397c02b8e5707f2112406d84df08e633dc3d1815920aa55646e740579cbe01dc0008003012647542958d7f00ae396404b80d71cb63e1c28683df1cba39842b689071cca036c267844302ae38041f48dcf02ca041400a90b90f3e184423c409780ae396472f83fd0802036472e40578126130402b839f012e410c1e740d780ee000c04991d51afe00042958e5f089e0e740708cf702b2373c0b184d31c1e0f640e380d702221e449e281951f7e1d0470096311a9e12441a981e31ca9038622780770006024c8ea8d7f1cbe00046a680eb0dee133c3d48e6101c2157472e40939cbe01dc00080030126396403180ed1cba34d46bf808101de396c227810301f633dc6a680d501d61bb437984cd099e134c3a08e611b9e117c2b181e91c1e295c4ff8e01011603445d9829d12ee395207dc103012639640778e5b089e01dc0768e5d1a6a35fc72f8001083205640b18dcf1c1e134c06b8111171206548d984e90a9603ea081c0931cb203b472e8e5f08020362077c0ed1cba024c72c8e5f1f1233dc20080ed1cba3e2467b83a1011e01dc69a8d7f0126396402b8e5f1a9a1bb437987170e821ed407784b1079e2394084810b1b9e380426989f881df397c03b95b309f6373c267810902ae398487780ee81db024c72c8e5f00ee000c22483fd01da1e8c3cf86f122e635fc6a68cf702b2058c6e78e0f09a6071c00a40ed8126396472f83fd089203b40708cf681df38044ff8e0e81db024c72c8e5f07fa1124238800102b2058c6e790891c1e15d42698011038e03946b286d5053a005439d8d4f059e05ca070c0e108e503a66a685728127024c0748cf68127024c72e840b08ba015c00080030e3a03242464093812635fc04b80ab9cbe10246a686f70f521bcc3a080d500ee11cc225844d088e39847328e5b21de023c25f8e011c8a27fc0558e0e81d3015c001840f00f9025e03b800303ea0e7c07781091b9e042c70081cd01fe397c12081410e363efc39f86f313fe383c0b18cf71a9a10248cf8e5c812b065444040938006)) (q (ReplayFast.packedGroup 6 0x2bcc8b592cd019e02f46a48d0d197233ec01682f30556010c03082770e8901f60af81b519de03246a281cb00ca00343188d3f030e021c0e786570c8a2bcc8b592cd1a8235246868cb919f6036c155807c839f06d468981b51a7e057c67780e3012b057c0da8cef019235140e580650b4234c436a856d0ade121c29993ed1972010c6648095199633a49b282ff02e107366c98eef1d26387477a8e911d3e3b8422881cb2505019611885ff0daa03240af856f0a6206bc03285a5001a08bc32f83c880cb057c0d781b50daa03242b785330bfe2a6c05086770b0a161c35580650b3a25c40e6800d172e00b467f41cda4b205c401b9365107e071670587cf1c4506d60d7800d0bfe1c2c7cf8bd0835f03240af9414832b0654061855a82e738c41ba8f1c819308bc06485b10389032600681af28aa06d406481730a72057c2ff86d51bc632cc0148c6b0e4e49bc60a868f17e207340f581e90c5e19842ae8dd916aa073c6578d72839f0dd465190cc839b38bc8658660838b03240da8de30bfe1b547c68664836b07340648ea5292e242436a815f20e506be0b99508832b525c86588f881933a940648989032903260068ea5036a152c2a480c90bfe1b54855859915e606bc75141b58a92003436a80c90bfe06a62a7866082e705cc30385ff0daa06a432e93c70cc106a630381b5005a582a0b9c173259a05cc0f986070352073c0e981b5005207140f68c15001a10fc0af863103ea4a6473341f58c0e00042d38ef11c3a3bbc71e8b55010e039460c88f7136618640f8847683e7181c36a81b524de07140b981a903a630540068bbb17e20f5497f8531134a13cc77941c58c0e05cc0d481cf03a607b40da800d17761b542ff865b036a3e7c0f99155038907ce36a815f0aea0cbc122816a83db05cc2ae917a83a716c49fe8ba922f5073e30381cd836a00b20e2cf9f0b8d06a60d481b58bfe16cc3fc41a9845e00340168ec700b640c40d48599035f37542ad41a98daa00b4006805b206217fc32d90cb1b6643ca0c4d3fb0cb505ce30385ff0daa1984064c55d0191057e2ff86d50192159c2af81db0cc20034579822f23360d0a07dc5f124f501f60308476801b08c400686d5031203ec7d28cb306ee01f40b985ff0d8614aca4b81da81f7003465981890b62057c11786d5142257e42c18d5d01f6121c3219551172e41f44048753151e00b459b8b9123c22bec138832f17e6034207dc00d1966057c508822b0312168436a800d0bfe198430385b1196605cc0af8b890d2253ac117802d0b0635741f895f90b1e18c45cb907d10023dbc0d4899b20fa20343c188090fc21d4c45e8b3711822e441688ffb21224df407d825906ae07cc69e93911d6506a69be8b650a722a443c788de82bf1b549208189001a1b540b985831aba17fc299852b02be55447a88f69061a06a42c185b1001a1b540b98d5d2bf22ecc34e843c83534b442d8834526ca19f434e832f0645057e2958189001a1b540b985831aba57e43218b8702bd0656659802c83130034659817307c214c40c485ff0b06484c33e832f067a1a720c4c00d196617fc2c185a507c214c4a3b92130a56345c36a86650a66121c6ae81732aba06249b283410cfa1a74156832283131b542ff800d0cca121c1f08cb30aba159c32e95f90632062457381ec83131b5400685ff0b0616941f08665090e3574659955d0a620f240b9869d0749061e6a284511a7d03de00f80231969003636a800d0b061914aa881730b6600b42ff8e2504da1b0c179852b1a71003600685830bfe169407b87f903120f7a07bc00d0bfe160c2d286d524a256f2006c5830bfe38940b995f90daa179c7a886210c8a192c2d2828d1dca0164894818701a223f407b92410a5614c400b855b24263f448d08571068a521c8ab83170019061e7a886450bfe160c2d280590bce0a3471295f901720bcc153802d030e31320bec365072505e69928d1882e705ccafc85ff005a16cc3fc8cb3090205f20b9d5f90b0637540bc85b302e606a41a28349057606520d4c1790b6605cc2ff86d50d8614aca75936509d213bc7a8864303b506569a586271382250c274856d0c86073a0bcd5f90b0637542ff94eb0daa1b0c2958e4b0b4a345c00b817915be0d14900948682e757e42c18dd5005a17fc36a86c30a961574a438ba502f20db40ca85b3005a160cafc8dd50b061b542ff86c30a7253ac2958e4b02e628b45578b5526ee2c2a0cac3430bfe1b54361852b29d60d149b285831c9657e400b8dd5005a05e41c181950a721574108419589d213bc7a88643122d05e62ff86d50d8614aca7593650b0614c42d28fd115be063c0f284e882e716c4885416984de50d20b3c031241d05964958c6082bb087c0a5c27528be481a0a1d29704522a720a0ce870d8a126209fcc271382479a088c23d0001000e7c4800282071a243b485aa81f70f5c2bf85a881df1b3c88840ed8a521daa04fc09f14c103ae9b78ea281d3027414d40e1845a08a411783010d322c1c09180d907ea1abc0d5874b14061af40ac814b0796231c7eb83970842537c07092d1051a000419282bb2bea11842ed8d2904a23aaa070c22d06860384161846081c3198c2ed8ef91e1e1b8478540d9960e1a6411785bb0d61035e16d85f32a621d3c3bd82532aee41da06aceb5000102fe1a68eb6815f) (q (ReplayFast.packedGroup 6 0xe4e661834482230cec0884113894a044a17bc7f123d21012155c35100cd04be018801f0b1a3df2088c6d30d6604442db802c822304bc1c982ab0da60bdc6ca86b3005a16d419a8eb50222294a1c9c2ab0da60bdc6ca86b3005a16d419a8b0485ef3014097c6d306024444097821521aa0bdc476815486cf13cc9ff42ab86020aac09a8bdc85571b4c359802d0b6e304c36986b3005a16d41808ea50556320440783670e22356410a812f056a07ac43988cd09210d9e15586d30d6600b42da82f719010aae36986af1d4a1a14600880f055636e417bc6d306020154359802d0b6e3a94888871102460acc0979159119d0aae2589267135a0c0434187d10fa60aac3ec8c1111e62aa2097c2150da61acc88883350ada412c5d040fb86ce04bc27a80fb17b64bc409784f517bd04be5f692f117d203ee1cb839909f22e241c980fb001a0bdc097822f056619d493d42b38db208546ac8711056a0aca1ccc397072603ec00682f7025e26d493d834f045e2ac21cbc0fb001a0bdc1cb8393025e0e64824822f0cea0e6e36c8d96873313d41c98399045e263a1ccc0fb001a0bdc0979048872f03ec0068393025e0bdc1cb84f5137a08bc55d834f20910e5e0068bee8727010407d437ba7d2300a07dc36701f61a7c61c8903183e28cc1bd805b024e30d41178231157e025cb01827919250dee7a2907d136e200c1a787d1157e4f0c1178c3481f704bc07d822f06ce30e46da8c3481f70d9c0978c3901f62afa1b3c1351fca423c02d42df9e8a016a097c12f04f73d14a33805a825f0b7c097869f0f5d04be13d82df025e0d9c345929b1eee0ecc09a909886cf0b7c1b3827b0af61ad4931427b85be264c16f812f09ea13dc13d852717ae2e2c429917684f7268c13d885324e50d9e4e2852718a90b7e34f82df06f643841b3437b8d6a4ac416f812f005a43845098b3b14f20c34006896685bf438416f812f072e498462c800d22de182c83e937d1012499c26787e10afa158216fc2df07260dec1cbc6b5256249821c9c12f001a1b7416fd2eb2456127c92183b307720efc16f8c4b0d0a2fa435a8f77096a3192097c12f02ee438408c412f82321a94097811921fe514c601868707663ddc5ff412f82ee04642918d21025e132c34383b31eee04648df8bfe872332a47bf438394222e54169909e86ff57d4579437785b60b4456b4375847a30221a9cfe71eb90cdea4189ec82b737ec784815b1b890cce99a8c88864316ec7e34315869617dc3b093212a6106d636b85ff036a53b2189c68122310c3616d8d1081c30cc407040419e8a486201dc6930081004e01d801285e73a9438642c992362eb213ec34b04f90af67a28854855b1494a1e42ab8bda4a82151c0530e310a7e35f8c68850f3d1451c427d8bea0a1a13cc231189909d62c483e284df0164544424b8da23d240aacfc71eda56942b78a57083a3e940b6801f03d20552123c22f171d09067529247287508463f4949283f31afc0fbcc8d1529039e83e88090dd2183c7b9937f01b6039ca2741f3920207ca0fac90f03e7479c173824a83db0cc458340e783ae112c15180e683a72c9c1aa8b7483a353dc59541cfac2e2f620e6c6a3100620243b086e903931fb41128d68836b17e4014800b26da25620d7cdc51d923a146aa8da31e4638dc0cc8df8830f0ce400041739d6a04420afc683285904ee19e902c81b7183ca28409981b60262095c12b02763132064c9a10e9902b62c19548812b16d4b07407d8d7648d43c1847106fe07bcad2406f8cda1d32032c49f242500362ff914100ca06bc00685ff005a08bc752805b0cbe1f2a032c0650b62305403783d3035e03240068a2d18322e5c50a802d16aa01c49cf8b0a80e3185c3ba9575273501be0af80c900ca01bc03886570ad901c603881af00ca06d40af85ff0daa1984ae2919f0b32129c03e82ff2c6a05aa03ed63502e101c603280c902be01c2037c0650192057c03780718c8615b2037c15f00de03242b6406f80ca16c403781af0cae01c403e8b970b42470203ec07102be019400685b100de3054516825100fa185c60c407d9cf63be480a8eb5066605cc5aa407182be06d4032865700e2003486080951a7d01c60568cef01c6344a037c0650192057c03e8187039e190c32b807100de02b606f80dd1c2d01c6038845108b23cf2038cf3908a63d2a037c6d5030e073c0f680650cae01f402e80c902be01bc0e68e2d1cee3aec80a8f1903920dd4982873b135501be36a8187039e07b403e815f019201942d086430cae074c01f800d0c6201c405681d11c5a3aec0e481c700de3bd478c8df506de0c5402d41ed8102021c0418da11c1a464cae681b3226d01c63068071055e3afa0e8c15f0bfe072c0e881d51bfe372ca75936480e301743cb860d0dda470403841cd82be032403285a100fa061c0e786430cae074c0da85b103da4b4475a8e8b2652464c19781cc83db00fc02e8e711c22391c73d808703960a948eb842f203a1cec0c889ab23260b448e48d8083a701747928f2b1d6238a4797808708a2038c0e582a523ae10bc39d81911356464c1ba8d9d1e263b8401d82470c1a39aa0e7c0c902be15b20c3c1af001a17fc36a8b3d20c6033c05e802d26d501f603285a1036a06bc064815f001a17fc36a8cef1a8a34c40e5807d21822cf48318d410c8a) (ReplayFast.packedGroup 6 0x23ec041808102924faa05bc399069a04fc0408085016e067c0f7887503461cd43b2827d145600346378288834723ec1cc834d010602040d1886b0a5249220d1c8fb0a620cf4125419f816e0e641a68083010206940d1819f0a4e14a408b8871245621aa0d2c7370f0202dc0d2886127d60e620a4c77b1fe21cc408b819e816f0e64168834d0102021414081a5016e05243b2877f02f5052604088a5115a00340a488a6816f0b4447d833d027e02dc31882f5037e0204a008d88834b0e641a688fb0102021434c81a505aa09f43b2877f06f20d4419882bf902e0c920d2c8fb034a3db449b41a591f61a641cc834d01020214198924d11d606942fb85792972164a0d2c081010a21dc16882810ec61d943a8877f04a655dc1bc414991d615e41d1413f862a23ec05b8083010e04fc0a488bb124e149c0d28bd9057e1ccc39787710f72142c28385091d7a246429c866b0ce61a5c85384eb114a04f490a42bf91f6052409f80b71176020c040834d062a249c2939248834b249c29380b711760d340418087010206948ed41498806052409f82210a4e020c040834d057e06963e08739034a045c7f888fa857f020c04391db11f61b44034853111a5052647d86d1027e0c540418087010a0bec3f587bf057e0fe4201852723b6142c0a4834d0b9e239a0a4c8fb0da202dc45a81491171100e18a88d887f30c5446c800d0c060c5409f88fb0da20bec3f587bf057e1f8c05b8083010e149c8ed85090cce494445a8911069a17b440942bf8106021c496852723b6142c283890d057e248217dc087010a0bec477413f837e021c042884f08061ef43f4813f10ae17348ef885b001a214209fc1bf109e100c3de87e90f7e0fe409f440391f61b4418a81bf109a020c04391db0a16211c42581498a62052209fc1bf107617f405b883d062a20ac9cd826d0c0e04fa1fcc31511f606fc117833110a239248ef885687d309b42fe920b23ce14441a892fb0bc90e660df8840862b0c542fe88fb11c20e46368960c862b088418a88ef010e02142e687e91052522447d88e11eda227218ac8e1269a23d217dc5d111d5088605b88b2837f3fe447d4169906a06fa084d12120d102de08888fa8097012c60a8331160e012c60a8ff90096305417d80b71ed61afc35e869904523a94a478055066241141948109006e468c9a28fd7064a079c7b687a70c4a055c0ac81ab063605a4358828d05220d042dd84212312440462d90b51e0e34947748e75231a0e620b4c229291e01547529417201a0e347b68699066241141948109006e4d1419283691ed61afc0d58519177e326205bc2fb00963054a4780550d320cc41f4838d05ea08cc87a8ce1226205a47e78221064a4f5405b83511ff225bc7b690d902323dac35e88cb072213749e78ae285f7012c60a948f00aa1a64198838d1d4a08bc1158e4f05ea4114194832503ce04240ac8cc71fae280c40a8d610636154462d83831d4d012e7a2831507d23a9417d822b04622aa44d68c0109860cbc006961b0096304a18acf45045e41f41fc88030fa23a94463908f0f4e06ac63193c318c90bee83e82fb101a1e0c40183e91e8a06ac5608a431386086463142fba0fa0fa41fc831505f6088c8538c22862b0fe460483150bee2aa218ac3e91552289c83e880d0f06200c84883150a1e26b217dc80d0f06200c3b08ac9149631dc168834b1ff617dc17d43fb9886423a1fccc0920fa200c3e883f9278630421fcc4cd20fa20047b7869f04da479c2fe8351187a3dcc29c853b0c0e08b43318bf70f1e30021f4c38d169d0f8e13685fd23ce482c92a85e487bf19ec24f84a11ad90f5e3e887ab096e19bc2ca43cf921e2a7a1cbc74d072e2d2a1dcc1270e9a243a1cbcb0306aa041c46e88e103223004a0288211ee6203422c861d0f06503c35b83791be2038c0e5903484d7429c08342278b1e566c670926884330c5484840c1811a023c06080c325c501ee09a921b00f6089c10c80cd029a448c2744227a456486c979807b1f8a08640f481df1739086691590a71fda01ec90d95a907f5052603d923909d904be30082ed1c7e439a03dc49d00f6560208ac035044d01ee7f683b9025e17f47f288650a6214b4260807b02920454abe826b04323ef2135c16b081e4f043fb4149a6ca482a08ac07b10ca14b409785fd07723eb427483b709de0f9c133862d0bc101ee097807b0116482a03dc3b9025e2194296822709821afc2fe849d098e00dc0a4826b02d6106420d840f00f6045432d84e903ca0c62135c3b9093a131c09788650a5a089c01b81490a623f947f68219269e09b42fe9151184e38fc6f68fac844f17f42c5826b076d04be1e783b9077e0ecc24e84c71fda429ca34834506863e9c9b2821f05260a3413288af072e444c2628151025e1afc34286971fca016c60a83d7179a13a47c583d307ce1034113879b1022303a1ebcc150a72155c836845f0cc237043cd8c0f0af2417c2c843d5abae00da1cbcea5072e00da1e7c3cf026a48047f690a725e648ac1ea84e926ca3f94a4343d58aae3f944e043cf881e0f3c0ee81e7116e05c21e7c40f07723a94114849d098e3fb488984c5024a00dc0a495ff02d6045479f8dad06824bda1e1c6d7105d0ede2f18e390bcd0e86a8788f114210e762c28b328733360c65f82511b190e5e10f93d11f9d))))) (q (q (q (ReplayFast.packedGroup 6 0x39bc0178eb5047a3a12001c28f04d617fc0fc85832c4606243038d37000600bcac88a01005e2bb43438d370b0617fc56f8b4f280a4c5411e937d1ee6200417f8103212e39e46828dab03ae0d6c3b786710afe16040318455007a037c187810100310a3e13585ff03f2160cb1181890c0e52840178289801a2c0a142d4a113e90a068f09093280909ae2ff81f90b06588c0c4860704d604ec0178a2d0276003456c827d827600ec585426b82762d520fcc5ff04fa00bc2ff86c3001a07e40ae826a84fb032c317818884d749f41a1413b8b6204ea12fc8290dd2325212bd0a7072d092e2f9940e844317bc936421da9d6041a0c4c1890cb9068e617860b18610656136903902c2145c756415b929a580c94d406f80de45fa073c06f01cd015e0378056828b01bc81a413d80de1832054c06f01510066037801881b301bc9a340b380de1b7a058c06f0e1d016603780b280470cbc0178059027a008c5c6405981b201640178b070b7501667528e4f005a493417a8023070600bc34c8023046208ac2cc900f1eda15445d38ea6805f00bc18e8f45065e008c01681ab00b208bc18083f7196e1e9c463405985ea0e0c754402f804606ac5c4831d065e00b485380051e12307c00686d517e60fdc0d185f9060e3bdc0ca84cf1e19008e197802f00460c6c01780232d020514058805911d204f62de800d0b7d02c634c903706510166385814505822efcb40802f00460c040ac81351c6a02c2017c21d065e00bc09e802300b2419c8478117026a456c34c85bd02b50876017832f206e00bc197813d0046445c1d286990602045c175815b9dee349c200815a805f0cbc017821d208a0c8a10ec21d0d320cbc175804b00460c7c7cc800506d60da41978ea5004622647658170805f00d4017421d865e0ca475283a5043a1df2011c0231d4a0e7c3be839f005f00c40108ea5065e3f8c47283cc8047092c1d583a9074e008c0178035005a0cbc7a291a3200a1a6493792a907e2571405e870b060223c411085bd045e3d442cf8bb91a2a33d2125c32f233e092c38580bd03560faa125c8f104ae07b412585bc84af23c42dd824b87de0fb40618e4e84431a642df41c7856600b20e2c4a707ca4cfa0dfc9c1235506d617190e6834b4d2c07541a387e257149548ad5019e02f4a12419f86fe0d0a07ac6bf0d6503ce7e3904b1e923a0c3858b2d049503560cf92fe816b14ec58a4097803e025a03cc2790462025a039c44116dd017ea36948b1501010e11e8015867a0352008c33901a9002619d80d4800b3cd438580b5017602e405e80d301ea03cc0788f031d52004403c830102b2001413b9311043e4794670881f194100160378e231bca071c02f8d9b000a06440e28491247613fc77e844700121cf43d087071a9e0b3c7d440098f321bec21680091ae100160e391b90e560014021873f1dd61c6cb27825e80233bdc38580f51e0611240788e2301e63aa40698f0907fa284418081591bca134c00881c7002a01ca046c2bb011a250c50c418f852633820bec5b90b7e168421040e19902294c11e8b2480ef28c419a8b591eda046434c80e106622acc35680771861053e1b2817f02fa06ec0de828f068d052e36a8533227e4bbca7887fd130e2624243928e82932f340069528821b3a941df911e816f09b449a920a810f06140058348810b0d2c2494083869e124a040c7750fba1f843f2882924d901fe030805d04ad01be05b9229029201fc0a7876100de0204042814b111901fe0a781a30f761d84086806f0106021c04080850a620f8403f88591fd2063c13e888b0a16221a0c7c06f0102021444a952f145501fe086853107c201bc1b78081010a063c03f87ef112a547c515407f80de01fc040808504fa223c11582310985063e13580b6829f043413695c3034608b48f3807f04520694180818f0a6a2cfc4ab80690586053c373418f834608a4086920b23ce0d444008f6f031e063405b822f00de0dbc03d900b11b214ec46b418f834a0c04086826d2b8608b490591e70bfa01fc46786e7031e0b0c0a79398834b043403f81390f4e04920d1c8d310023dbc0d1808701061eec8ed88d9021a01fc114822d04da479c1a48351126a06fc47a41a391061d840378081010a052e1a5828105a2219a086c8ef016e043490687e6821b23ac04380850ba101be0a488b3016e200c3f2810d0296239c8ef806f11dd052e0a588f482a7274c472414b816e08c4115822f005a1a7c03f8081010a1b5c2ff91f7036a208c13c85b30146054c0cf814b1b0d067e00680ad0a6d054e01986d700fe06340b38f95054e35ec1b1900119c50436459810d1006054c0cf80b70e9a068c45381a5127906fe96188ea834b479c43b835100ce23aa0d1c22f02a5067e3f28087010a17320a9c88310061d842fa81a310cd043645988030fa204342f9925b11d504364018761021a0cb41178883010202142fa81a3050a0a24163834f106e0c2c418410d8ec202040428877193e067c49e956d065a566c03f888f112208a40d2891d200a04342c48152834b1eec04180870a1624a45cd8932834702040428c9c833f02dc043808523c641f20a4d07d016d04fe4878106816f088409f88fb016e052443f8f6d1119052609f80b711f60cf40418355029207bc4468f490496221c291852b20f6222a0a4c399069a) (ReplayFast.packedGroup 6 0x1dc00489c716362da41e2835500e607bc63680f31e9249d476c4073805a2da40118b1b067a018c6bc93eb0a721dec39887ab1fe60d9c0d381a1097231440488175092a1a5c70384eb02ae387a02fc05f00e502ae0568bfc80ef08bc0568bfd01ce04445fd81971b3e068c00480771502281c5a286831aa22daa03bc05f032e367c0d180e700122a8c2fa8d9f00ee1a0ca168d61015501de518807727ae20b461641a39b7e2f5a0cbc0e717f600b45a4802314422d9c4168bf6815702ac53640e7815a04ec5fe40ad815a163c08380e7030f0cbc72440e7815a041c83e880d0f06200c3e886e301ce4f0c56589cb149a08645b640e7815a041c83e88011ede200c3f286e3009608844e58b6d01ce18046389615185e0e2444d40e7815a041c83e88090dd2200c3718009139629345b68c7f0be60e1479d90a7034502b65fa80ad045e039c0cb818703e5065e0049457139a467493d4187801200340bb927b0be22fe2073c22f001218c4a2b927b02b607c2056c0ad032e061c00480e70d0e1a8c401876110121ba4081822f1545039e11789eb0bea21bc1fa80e71495065e3438023005a065c58d8aef045e07345364197805a1a1c058822f032e281c0fac1cd13d5065e01680b1045e017c34380090d4620343c18abd03ea2a02056c0ad004600b40cb80b11635065e0168023001208bc06a800d148e2c6483e880d0f0608bc10b40d596de11040cb8b20815b061c05680d517f502b67528bfb0b0608bc006922304f202b41d98a2102ee41f44068bd70f0655045f291091602085e56281f582f62d220c3ce49048e02c41978b1a801300240fa834d030e2da410b82478672392210bc1870012292435b8c7903ea0d345b486e31636020463b418783ea0d340c3821716e21b8c1238eb506e20002123c217030e07d41a6833916e1085e0fa834d0012041c10b8e4919ba091c5b64217865e041a0fac1870012271c4e7810703ea1b8c4c641f5869625a40c389cf0012271c083907d10023dbc35b81f5048e272a0fac687042d01be305806f0fa64f0a0c3c187022227241a68b6a830f04440c380090d721adc135898d138e02144b4828512fa02041aa89cb105a07d44e64285801209ac4e381ed06621a6445089cc84d704440c380090d6e0d341478b6904d607b4198869911422dba135caef01022db48f381f506a2019c5b74187940e0d344a84009850a08bc0c3896912a2272c1a5898d0cda25f415289cf04d608f400442a5830e25441178969050a272c1a5898d005a03544e682d30d6e036c1354187845e0a141a7834d15962a043368a6d1d6a09ac4f5823d030d035636b80d4851f1a7c147826a850b08bc14286b704d6185c147896912a2273c09d89cd05a61fca147c34f069a2b3c4f58a81066a002411e8a6c850b1adc343822f0d46200c40087e51ede49b4135cac9069e2722123c6b720fa20047b788030fca49b402541f3954608bc5fa41f195962b2443689ea814f029c75285eb06f6479c13683511ee6181c2f291ed075e231a06ccbf50bee2a8a062d34b034a43da058c303020e2d34054c0a906aa0c0c083805b0d1a1a8c7b98821100220343b7878301620de41a689d68163275c152845906aa170c1a693eb0396038c058861f20ee2892058c7770f9202c406c8061061102a61aa830300b61a7c0f880c5058e02a42fc86d51ee6181c32e8cad0cc102a60628303020e0d5431c805b0d1a28ac26e893f13b61a8c7b98821047a17f41a688091002186c84387e11ede1dbc13681cb015253e4184875f0e36091a062c303020e0d5431c868d03e6276c351834d018907ce18181f106aa041c02d868d0d4620343c1837903e643b20f8c1070d1a1a8c406878310021dbc40487e106aa3dcc30d8821126227441a693eb06f207c4054871b14a608f4a7c83090ce2091e17e87150b5904be300834923ee0bb414d81b3067204ba112c00d228253ac648410d821a008a10ec1eb11fe521a0fcc0f91285059606680bd0561051e3ca80b0824b49d41a2409d8d0217dc09940639722008c57d80630086284204dc09b013a479c6be8bb2814b06044244063972e051c03186b7005a05940528029172a0e0c06d812506962d02092c0630d6e051c0528029172a2e5c01681650706036c54b40a58046051c0928b97171e02941cb85f929d50596011802d028e243c092414780c62e5c01680231162041c1234125972e0406016802300b5018e0118b970c7a2e5c080806300460292031c101172e17e40118062823b323c164410389e208943ce4101805a2cdc5cb8a11045e008c0808b95001a41f4406878302060d5457e4003845e00b400141039ff62a4a080ca1120fa0404178880c820308bc011868706aa0734534406f8fce209ca0486e480c72e3c10e8396807b0494915402f8016256200cc2d106a605ea001c03d005e003409d85ff00061afc00c806300b634dc2c18adf1d6a01bc74280dd94de08f4569406f8d0e1a84406878310121d4c1688ffb21220d641ab86311d92096403f8f9f0c92196406e8f591ea61fc40374063846208ac0178ea500c6059455a811d1ff5018ea4d812520dd00f600c802f00b634dc118822b0b0617fc75282850c0e55442f093811f6256f40a38271024a12bc3138e088033280459b802f1d6a003483e88090ea62dd4578823d04aa)) (q (ReplayFast.packedGroup 6 0x1e0c4008f6f10121ba4401876100a608bc080823104561a1c05680d501ae226c06c8a6b03922c2206cd04102f614e43ae896281af1adc55e8a2e8127014c11781010d0e024c51580ab839a27a2049c0af00a50246029822f02021a1c0558091012628ac057c00d144502460558053045e040434380af012203565f081cd153d024605780ab20fa20343c18053045e0034048817b15fd02be055907d10061eac029822f02021a7c2fd858300c613e466783b30b4a16fc0068c011606006404840ad85a20b6c55640aba0fa200c3d58053005a018c5a284f9199e0ecc5a5800d00a604042fd858317321692049d07d10023dbc0e689e5071627c2048d07d10021dbc7b780dd212e0b641658a6f20820d549cd8fd308b214ec29f830905fa02ca029c065072e041c15e806300ca41f4406878310061eac0298107005a016c04884a30155024650e8aff02f60f3a029c065020e014c352806300ca00b45a283b509f20e5c0298687020e1a8440187ab04123f045a384970976045c9b8405380c60194016800900a62d1427c91ff0945014e0328107027201941cb8107005a016c7f58f1f28a64b6425e91750cf6245402985e704e64a52032c02d169a00b4582809301220d5434686a3101a1e0c03e805b00ca0de2055c1370011024e048834b154d0246016805b121e01f60588b0480cb296c2fc94eb15a2294a024c35500764024141403d801234dc01e83bb0b0617ec5ad807c807b08ac2fd80650156018c01e86bf0b062d6c69b95f9006e0eb442e898b077a454c28f86f50126181c32386490c46079436b800d063201241a0816128ba1de412784e3056e03c40018091145a2ad413e9506815734dcafc803100661f547e84093886e3402048c8972a062bb203fc8691f2901f6afc8310807b08ac69b803d077617ec2c18b5b2bf2393201ec5fb0722018c09d8d370bf6160c56f8489007a1c2c3f8403d8276160c2fd8b5b1a6e02ec05e96731ad61d64845821f079210e4afc803c80ef2354031405f8b6a17ec2d2404d8686494c4e082c3184d010e12f939a801300247fc804d00ee002402f8bfd0086016c03e8277005231dc004805f17fa0134021805b00fa09dc014807716362da41408a4880fb01f45fe804d0086016c487800880fb01dc5fe804d0086016c02f800900522b1a03bc05f17fa0134021805b0bf20024a75839680bf2ff402f804d0086016a02fcbfd0086017c4fb868d009a281c03e8077045e07d202fcbfd00ee010c026807f15de4e144048753045e017c587825280ff01f45fe8077008641f440188090ec21ba403f822f039229b203fc07d05b62ff483e880d0f0620243a9807f10023dbc343800903220d549cd9041157a0df430986150d6e072c048928c80fb01dc021804d17fa2dbc1178acd0696035203bc043009a2ff4004807716de28ac590868d0d4620343c1817b121e2b3203bc043009a01f403b805e80fb010c03e809317fa17cc0048687015e1ffa049c04d16922c045fe86870be61ffc30a86a3101a1e0c4008f6f251a1134004819106aa4104aea837d03962224048c0e5028901f6021804d17fa2da458d9385101a1e0c03b94b3157901de004804d121d01ce176956504da408c0d98348809b519c004402fa2a65544af88342805300bc01440439e8a002200ac60f18290026055811100fa010c03b8009012200545248ac716d20f1458d8c2b05a21a0c06c942c802b02440398043002a2dac0c9808315010056048807d00e6010c00a8a6d163a25ec0414015802a02440398043009a14a44b28755185901361aa80150086027455140158d02024403e8043015600540048a070a0a27dc52589eb009a0d542fb86cf0b6e4b247bf8a4d148e0b1c2408960812311fc055407d808602ac03b847f0d32523c02a81ab1ba608ca039c043015601dc4a889c7131a25a4039897d03da27341ed89c880e72544021896900ee271c3aa89c8808701dc5fa80ab0012010c039817700fa0cd4198869917f61a0451080d710322daa03ec07302ee010c340800917f617cc189877b0fea288403e804300e62fec0bb8009108a1f6c055811115de37445b54073808602ac36881111ed602442988069015a01cc5b78c7b164201c463f4073815a01dc6e080ab0da23dac0888009012614f403940ad81561b447b5811100122534026409380ee370405586d11ed6002416d807312f2503494d409181561b447b5811100861a0400481a317f601342f983130ef61fd45a4807d85b641dc64a942d06a2182c8f38b1e80e7044434088450fb601cc0498b6a80e70b6c03e404d8d0228ac50389f70ca2292a021c0ab002a16dc021833d1f8d010e055960108fe14da00ac0ad17fa018c03b800908fe0cf4026804309e601cc00a8c511e9231b2039ca3d1e92291a00ac33d004601cc0778beb002a08f4589407380c60ed419e8321023231cc2f98fb8808711fc0118042809b11fc011804d008728c45868043185901364d3806300e60cf423f802d00ee0024294804d01ce024429483b527d60f5c3bd40e780462c02026c023160214a40318073067a11fc016807700120134048c0912222126c3eb8e4916d9024636787b116dd01360f7852900c60cf41aa87b1009a44447a486cf18e5013603183b5067a00b40118ed91dce4d2c026927480e70cf423f802d0046) (q (ReplayFast.packedGroup 6 0x580c05889da81f703c401a8ab7187e49ecb0183c501623102078c03501e2276483e880310021f947b7805c81e3046401a867f01e241f440187cd05722642078c119006a49ec1a78add14e2020456d40dd80b24fca058cd3b012502a602c827b006a02a406e93f3016103761c68990816303ec97c803518b102a602c827b0152046449c8035251502a600d80fb006a2c5c35088090ea6016c4978d5900da0b1c12c40658286024a02cc035181609ec079806500b2024c01a907d100602c402d90a7015102c601a89410db21c4410a83391ab241fc1b188cd06fe4d9a02cc0f320fa20047b788090dd21a1c13d801b28b234442f6947924960c3416e82cd0896075c02c835f073602c202cd07d10121d4c02c406581e6180483e87df2282148c004822301e2024c032869b0fbe18048a086d504f612045b190eb06560d441b58f732af6181c43990e480cb1f7c01a806500b6120406e92b505c255a2079c03517fd03c601a8be880bb49b44eb40598ee60164030805d04a902a66e092b2812f22fc0c195f902a5021e46885d2803700d404980f3012e016c0788a0b14a627ec05483552c3228ac4878035141619fc4f78249252228d400d808681e303cc04b8a23001a28ac117810113ce27941aa863901e104063438093001a28ac429805b045e17d483e81cd100620245a28a0d0dd24dfca27853908e254144a4894a812f024c04b8101045e08c41158ea5189228ac05b89ed1fca046433f907d100a1f64a338952816f025c6248339016e071a079c0351e8a03cc7f2956d022e041c4aa8a35035614a43758a40820f03ccab681171fca41f440187ab045e08ac90e8107147e04640e74107801a071a079c03501e62892080c035144903ce7a28093045e25245118853001a31148e7927a8193046409583bf208d02de00680971c9a1c446ac894507ca20cc15a94612cf6217a03dc523098a046201ac0351fca03ca01ac03520fa200c3e88db9016d00d6079858f006a01ec05b80c917ce00d405b8687020204fa064c03501e61a2c06485310202041c1f1922707be53849ae9431022a04a41d641018c6200d42fe80f3018214c4136943527aa482c080922701360f7c0c08115204650c43a4410181e6436494e83b3249d032601a85fd0c6203cc34f91e70db6482c1a89399234a05dc0ba907b001102de05b80f3006a0404064860107862d72064c0f3020202dc0648b528203040408340b7816e0dbc02d8101a14e03ca05bc36f01e6163c01a807b0bfa09b48f3920b06a220847b98607205247b42f2867b0202301405b94c3001102de7529433016d0406298894681e703cc08383b9006903ce07981010d0e00d42fe907d10023dbc40187bb23ce09b4905835102ea3dcc41086070a7240a42f2842b23b600241f4818d045a2172079c0f30b1e3704237410181e62f841258bdc81e703cc7a2803520fa200c3e893c30b1e2f7c5ec934d030d03ce7a2907d10061f4401a93c3020226bc07989a8820341f440187d1006a08a49e18529024e4d340808009044648745f641278a5241f440187ab211e487408b961717cd040601a80f3a69a163c0c34035806a089c3a640ad8a32002204ccad706ee0cda043c525001100d60568087020e41f44068783006a02642c7832f214e57d45a2834306a2248c3348dcd1ff6473a056c087020e41f4406878310061f4401a90a7168a4f0c4dd8ab9043228da043c099006a163c05680870b1e0464491927a815b095c053cfed04121a94a2982a31e3d00d604c858f006a3d140938397026e14cc1f08009067e149433440358b1e041c197830102623384648834306a200d42f5833f2282029a01ac099096241f440180ad0fa254c42cb85230232473c1f08034815b1f449e1858f27e64984a98409981323d149764099820e0e5c2c78087825a082414391c7008e05ac02882332b9a3c6c2b640358b1e0cfc04380ad006a33142598dee810f163c19f83b516a629ec7b982d320fa1a1c93d8613251a200c2948099051500d60568378800b14d440383c1006a162c0024029810e00a2078c22f13e1006e181805b02320c0c752801b0a8e49e200dc1851eb6489400d82711215039e1818173182903962f594eb0b810376300855f1f22076c95a40d99dd23b8c2808e0481af09742108062815743fc049c0230005024613882f280a719ec8024005843e0eda001c0530202160c752869f000a000c2d082310456234409a921b29fd000e002805302023a94117802d0d3e000c34386a31012200440687531ede1e0c048809316a6160c118822b11a234dc33e85fb2936239401682f51762018c05582d11ff6424412c825306a207bc0368235252a1b6c24486c31d8a14d42049401035d02ae69b85fb0b0600b453a9041273614e430395511ec22b7c34e8ae502820544922409380a600b40808005000634dc75285fb29362394048822f046208ac34386a31762024c0e692951549024e40486e910061d8453d8d3702064bb40c08fee812308bc5008a2b0d0e02aa002c0d70122014c080869f0b7e08c40318d37000a44d4382409180a608c4080822f005a0bfc83e880310121d8437480910012024c06b8a0114f62d4c081876d25d9035e0168053012600345a5409380a641f44068783045e024c06b800d160605ec55240d781260244004907d101a) (ReplayFast.packedGroup 6 0x2c11780290b0617ec83e88030f76476c0ba8017002606e402880a3017202f418083450eb2521c18b8eac80270c0419785028017001c02c800b0026519c17a40138026005ea338006802700d4005869f20fa20243a985b900b2005c04983f5000e064400185c300363a9426e8767026e39441ee901304b2004c1a192531d1a2704161829d0436098c944875b10921bc40288d4d1b1d004e6a980131b1d002e02c80170126001c001805b00e617e409b800b009901ce00185f9000e3a943a3852f07ba404c00591d9076e0d0c1a4867b0cee0d8c0d681b319da2edc07e831919ad016e02c80070006016c3a3800b06860d241c081b10601016e02c80070016005c7514059802e001c001805900e6243a02cc00304da17f4003819100361a7c2dc80c120fa20243a98059297a016c074920b00ba02946ab405b84da09dc2e182c7052a094c12c91e707021c0474b40598006005c4878006802f3d14003c0030126001c02c95f9045e08c4115805b0a9a19b403d80171b9a4bb493d4017802e001c0258b770035005e03d801700b208bc00180070cda1fbc03c407b800e012c00b800300b217ec2c1822f045657e46ea805b0cda08c4049854d20fa20343c188030f56006c35a8d2f190601ec5bb8ffb17de0d4411184f511460d1400483b300fe0634739407b80b208bc00195f9046208ac049805b0a9a005c64186b5000e160c6ea907d10061eac1978301022e585c550407980060164afc82310456024c02d854d045e005c00d80a924f5016e00180070cda016c02c822b0462000cafc907d1006024c33f807900f61f3203cd38900b1019604c8a8280b7005c02c822f1a0e301202cc0f300f200d483e88030cfe0164032805b13221f3202dc0071d4a005c00185fd00b501967528017000e000c2f5833f00b7479c136836909ca232a02cc079002e1a7c2dc803518b20c145a6805b00ca296c17f9050802f001c00b800300b24d341fd4059802e08bc0794017802e03cc003809300b2000a03cc0030cda001a02cd5f9009308ac3be801d806609e48094017800617e40038093001a404c1838017076e19ec33b858b226200743be4011aada1b5c7214007800e0ce400d800301260044117800700920164118822b2bf23f940548eb5000208f451780b7183a01e41a78a6a80f3006c4ea8b7712d50176067809080b3160cafc82790dae16cc41181652c4608140684049800e004400195f9012601e402480110d0e000c00d8c13135a1a8c1a7880310121d843748102809300441178aa8800f00441178687000e25bc02c804914e6031c543404980ba00440038687010e2d3c00185830bf6006c02485f51825021e0018af5039a2cc202ec011000e00346004059800e0044117801b004a003456982d1169d00960128ae505b62a1a012c2d105a62e0a003c01100063ad41158231045e160cafc8093003650144018809101a1d4c3c1805900ba08f412a8087000e29f40128b7702f61fbc4cb8d2f1e750096008822f00b2024c00195f91d6a006c02e823d0002160ca028803101a1e0c404875304aa001c06f806d05fe20043b78f6f0fc21a1c1fa895f004a5744545835b06ba183c9bf94b50b5e19c422a830f09aa1c22012c35527d60c240f78024800f024c06f800105fe08bc1fa800d244609e42d9931f01fe36146d5800708461bbc389811f0236067479d819904fe4fac541405d80b2006c008822f051201745bb82d115ed017653a82db14cd016600d9405101a1e0c40486e9002208bc8fc819b00b201740588a7514ce183c9bf863b270e14e4238823e8163006c8fc805916ee2c2202ec01b14de2ddc59440598022006c8fc82888023017401a801b06ea004402c407d8bf20894183801680bb00d4582405b98b248ac9394059806a01f2001c05b1fca016411780b100ba006c00188bf0d0e0464a21908520fa20243f080c913c226043ba8ae5069e277a064c0c918222ddc55540c990da580c554400380ba22fc02d80b100b217fc00191f70a6e3a9406e40b1871a016e02e805900b617ac058822b0462024c93d88e300f502c602c805b0bfe02c202dc059045e024c83e88011ede200c3f2805d00b61afc29180c90b66057407d927b117e03c207dd07d1a3e1a1ca0386c881930164291822f288649ec02c80b180ba08bc45f8059045e33cc00d405b85be01641158231045e024c83e88011ede200c3f2805d0162032402d86b701e349dc4ca405b812608ac117805b24f62214896827881bb059c13c40c991c60322058c69f2219017602c800d00361a1c13d805d016203c4a2180dd0b8a056c8d340f18162017413d80590036024ca9d8687001a02a4a2180dd99e64212058c6870036016413d805d01620034a21908501ba26c41a78aac81bb1a1c00d805904f60174058800d2886421406e834f2c062ddc4ee40dd80b2017404982310456394c6888893016d02c6115823101260034058854d25d6236c42140b19b9a45bcb019260815337345c0953d22dd017611780598152017402c827b21c200d49f9927324f502a602e805904f600d47f2899080bb09ec01a80dd20fa200c40087e51ede02a402e89d8815300d402c80a920fa20047b788030fca03741a78add24da2b6a054c0dd0152016413d801b01f649ec00d827b00b202a406e80f1006a0f1429489d912da)))) (q (q (ReplayFast.packedGroup 6 0x8240b980b728ce14cc0de81bb022e04dca4380b7045e03940ae890102c202241a4800b04b615ec0c487e70f5a0ab406f418980ba172a09bc0b702e63a94117813703120da423d856c831305cca33948682e702dc0ff80b70a66090c0de4169a416002c1a4815d016e24041178169094e01740b0800b0af603f412d85cb0fd220a406388a901a905a605b8ea5069209a4148853302d1057605b8ea50a660d14116895706920f5413281a1036a00240d681eb121653d44894151a852054a074c0e9119d047606380c905b6016207bc5eb020208bca7640af830a066c0db409b821656e2031c4650371017630580c6807b018c781403181ee00f42d9858301864cc4afc8031017601740d7802d26960d140c6803704e6494a02ec031017200f42d9858301864cc402e818d005a521a02ed5f9007a454c13985b3006e00b401e813b02a602bc2c180c3266204ec7a88607045e1a3c02e83d300da08f42d787e110524e6c064406d827601cc0ae809880bb16841ce403180da57e4018805d0726062c068406d8c4206c47a840318b0657e4018806d03160472036c0c30692087c138803701a206bca2581b28063160c06193312bf206340198031290e32840a8403d8b06030c99895f90bfe169401e83bb04f206341a2834900da4d2c4e081a5043a06cc0048cd1152901b636b819701360e4a01ec13b0bfe160c006822f005a016401e86bf2c460624303807f02760574064403d827617fcafc8583045606640a98059001a030c34785a50d8600f417f81cd04de02b47a885390c0e191c0b9806d0d8e209c3a8815b04a90736061818d118906660cc949b230901d61fa807483970fd41ec406387fe018a0e4c4ff0a6d071e27f8556837313fc83140098a3600220dbc51d001106d628f80088367148400441b1886e00220c5c18b001106be21c8008835b10cc00441a98a8a00220d3c5150011068e2a18008831b06340044185830a00220d0c4ab001106762568008833714bc00441998a5a00220b2c52b0011030e252800880a7014c38f409b81860592044c0890135065e36b8bc6829f07f40a7402b8b6600aa0c9cea5070d017605d805c80bf160c02f419182a60aac8f3418784c2358a0c1c34f0d060164a4f80c88283071c05b41158282438408a40bf817e479a0bec97f12aa08f44eb417b883e23a4031417785ee018a0b9c2b700c502fe05f80b6825f0d3423140bf8c0200340b0812f017e4394303817304b609b464d800a82e71804a7582e72282039c9b3908f24a502fe09780bf02e600342de41738c0253ac36a82e71746199205fc12f0c0245040068161233253ac36a80e7019a362c13681a9090204dc05f416781924e6c06e40bf8016050405580bf019104be097836b05de039c075412f8c024504a7582e7001a039c1b6832f211e0dfca0b40e7805a0bb436b80e7001604bc0b3826702e605dc0ee91ee82ef039c005812f02ce099c0b982012ad105ce973898482cf0bb4097860128ce43da097c0e700161d1c97382ed0dae18042428661017a0a7a073c0e706724ad4242847d05da1b5c30082a921ce06d40fc81b70535039e303822f02c204bc12d8c9a8007000c07341618006303a072c00301c90056001801482bb000c13e4149800605220adc00303a1054e0018c14828b000c44f4143800642920a0c00318d504fe00187268273000c612413780061322095c003188d04a600185c0824f000c574411f8006299208dc0031c6504560018f84820f000c761410380061e6a080c0032a5103fe001944481fb000c61d40fb800624ea079c00316f503c60018b8481bf000c5f140dd80062c2a06dc003155d03560018bf08193000c5aa40c78006306a05bc003180d02c6001895a8157000c4d940a98006278a052c00312e902660018af8812f000c588409380062962048c00310f5021e0018aea80ff000c56c407b80062a3203cc003165501ce0018a7680cb000c59a405b8006266202cc003145901360018ac2808f000c5224045800627ca01ac003141d00be00189fc8037000c4c14017800628ea009c003189d002e0018c18800f51ac0044005893e0022001c00b0006024c003822f2bf200141158533002608ec4a24013800e002c001869f045e00a400280ab1b92160c2fd907d10061eec00980bd0eb210ac00b8175030a002475691db0d0a03545a240178006002c2fd869f000e08bcafc8029002600140498483041a34dc1158533190e06f441a804704ea05f2009c00b0006001c049869f045e57e40148005046214cc2fd80a3005e09c4009847b1f224d6a009c003001617ec049869f000e08bcafc8029000a14cc11880a329e6239413a8013190e4fd40de401380061a7c003800b045e57e401480050a6608c405194f311ca00bc13885fb0b0605fc06884350fee5412002c69f000e000c005822f2bf200a400b8009002617ec049800500362b5c5698d0701b6519c032401ba0fa202437488030ec2000c2c195f9000e006c34f80351926322c6ea9467165200645bc4035800e000c00d81c916ee519c5ba40178016001c11780968027001c00586a710061eac0098dc3002d004e026800b0d3e001c001822f00521a9c40187ab0bf6024c2c183f50b8600d40098ccf085601143ac844526b10136003800b002f02ac5ec4013822e13fc34f80070006) (ReplayFast.packedGroup 6 0xe005800d0c62001c001814080170164003838d01ba003411781610d2601bc0c8800a801b031c009800d000e1b5c0088baf02b60002008c00701ce00741b08010803b001c01680e701f60122006c013018e0034003802d01ce0c0403e805519c20f748b28cb11e9d004e19c80078012007c014801d022a001c00980a9010e03c41a686831456050ca39400781be00a400e81150d0600ac02d811b000e04fc4ae80a480570074014801f00560454003818300f500ae0148007023e007c44d87f524ca054a00ecf450086010400e800f04622ce409682090176028c8e340298012032400f8029027e045401090a100b2527c06d4029806a00a400786bd25fd007e00f812b020e008600680b6803f007c0738008803f08bc094401d8082010c45f401b83c207640b840198a762faa00bc03d1a4d0026117800902c2002c2bd85ef0086045400b812f0191005e02180aa801302fc003c0070012482c00b810b00aa006a00bc007002e408c1368009286a479c2fe80c106020c5c76692e3268a231a00bc0070012005c00c8300803709b4a1a85fd0182035200cd20b04da50d42fe80c10216013c06a4017800e0024905826d286a17f40608043002e007c019818d014202f401b4017a3ce0c5c0ca80511091002602e934b0086001c13685fd21ee001c1368ea2800f001c0218008800f001c063822f02c2002c2bd80fd0d02010c08a881b10261fa47b78d6304b6010c08a8343030e0d44349801b01321f0c017400981560d340644007845e040c31285b90aed000e0018041117e064c0018041117e001c3608009002e014c035800f000e17fc29286830082002c07b87cd104a04dc0108022802f039406f40098186068c0c28008800700741c68017015e00641a780030035006600e8017015e0e3400c4017803a0e3400b80450033000c039401781ca054c00e838d003200ac08a801700b2354411e8683012d005e0728019003a00ac2fa8153071a00543478eb5005a04542668031002e0244058802f0d063cec86692e10fba1fd40eb835b00ca0b5c61085ab0b5e112c2bf8147039501962fa8636806335441698ca50ad2329a015c38d14560194001c339000500760a980191d4a045409f811f05ea0074015808701e202140b085831baa0394009868301e2021c08f8065027250b2015c01900621a0c095802a8063006408f813f02a6039400b8b4509ae20b485f80968057047c0a98115027e206c3749264803b054c00580ff02061894655811c80330074015801900621d1a00cc071003a00ac2c1806d1d4a37540a9805901e6006403c407180da01fa015c0e50056054a036c15301ca0034015c10702c2428408a802b24ba206a015c0db069e02aa00ec00b003a00340a4810902c10076080813f1d4a03940a9812100da00ac7e68279003a08ac087810b0efa2ce47d0816a80db054c005802300b201b42f8807300e201ea036c023027e04840058617010201b2090c00b022a4284093811d90360844409410180163a9401686d702020584093810982a6185c62b410181ca003497f81c91f9a063413c403181ca00c400681c881d30764adc40e5826a11fc97980b6815f01141a780b08113570cadc83488083003c2fd8006806b1b0400340219e8a519c00782310086001c2fd88bf0042521c2d1859b167208ac0c280cf048206e4a4a8040800f519c029806b015e00d4003808901be1a0c2928053005202bc0788d5102a502be0148053027200a47a280af00ca010c08f80070112037c292868312ba014a057c0290086047c003808901be14940af4029808600a400740a7823e3dfa044c5351d4a46ec007406b86960322007c00f016d00e604781b4804302e40ff817f230d003e00786bd0a6608240968b610ade0a640e0400f8042010c01c818129d614cc104913319c20e5433183430586003a01cc533008600e41a44021808601ac00386bd0c0a06142998ea5068a0d24a1d82bb004243c408481bd03fe242c5d181a90ad501ae0b0804300a617dc340806b01920d2c02c949f0a4a029c06f406ba9ca1b643028533041e1ff40a5814f130e46a2029c04301b500de03592e2805300a4a764007830a3a940cd86c3000e02bc07290db00a602240ce8345069200dc15d85c88113066c02990db0012159404440e580863f32057d4eb035202bc21581b1068a002c080835102a1001e0cd8043117e039400381b1015e06d42368c5c81cb55841a440078336010c45f805321b6001c044c63f024200da003c19b000e02bc0ef9102800f010c45f80890336014c86d80e50c6a37a401b934b0692001c0ce85df26625882072c0d103ba0d12044c1fd0415014e0d081af0369010e05b890128ce14cc75280e502fe06040ae83410086002c2fe805306d202248118e9d2266035642488ca80a717f4752927d209e03a2021d467045e058402980d50bde182c06e80c90086016206ac0b71202031a029c0b71202031c05b9467045e058406a85ef02ba0d447528901045a008c08e86cd0a7208a402940d5845e05842f7815d06a203940c280b71202519c06380d5023a14ec366415d816e2404a33805d845e05848f38343001603f412d857b03121f943fa811d018e017431b413780ba059a072c345016e240411780e5241614e41a8816100160d2412d8103199903960b48feb016e)) (q (ReplayFast.packedGroup 6 0x15c76e84151a31003600180190036567c0888013001e003493886271c063b5476d8501036606dc33c880a801b006400d800f003a003476c8ddb09a23b6a006c0030026093400082af2b3e044400489c106da0fcc89481c303c607741d481b301b200347838f0d1df6388420a845300ae07ea006c00d016900766f38f0f09a23c2a00dc0030222004c1268001001e0024aa68627037e009a00cc003001e0024a0980188027000c00780090196033c00d801d20320aec16180050222504c7fc8fa10042001c0099309004a00ac01380188057000c1f983a92b3e105407a80ac804f0004304937909a24192012c003003a001408880091ff23e84065801b0576521c01093090026001c1808131031a504c16182b5019e02ec52a8beb004e1acc35784151f4a106c33b8429005247b49f6802516be2d5a014c0090665009e5f580090d7a1afc33180290cf202b4acf802680532fac00494ab004f0ccc214402180060014088830102623fe434b91110186025435e80c522610076001800f06860c04002821f04ca504c7ee8ed9203e006c065800f0012001c76d801909a2133c6ed8ed324e256b4acf81b280332fac58a8c5f00ce28fa006c00d047a006200dc0030196005c18094871ff2026a007c0030222000c00783510d320afa00ac0031ac2008a007c35106863d84004800f002a000411e81d2802b0d54504400f9606002600186d1001e005c0048351000a3f1c2da834506860c040858055031e1b0c122957b2096006a004c0050006005c7e38009083a0c040b180148013000c00e80171f8e16d4a09800f0bb23ad433b80090042009c00081791d9a0a5caca837f0bc606e2013c003001e3d24015800328263f1c2da801d001200847a4959f0da20554014830100d2287c0ab8063004d00a600186d1003a504c7e385b5001200847fc8f4902aa0f7407483448043000c7a4800f00420f740b78055175500860018f490da205940aa82130406023c0078eb5002e485c03486c3035a189414b829305890026001801d002e3f1c2da85d91ff219e423f800f1e921b44010802d02aa080c10991f1006200a400481b5015a49c40d482e501a20d0c1328ce0805300bc014403180063fe44a493370d8500be2928527129d00a67508028805b000c0078f49005700ac00981708057000c7f88017001e159c1224029a77e287a010c003003a3f1c2da800f1d6a00040cf8178803b000c00b8fc70b6a504c00785d91d6a19dc7a486d1034a27048958ff100aa00743618155031e058c28180210ad6414c2f48029071e005c5a88c17105a3042014c003001e005c2ec8eb50da23d2423f8fc70d0a3fe4a0989c122563fc400e86c302aa07bc0b181230b6a01540c780890a0605d4010856b20a619dc2f480010a7217ac08b809f005234a477f8f171e0900a675086cb104a1f442cb817d141603b451a40218006003c00b8fc70b6a3fc402a86d1003a1b0c0c79253053a3fe47a4815502c6004c4e094132256069475a8411082e11d42b18001003e00a401580211a4500ae01f80750dda1d5c3c5802b1d4e36646b38e94805700fc01681d5005611547448ef8805b37846a18dde805704f43c98d888053346c7748ddd1b2245b4776401f8002539c00f93ab1a35007e00f8251004334940a28d1c803f3a7c0a28ea6803b000c00780171fe2048c4e0934b1ff23f1c0b282450112412c04640178222000a00ac003001e1b4412285748023051476d400f9eda000a006c53b147d001600180052c1e000c0078011001a00140168023067a0c0402a801508fe048c00b870b01722efcb0486b102f6521c35f867924624e9a00bc003067a003400280171ded005600180051f8d003e0018005067a3f1c001833d06020154002802d0046122474c86cf0276494c00795f5031e07dc1e840119ff2000a006c003067a000c0029589000a00b4011876707e247a4ae280bd0e1603ac1d04005800600b40118005067a3fe400a400580063a94016802308fe0cf47f88ff90246001409d822f11ca16842cf8599137200740088b390c9e007c36186a9268a1d6424480bd0e16003200fc0030d7e1abc41c83b0803b000c7f8833d005a008c00f922c800b000c7f8833d005a008c002801d003f09142b3816c803b000c23f833d06420f1c3688f491fe205549c191392b0a058c809919700ed0016001833d000a3c04357400580063fc4752833d004600b47fc801124a6087c65095f50262063c007847f0b760ba4002401580261a5c077814d0b76521c089914880270c040ac815724e20492008c0bb1f421c2c0b8400f805a008c0d2819e800b000c3548697001e0dcc330817101f20012007c0030d521a5c954854f27c20ec2005c47f00050016ae2848b0761000e002822f000a008406d800b0006001408680c900b203740638015007500260458038800b003c005800900160014064800b020e04fc08a81610d02527c02c40058016001403d835500e6429c00140058022004c00580c9022a041c0b086810266002c09f800301ca011c08a81610d0204cc00193bf000a04d46de80928027041c005813f022a0584340800301ca01ec02690bd0d2207bc830807f0a724372008c107001604fc08a81610d020044053807a8023031c08a868100164a44064400d82ee168406b400b9fca000a003c0cb1fed) (q (ReplayFast.packedGroup 4 0x189c75289c106da3fd431681e30602570c7e78123194207145f5801d0052000cafa894500bd000600180052826000c00680190036004c126800100c200245938237047204440048c8b001e2dd416d8e9b267256544b98ecd05f23a7417a828d1dae3b7c2ac80d31c3609dc747844d266a0c9c76d40198006006c009824d0002003c002800d001203947f080951fb2046400c8edf01c22dd4199809d23ce2b4a00cc003000a3f64009923f0031006e006800914a90036002800300260934000800f001200342668fe1222256247ec86bf00363fd4010923f1dbe553415783e7082a465420884e1038e36bc68c8ed11dae376c06995e3089a54d43768e030f0a069c66a8ed48043003c06681c303ca07a40ef89730c5a380c6ed8e1b1d363b7caa6810501c60a8420880b3089a3b5a00dc003001a3f8434b8013038a006c3138ea506da0c047d681e31f9e01547be401b8006003400c958900260934000800f00123b7c76c954d1db60f9c20a91950822116468c8ed11dae00fc514823d1605006600191110d7a3f6404a80130c5a18941f3846709ce57d42f3400d8006004c00780190222504c006862d138211b42358426801b000c088801900260934000800f0012006cacf800d037e11a42ac82071dbe3b6476a91290386386c15784531da2) (ReplayFast.packedGroup 3 0x60cf4001801300020e340f68699001e00247b586bd291e0154091800b04520f2c5018fd7000a40549628ed91da63b440038010800b000c0008699001608a47b58013291e048c35e81ed071a0f2c7eb8055140600140048329064a079c0ac80d729be39a400f400b8006000400580151e8a002408c8005071a07b40078017001a2754642808315ad005e0258000802b0054000401383560002006c82d2ade2dca002c003000207b45158009000a294c007956f14a90016001800900020e3450481ed1456008c007822f1b3e0bd44f68337023232a4948400180060014a098003000200140068013002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35551 : (runProg 6 (evenMask 217) (s35551,get4 s35551 0) p35551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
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
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h38 h48 h52 h63 h64 h76 h82 h84 h90 h93 h94 h102 h108 h115 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35551 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3858,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z790 76),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1827,(R (R (R (R Z5733 u38 38) u48 48) u102 102) u115 115),Z1827,Z1827⟩,⟨(R u126 Z2813 126),(R Z7322 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4206,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1097 u18 18),Z5239,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2073,(R (R Z5838 u48 48) u115 115),Z2073,Z2073⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7625 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4562 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5456 u38 38) u102 102),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2310,(R Z6814 u108 108),Z2310,Z2310⟩,⟨Z3378,(R (R Z7759 u28 28) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u93 Z631 93),Z4963,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1637,(R Z5643 u115 115),Z1637,Z1637⟩,⟨(R u57 Z2522 57),Z6964,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1866 u108 108),Z5755,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2854,(R Z7450 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R Z295 u102 102),Z4334,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1135 7),(R (R Z5259 u38 38) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z5869,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7691 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),Z4607,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1386,Z5485,Z1386,Z1386⟩,⟨(R Z2347 u125 125),(R Z6843 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3430,(R Z7791 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z675,Z4999,Z675,Z675⟩,⟨(R u65 Z1692 65),Z5669,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u82 Z2602 82),Z7016,(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4079 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,(R Z5159 u84 84),Z938,Z938⟩,⟨(R Z1922 u102 102),Z5776,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2909,(R Z7568 u28 28),Z2909,Z2909⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4471 u38 38) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R Z5280 u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,(R Z6729 u52 52),Z2180,Z2180⟩,⟨(R u126 Z3207 126),(R Z7721 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4684,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u93 Z1487 93),(R Z5593 u115 115),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2423 u48 48),Z6864,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3472,Z7824,Z3472,Z3472⟩⟩,⟨⟨(R Z704 u94 94),Z5023,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1753,(R Z5691 u48 48),Z1753,Z1753⟩,⟨(R Z2718 u84 84),(R Z7163 u108 108),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4131 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1047 u29 29),(R (R Z5184 u84 84) u115 115),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u71 Z2013 71),(R Z5800 u48 48),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2928,(R Z7594 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4527 u38 38) u48 48) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1205,Z5301,Z1205,Z1205⟩,⟨Z2233,Z6759,Z2233,Z2233⟩,⟨Z3324,(R Z7741 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z580 76),Z4925,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u93 Z1580 93),Z5615,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2488,Z6888,Z2488,Z2488⟩,Z3528⟩,⟨⟨(R u71 Z742 71),Z5051,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,(R (R Z5714 u38 38) u102 102),Z1791,Z1791⟩,⟨(R Z2766 u125 125),(R (R Z7253 u28 28) u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z797 76),(R (R Z5120 u48 48) u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1836,(R (R (R Z5738 u38 38) u102 102) u115 115),Z1836,Z1836⟩,⟨Z2826,(R Z7359 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4221,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1101 u18 18),Z5243,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R Z2077 u102 102),(R (R Z5843 u48 48) u115 115),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z3020 57),(R Z7633 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4570 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1362 u28 28),(R (R Z5461 u38 38) u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2320 u61 61),(R Z6819 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3385,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z638,Z4981,Z638,Z638⟩,⟨Z1649,(R (R Z5654 u38 38) u102 102),Z1649,Z1649⟩,⟨(R u121 Z2550 121),(R Z6982 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 (R u82 Z895 82) 90),(R (R (R Z5144 u38 38) u84 84) u102 102),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R Z1870 u108 108),(R Z5761 u48 48),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2874 u115 115),Z7461,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4350 u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5263 u38 38) u102 102) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),(R Z6493 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3102,(R (R Z7695 u28 28) u52 52),Z3102,Z3102⟩⟩,⟨⟨Z473,Z4627,Z473,Z473⟩,⟨(R Z1391 u89 89),(R Z5491 u48 48),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u62 Z2367 62),(R Z6847 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3446,(R Z7799 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z679,(R (R (R Z5005 u38 38) u48 48) u102 102),Z679,Z679⟩,⟨(R u65 Z1700 65),Z5674,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2634 u52 52),Z7100,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4086,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z5166 u84 84),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u7 Z1984 7),(R Z5781 u115 115),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2913,Z7582,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z329 71),Z4500,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1183,(R Z5287 u115 115),Z1183,Z1183⟩,⟨(R Z2187 u122 122),Z6740,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7728 u52 52) u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4904 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R Z5600 u38 38) u102 102),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2432,Z6868,Z2432,Z2432⟩,⟨Z3503,(R Z7830 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z713 7),(R Z5031 u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u102 102),Z5696,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2740 u61 61),(R Z7178 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4150 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1054 93),Z5210,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2021 71),Z5812,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2939 57),(R Z7603 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4532 u38 38) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1217,Z5308,Z1217,Z1217⟩,⟨(R Z2237 u108 108),Z6772,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3335,(R Z7745 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z589 76),Z4929,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u93 Z1590 93),Z5626,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2500,Z6892,Z2500,Z2500⟩,Z3545⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1802,(R (R Z5719 u38 38) u102 102),Z1802,Z1802⟩,⟨(R Z2771 u125 125),Z7258,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z801 76),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1850,(R (R (R Z5743 u38 38) u102 102) u115 115),Z1850,Z1850⟩,⟨Z2832,Z7416,Z2832,Z2832⟩⟩,⟨⟨Z247,Z4239,Z247,Z247⟩,⟨(R u82 Z1108 82),Z5250,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2081,(R Z5848 u48 48),Z2081,Z2081⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7645 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4579,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1366 u28 28),Z5471,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2330,Z6831,Z2330,Z2330⟩,⟨Z3412,(R (R Z7768 u28 28) u52 52),Z3412,Z3412⟩⟩,⟨⟨Z652,Z4985,Z652,Z652⟩,⟨(R Z1655 u94 94),(R (R (R Z5658 u38 38) u102 102) u115 115),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2581 u52 52),(R Z6993 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z5149 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1897,Z5765,Z1897,Z1897⟩,⟨Z2878,Z7473,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4426 u38 38) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),Z5268,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z6713,Z2136,Z2136⟩,⟨(R (R Z3121 u108 108) u122 122),Z7705,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4649 u48 48),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 Z1424 90),(R Z5500 u115 115),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2386 126),Z6856,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3452,(R Z7808 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z685,(R (R Z5009 u38 38) u102 102),Z685,Z685⟩,⟨Z1706,(R Z5680 u48 48),Z1706,Z1706⟩,⟨Z2703,(R Z7130 u28 28),Z2703,Z2703⟩,Z3716⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4099,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z976,(R Z5170 u84 84),Z976,Z976⟩,⟨(R u7 Z1992 7),Z5790,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2920,(R Z7586 u52 52),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4514 u38 38) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1193,(R Z5292 u48 48),Z1193,Z1193⟩,⟨Z2196,Z6745,Z2196,Z2196⟩,⟨(R u126 Z3302 126),(R Z7733 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z532,(R Z4913 u84 84),Z532,Z532⟩,⟨Z1553,(R (R Z5604 u38 38) u102 102),Z1553,Z1553⟩,⟨(R Z2448 u127 127),(R Z6876 u52 52),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3510,(R Z7843 u108 108),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z720 7),(R Z5036 u48 48),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1764 u102 102),Z5702,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2745 u61 61),(R Z7238 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3776⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4159 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1064 93),Z5216,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2030,(R Z5819 u48 48),Z2030,Z2030⟩,⟨(R u57 Z2946 57),Z7612,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4540 u38 38) u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1228,(R Z5436 u48 48),Z1228,Z1228⟩,⟨Z2241,(R Z6791 u52 52),Z2241,Z2241⟩,⟨Z3353,(R Z7749 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4933,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1608,Z5630,Z1608,Z1608⟩,⟨Z2504,Z6896,Z2504,Z2504⟩,Z3575⟩,⟨⟨Z761,(R (R Z5068 u84 84) u115 115),Z761,Z761⟩,⟨(R Z1816 u115 115),(R (R Z5723 u38 38) u102 102),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u62 Z2781 62),Z7273,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z808,(R Z5132 u84 84),Z808,Z808⟩,⟨Z1857,(R (R Z5748 u38 38) u102 102),Z1857,Z1857⟩,⟨Z2838,(R Z7442 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R Z271 u38 38),Z4322,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u82 Z1121 82),Z5254,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u57 Z2089 57),Z5860,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),Z7672,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z447,(R Z4595 u48 48),Z447,Z447⟩,⟨Z1375,(R Z5481 u48 48),Z1375,Z1375⟩,⟨(R Z2342 u125 125),(R Z6839 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3424,Z7779,Z3424,Z3424⟩⟩,⟨⟨Z663,Z4989,Z663,Z663⟩,⟨(R u1 Z1663 1),Z5664,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u82 Z2590 82),(R Z6998 u28 28),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3663⟩⟩,⟨⟨⟨Z35,Z4062,Z35,Z35⟩,⟨Z922,(R Z5154 u84 84),Z922,Z922⟩,⟨Z1914,(R Z5770 u48 48),Z1914,Z1914⟩,⟨(R Z2902 u64 64),(R Z7485 u108 108),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4435,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5273,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2159,Z6724,Z2159,Z2159⟩,⟨(R u62 Z3193 62),(R Z7714 u108 108),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4666 u48 48),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5588,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2401,Z6860,Z2401,Z2401⟩,⟨Z3458,Z7820,Z3458,Z3458⟩⟩,⟨⟨(R Z699 u94 94),Z5015,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1740,(R Z5687 u48 48),Z1740,Z1740⟩,⟨(R (R Z2714 u84 84) u115 115),Z7153,(R (R Z2714 u84 84) u115 115),(R (R Z2714 u84 84) u115 115)⟩,Z3733⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4110,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R Z5176 u48 48) u84 84),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1997 7),(R Z5796 u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2924,(R Z7590 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4523 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1199,(R Z5296 u48 48),Z1199,Z1199⟩,⟨Z2226,Z6751,Z2226,Z2226⟩,⟨(R u126 Z3306 126),(R (R Z7737 u28 28) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4918 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u63 Z1563 63),Z5609,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2452 u127 127),(R Z6881 u52 52),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3519,(R (R Z7851 u52 52) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z733 71),Z5043,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1787,(R (R (R Z5710 u38 38) u48 48) u102 102),Z1787,Z1787⟩,⟨Z2757,Z7247,Z2757,Z2757⟩,Z3783⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4178 u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1079,Z5235,Z1079,Z1079⟩,⟨(R Z2055 u48 48),Z5824,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2956 121),(R Z7616 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4546 u38 38) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1233 u84 84),Z5441,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2256,Z6810,Z2256,Z2256⟩,⟨Z3372,(R Z7753 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z621,(R (R Z4955 u38 38) u102 102),Z621,Z621⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5635 u48 48),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u57 Z2509 57),Z6900,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3614⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5095 u48 48) u84 84),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1820,(R (R Z5728 u38 38) u102 102),Z1820,Z1820⟩,⟨(R u126 Z2800 126),(R Z7283 u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z791 76),(R Z5117 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1829,(R (R (R Z5734 u38 38) u48 48) u102 102),Z1829,Z1829⟩,⟨(R u126 Z2816 126),(R Z7353 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4211 u38 38) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1098 u18 18),(R Z5240 u48 48),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2074,(R Z5839 u48 48),Z2074,Z2074⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7627 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4564 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R (R (R Z5457 u38 38) u48 48) u102 102),Z1341,Z1341⟩,⟨(R Z2316 u61 61),Z6815,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3380,(R (R Z7761 u28 28) u52 52),Z3380,Z3380⟩⟩,⟨⟨Z632,Z4964,Z632,Z632⟩,⟨Z1638,(R Z5644 u115 115),Z1638,Z1638⟩,⟨(R u121 Z2538 121),Z6968,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R (R (R (R Z5141 u38 38) u48 48) u84 84) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1867,Z5757,Z1867,Z1867⟩,⟨Z2855,(R (R Z7451 u28 28) u52 52),Z2855,Z2855⟩⟩,⟨⟨(R Z296 u102 102),(R Z4342 u48 48),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1137 7),(R (R Z5260 u38 38) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z6345,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7692 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4610,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1388 u89 89),Z5486,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2348,(R (R Z6844 u28 28) u108 108),Z2348,Z2348⟩,⟨Z3441,(R (R Z7792 u52 52) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z676,(R (R Z5002 u38 38) u102 102),Z676,Z676⟩,⟨(R u65 Z1694 65),Z5670,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u82 Z2605 82),(R (R Z7032 u52 52) u108 108),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4080 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,(R (R Z5160 u84 84) u115 115),Z940,Z940⟩,⟨Z1923,Z5777,Z1923,Z1923⟩,⟨Z2910,(R Z7576 u52 52),Z2910,Z2910⟩⟩,⟨⟨(R u71 Z326 71),(R Z4485 u48 48),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z5283,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6731,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7723 u108 108),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4698 u115 115),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5595,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2428,(R Z6865 u108 108),Z2428,Z2428⟩,⟨Z3475,(R Z7825 u52 52),Z3475,Z3475⟩⟩,⟨⟨Z705,(R Z5024 u115 115),Z705,Z705⟩,⟨Z1754,(R Z5693 u115 115),Z1754,Z1754⟩,⟨Z2719,(R Z7167 u108 108),Z2719,Z2719⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5187 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2016 71),(R Z5802 u115 115),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2929,(R (R Z7595 u28 28) u52 52),Z2929,Z2929⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4528 u38 38) u48 48) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1207,(R Z5303 u115 115),Z1207,Z1207⟩,⟨Z2234,(R Z6760 u108 108),Z2234,Z2234⟩,⟨Z3326,(R Z7742 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4926 u38 38) u102 102),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u93 Z1581 93),Z5617,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2489,Z6889,Z2489,Z2489⟩,Z3530⟩,⟨⟨(R u71 Z745 71),Z5054,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1792,(R (R Z5715 u38 38) u102 102),Z1792,Z1792⟩,⟨(R Z2767 u125 125),(R Z7254 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3863,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z798,(R Z5121 u84 84),Z798,Z798⟩,⟨Z1845,(R (R Z5739 u38 38) u102 102),Z1845,Z1845⟩,⟨(R u63 Z2827 63),(R (R Z7360 u28 28) u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4223,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1102 u18 18),Z5244,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R Z2078 u102 102),(R (R Z5844 u48 48) u115 115),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3021 57),Z7636,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4574,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R (R Z5462 u38 38) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2321 u61 61),Z6821,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3386,(R (R Z7765 u28 28) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u93 Z641 93),Z4982,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1650,(R (R Z5655 u38 38) u102 102),Z1650,Z1650⟩,⟨(R u121 Z2551 121),Z6987,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 (R u82 Z899 82) 90),(R (R (R Z5145 u38 38) u84 84) u102 102),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1871,Z5762,Z1871,Z1871⟩,⟨(R Z2875 u127 127),(R Z7466 u52 52),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4358,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R (R Z5264 u38 38) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z6529,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7696 u28 28),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z476 90),Z4628,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1393 u89 89),(R Z5492 u48 48),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u126 Z2377 126),Z6849,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3447,Z7800,Z3447,Z3447⟩⟩,⟨⟨Z680,(R (R Z5006 u38 38) u102 102),Z680,Z680⟩,⟨(R u65 Z1701 65),Z5676,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u52 52),(R Z7105 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3708⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4087,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z967 u84 84) u115 115),(R (R Z5167 u84 84) u115 115),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u7 Z1986 7),Z5783,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2914,Z7583,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z330 71),Z4501,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1187,Z5288,Z1187,Z1187⟩,⟨(R (R Z2188 u108 108) u122 122),Z6741,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7729 u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4908 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 Z1515 62),(R (R (R Z5601 u38 38) u48 48) u102 102),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2434,(R Z6870 u108 108),Z2434,Z2434⟩,⟨Z3505,Z7831,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z714 7),Z5032,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1761 u102 102),(R Z5698 u115 115),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2741 u61 61),Z7195,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4151 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,(R (R Z5211 u38 38) u102 102),Z1056,Z1056⟩,⟨(R u71 Z2022 71),Z5814,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2940 57),Z7605,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4535 u38 38) u102 102) u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1222,Z5310,Z1222,Z1222⟩,⟨(R Z2238 u108 108),Z6774,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3337,(R (R Z7746 u28 28) u52 52),Z3337,Z3337⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4930 u48 48),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u93 Z1591 93),(R Z5627 u115 115),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2501 u108 108),Z6893,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3546⟩,⟨⟨(R u71 Z751 71),(R Z5065 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1813,(R (R (R Z5720 u38 38) u102 102) u115 115),Z1813,Z1813⟩,⟨Z2772,(R Z7261 u108 108),Z2772,Z2772⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z802 76),(R Z5128 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1851,(R (R (R Z5744 u38 38) u102 102) u115 115),Z1851,Z1851⟩,⟨(R u63 Z2833 63),Z7418,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z268,Z4240,Z268,Z268⟩,⟨(R u82 Z1109 82),(R Z5251 u48 48),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z2082 u102 102),(R Z5850 u48 48),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7648 u28 28) u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4582,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,Z5473,Z1372,Z1372⟩,⟨Z2334,Z6832,Z2334,Z2334⟩,⟨Z3413,Z7769,Z3413,Z3413⟩⟩,⟨⟨Z653,(R Z4986 u115 115),Z653,Z653⟩,⟨(R Z1656 u94 94),(R (R Z5659 u38 38) u102 102),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z6994 u28 28),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3939,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u82 Z913 82) u84 84),(R (R Z5150 u48 48) u84 84),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1908,Z5766,Z1908,Z1908⟩,⟨Z2888,(R Z7479 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4427 u38 38) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z5269,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2147,Z6718,Z2147,Z2147⟩,⟨(R (R Z3123 u108 108) u122 122),Z7707,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4651 u48 48),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1426 76),(R Z5501 u115 115),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2390 126),Z6857,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3454,(R Z7810 u52 52),Z3454,Z3454⟩⟩,⟨⟨Z687,(R (R Z5010 u38 38) u102 102),Z687,Z687⟩,⟨Z1712,(R Z5682 u115 115),Z1712,Z1712⟩,⟨Z2704,(R (R Z7133 u28 28) u108 108),Z2704,Z2704⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4100,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z5172 u48 48) u84 84),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R Z5791 u115 115),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2921,Z7587,Z2921,Z2921⟩⟩,⟨⟨Z334,(R (R Z4515 u38 38) u102 102),Z334,Z334⟩,⟨Z1195,(R (R Z5293 u48 48) u115 115),Z1195,Z1195⟩,⟨Z2198,(R Z6746 u52 52),Z2198,Z2198⟩,⟨(R u126 Z3303 126),(R Z7734 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z535,(R (R Z4914 u48 48) u84 84),Z535,Z535⟩,⟨Z1558,(R (R Z5605 u38 38) u102 102),Z1558,Z1558⟩,⟨Z2449,(R Z6878 u108 108),Z2449,Z2449⟩,⟨Z3512,(R (R Z7844 u52 52) u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z722 7),(R Z5038 u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,Z5703,Z1765,Z1765⟩,⟨Z2746,Z7241,Z2746,Z2746⟩,Z3778⟩⟩,⟨⟨⟨Z164,(R (R Z4162 u48 48) u84 84),Z164,Z164⟩,⟨(R u93 Z1067 93),(R Z5217 u115 115),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5820 u48 48),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z2947 57),Z7613,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4542 u38 38) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1229 u84 84),Z5437,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2244,Z6806,Z2244,Z2244⟩,⟨Z3355,(R (R Z7750 u28 28) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4934,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1609,(R Z5632 u48 48),Z1609,Z1609⟩,⟨(R Z2505 u108 108),(R Z6897 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3610⟩,⟨⟨Z772,(R Z5071 u84 84),Z772,Z772⟩,⟨(R Z1817 u115 115),(R (R (R Z5725 u38 38) u48 48) u102 102),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u62 Z2783 62),(R Z7274 u108 108),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z5136 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1860,(R (R Z5750 u38 38) u102 102),Z1860,Z1860⟩,⟨(R u63 Z2842 63),(R Z7444 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z287,(R (R Z4326 u38 38) u102 102),Z287,Z287⟩,⟨(R Z1126 u94 94),Z5255,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2095 57),(R Z5863 u115 115),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3060 121),(R Z7688 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4596 u48 48),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1377,Z5482,Z1377,Z1377⟩,⟨(R Z2344 u125 125),(R Z6840 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3425,(R Z7780 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z667,(R (R Z4991 u38 38) u102 102),Z667,Z667⟩,⟨(R u1 Z1666 1),(R Z5665 u48 48),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u82 Z2593 82),(R (R Z6999 u28 28) u52 52),(R u82 Z2593 82),(R u82 Z2593 82)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4063,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R Z5155 u84 84),Z924,Z924⟩,⟨(R Z1919 u102 102),(R Z5771 u48 48),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7486 u52 52),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4443 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z5274,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2160,Z6726,Z2160,Z2160⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7715,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4668 u48 48),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u90 Z1433 90),Z5589,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 Z2413 63),(R Z6861 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3469,(R Z7821 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R Z701 u94 94),Z5017,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1741,(R (R Z5688 u48 48) u115 115),Z1741,Z1741⟩,⟨(R (R Z2715 u84 84) u115 115),(R Z7154 u108 108),(R (R Z2715 u84 84) u115 115),(R (R Z2715 u84 84) u115 115)⟩,Z3735⟩⟩,⟨⟨⟨Z88,Z4111,Z88,Z88⟩,⟨Z1023,(R Z5180 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2007 71),(R (R Z5797 u48 48) u115 115),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2925,(R Z7591 u28 28),Z2925,Z2925⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4524 u38 38) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1200,(R Z5298 u115 115),Z1200,Z1200⟩,⟨Z2228,Z6756,Z2228,Z2228⟩,⟨(R Z3315 u127 127),(R Z7738 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4919 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u63 Z1571 63),(R Z5610 u48 48),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2453 u127 127),Z6884,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3521,(R Z7852 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z736 71),Z5044,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,(R (R Z5711 u38 38) u102 102),Z1788,Z1788⟩,⟨Z2758,(R Z7248 u28 28),Z2758,Z2758⟩,Z3784⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4181 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1084,(R (R Z5236 u38 38) u102 102),Z1084,Z1084⟩,⟨Z2061,(R Z5829 u115 115),Z2061,Z2061⟩,⟨(R u121 Z2961 121),Z7617,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4547 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1234 u84 84),(R (R Z5443 u38 38) u102 102),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6811,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3373,(R Z7756 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z625 u29 29),Z4956,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5636 u48 48),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u57 Z2512 57),Z6926,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3615⟩,⟨⟨(R u76 Z785 76),(R Z5096 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1822,(R (R Z5729 u38 38) u102 102),Z1822,Z1822⟩,⟨(R u126 Z2803 126),(R (R Z7288 u52 52) u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z794,(R Z5118 u84 84),Z794,Z794⟩,⟨Z1831,(R (R (R Z5735 u38 38) u48 48) u102 102),Z1831,Z1831⟩,⟨(R Z2821 u102 102),(R Z7354 u28 28),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4212 u38 38) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1099 u18 18),Z5241,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2075,(R Z5840 u48 48),Z2075,Z2075⟩,⟨Z3018,(R (R Z7628 u52 52) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),Z4566,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,(R (R Z5458 u38 38) u102 102),Z1355,Z1355⟩,⟨(R Z2318 u61 61),(R Z6816 u52 52),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3382,(R Z7762 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u93 Z635 93),Z4979,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1639,Z5650,Z1639,Z1639⟩,⟨(R u121 Z2541 121),(R Z6969 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1868 u108 108),Z5758,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2872 u115 115) u127 127),(R Z7457 u108 108),(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4343 u48 48),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1139 7),(R (R (R Z5261 u38 38) u48 48) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),Z6405,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7693 u28 28) u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),Z4614,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1389 u89 89),(R Z5488 u48 48),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u62 Z2354 62),(R Z6845 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3443,Z7797,Z3443,Z3443⟩⟩,⟨⟨Z677,(R (R Z5003 u38 38) u102 102),Z677,Z677⟩,⟨(R u65 Z1695 65),Z5672,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u122 122),(R Z7036 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4082,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R Z5163 u84 84),Z943,Z943⟩,⟨Z1977,(R Z5779 u115 115),Z1977,Z1977⟩,⟨Z2911,(R Z7578 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z327 71),(R Z4486 u48 48),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1177,(R Z5285 u48 48),Z1177,Z1177⟩,⟨(R (R Z2185 u108 108) u122 122),Z6735,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u63 Z3231 63),(R Z7725 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z519,(R Z4702 u115 115),Z519,Z519⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5598 u38 38) u102 102),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2429,Z6866,Z2429,Z2429⟩,⟨Z3498,(R Z7827 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z707 7),Z5025,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,Z5694,Z1758,Z1758⟩,⟨Z2722,(R (R Z7168 u52 52) u108 108),Z2722,Z2722⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4146 u38 38) u84 84) u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1051 93),(R Z5190 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2018 71),(R Z5807 u115 115),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2930,(R Z7596 u28 28),Z2930,Z2930⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4530 u38 38) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,(R Z5304 u115 115),Z1210,Z1210⟩,⟨Z2235,Z6761,Z2235,Z2235⟩,⟨Z3328,(R Z7743 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z584 76),Z4927,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u93 Z1582 93),(R Z5618 u48 48),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2490,Z6890,Z2490,Z2490⟩,Z3531⟩,⟨⟨(R u71 Z746 71),(R Z5058 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1793,(R (R Z5717 u38 38) u102 102),Z1793,Z1793⟩,⟨(R Z2769 u125 125),(R (R Z7255 u28 28) u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z799,(R (R Z5122 u84 84) u115 115),Z799,Z799⟩,⟨Z1847,(R (R Z5740 u38 38) u102 102),Z1847,Z1847⟩,⟨Z2829,Z7377,Z2829,Z2829⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4227 u48 48),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u82 Z1103 82),Z5245,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z2079 u102 102),(R (R Z5845 u48 48) u115 115),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z3022 57),(R Z7641 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4575,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),Z5465,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2323,Z6822,Z2323,Z2323⟩,⟨Z3388,(R (R Z7766 u28 28) u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u93 Z644 93),Z4983,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1653 u94 94),(R (R (R Z5656 u38 38) u48 48) u102 102),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2556 u115 115),Z6989,(R Z2556 u115 115),(R Z2556 u115 115)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 (R u82 Z907 82) 90),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R Z1893 u38 38),(R Z5763 u115 115),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2876 u115 115) u127 127),Z7471,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4359,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R (R Z5265 u38 38) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R Z6565 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3119 u122 122),(R Z7701 u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4635,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 Z1421 90),Z5496,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2380 126),(R Z6852 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3449,(R Z7801 u52 52),Z3449,Z3449⟩⟩,⟨⟨Z682,(R (R (R Z5007 u38 38) u102 102) u115 115),Z682,Z682⟩,⟨(R u65 Z1703 65),Z5677,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2637 u52 52),Z7121,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4091,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z968 u84 84) u115 115),(R Z5168 u84 84),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u7 Z1987 7),Z5784,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2916,(R Z7584 u108 108),Z2916,Z2916⟩⟩,⟨⟨(R u71 Z331 71),Z4503,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1189,Z5289,Z1189,Z1189⟩,⟨Z2189,Z6743,Z2189,Z2189⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7730 u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z526 76),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 Z1516 62),(R (R Z5602 u38 38) u102 102),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2438,(R Z6874 u108 108),Z2438,Z2438⟩,⟨Z3506,(R Z7832 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z716 7),Z5033,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1762,(R Z5699 u115 115),Z1762,Z1762⟩,⟨(R Z2743 u61 61),Z7216,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3763⟩⟩,⟨⟨⟨Z141,(R Z4154 u84 84),Z141,Z141⟩,⟨(R u93 Z1058 93),Z5214,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2023 71),(R Z5817 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),(R Z7608 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4537 u38 38) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1223,(R (R Z5432 u38 38) u102 102),Z1223,Z1223⟩,⟨(R Z2239 u108 108),(R Z6775 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3351,(R Z7747 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4931,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R Z1604 u127 127),Z5628,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2502 u108 108),Z6894,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3547⟩,⟨⟨Z754,(R (R Z5066 u48 48) u84 84),Z754,Z754⟩,⟨(R Z1814 u115 115),(R (R Z5721 u38 38) u102 102),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u62 Z2774 62),Z7262,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z803 76),(R Z5129 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1854,(R (R (R Z5745 u38 38) u102 102) u115 115),Z1854,Z1854⟩,⟨(R u63 Z2834 63),(R Z7421 u52 52),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R Z269 u38 38),Z4243,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u82 Z1114 82),Z5252,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2083,Z5857,Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z7649 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z436 u89 89),Z4590,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1373,(R Z5474 u48 48),Z1373,Z1373⟩,⟨Z2336,(R Z6835 u108 108),Z2336,Z2336⟩,⟨Z3415,(R Z7774 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z654,Z4987,Z654,Z654⟩,⟨(R Z1658 u94 94),(R (R Z5660 u38 38) u102 102),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2584 u18 18) u52 52),(R Z6996 u28 28),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4050 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R Z5151 u84 84),Z917,Z917⟩,⟨Z1909,(R Z5768 u48 48),Z1909,Z1909⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7483 u108 108),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4431,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z5270 u48 48),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,(R Z6721 u28 28),Z2151,Z2151⟩,⟨(R u62 Z3191 62),(R Z7708 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4654 u48 48) u115 115),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1427,Z5506,Z1427,Z1427⟩,⟨(R u126 Z2393 126),Z6858,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3455,(R Z7812 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z689,Z5012,Z689,Z689⟩,⟨Z1726,Z5683,Z1726,Z1726⟩,⟨Z2706,Z7145,Z2706,Z2706⟩,Z3729⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4102 u115 115),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z5173 u48 48) u84 84) u115 115),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z5792,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2922,(R Z7588 u28 28),Z2922,Z2922⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4518 u38 38) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1197,(R Z5294 u48 48),Z1197,Z1197⟩,⟨Z2207,Z6747,Z2207,Z2207⟩,⟨(R u126 Z3304 126),(R Z7735 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z545,(R Z4915 u84 84),Z545,Z545⟩,⟨(R u63 Z1560 63),(R (R Z5606 u38 38) u102 102),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2450 u127 127),(R (R Z6879 u52 52) u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3515,(R Z7848 u52 52),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z723 7),(R Z5039 u48 48),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1773,Z5705,Z1773,Z1773⟩,⟨Z2748,(R Z7244 u108 108),Z2748,Z2748⟩,Z3780⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4163 u48 48) u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1072,Z5219,Z1072,Z1072⟩,⟨(R Z2053 u38 38),(R Z5821 u48 48),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7614 u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4543 u38 38) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1230 u84 84),(R Z5438 u115 115),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2245,Z6807,Z2245,Z2245⟩,⟨Z3357,(R Z7751 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z599,Z4935,Z599,Z599⟩,⟨Z1614,(R (R Z5633 u48 48) u115 115),Z1614,Z1614⟩,⟨(R Z2506 u108 108),Z6898,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3611⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5091 u38 38) u84 84) u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1818,(R (R Z5726 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u62 Z2787 62),Z7275,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1863,Z5753,Z1863,Z1863⟩,⟨(R u63 Z2843 63),(R Z7446 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z290,(R (R Z4327 u38 38) u102 102),Z290,Z290⟩,⟨Z1129,Z5256,Z1129,Z1129⟩,⟨(R u121 Z2112 121),(R Z5864 u115 115),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3069 u115 115) u127 127),(R Z7689 u28 28),(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨(R Z462 u12 12),Z4599,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1384,(R Z5483 u115 115),Z1384,Z1384⟩,⟨(R Z2345 u125 125),(R Z6841 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3427,Z7781,Z3427,Z3427⟩⟩,⟨⟨Z669,(R Z4995 u48 48),Z669,Z669⟩,⟨(R u1 Z1672 1),Z5666,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u82 Z2596 82),Z7009,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4071,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R Z5157 u84 84),Z926,Z926⟩,⟨(R Z1920 u102 102),(R Z5772 u48 48),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7488 u52 52),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4469 u38 38) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z5275,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2161,(R Z6727 u108 108),Z2161,Z2161⟩,⟨(R u126 Z3201 126),(R Z7716 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z493,Z4679,Z493,Z493⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5591 u48 48),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u63 Z2415 63),Z6862,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3470,Z7822,Z3470,Z3470⟩⟩,⟨⟨(R Z702 u94 94),Z5018,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1746,(R Z5689 u48 48),Z1746,Z1746⟩,⟨(R (R Z2716 u84 84) u115 115),Z7155,(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4114,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1044 u29 29),(R Z5181 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2010 71),(R Z5798 u48 48),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2926,(R Z7592 u28 28),Z2926,Z2926⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4525 u38 38) u48 48) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1201,Z5299,Z1201,Z1201⟩,⟨Z2230,Z6757,Z2230,Z2230⟩,⟨Z3318,(R (R Z7739 u28 28) u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z577 76),Z4922,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u63 Z1572 63),(R Z5612 u115 115),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2482,Z6885,Z2482,Z2482⟩,Z3524⟩,⟨⟨(R u71 Z739 71),(R Z5047 u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1789,(R (R (R Z5712 u38 38) u102 102) u115 115),Z1789,Z1789⟩,⟨Z2761,(R Z7249 u28 28),Z2761,Z2761⟩,Z3786⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4182 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1090,Z5237,Z1090,Z1090⟩,⟨Z2062,(R Z5830 u115 115),Z2062,Z2062⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7621 u52 52),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z386,Z4554,Z386,Z386⟩,⟨(R u57 Z1251 57),(R Z5447 u48 48),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6812,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3375,(R (R Z7757 u28 28) u52 52),Z3375,Z3375⟩⟩,⟨⟨Z626,Z4958,Z626,Z626⟩,⟨(R (R Z1631 u28 28) u64 64),Z5640,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2518 57),Z6960,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3616⟩,⟨⟨Z787,(R Z5100 u84 84),Z787,Z787⟩,⟨Z1823,(R (R Z5730 u38 38) u102 102),Z1823,Z1823⟩,⟨(R u126 Z2807 126),(R Z7290 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z795 76),(R Z5119 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1833,(R (R (R Z5736 u38 38) u48 48) u102 102),Z1833,Z1833⟩,⟨Z2825,(R (R Z7358 u28 28) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4219,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1100,(R Z5242 u115 115),Z1100,Z1100⟩,⟨Z2076,(R Z5841 u48 48),Z2076,Z2076⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7630 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z401 1),Z4568,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1358,(R (R Z5460 u38 38) u102 102),Z1358,Z1358⟩,⟨(R Z2319 u61 61),Z6817,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3384,(R (R Z7763 u28 28) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4980 u38 38) u102 102),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1640,(R (R Z5653 u38 38) u102 102),Z1640,Z1640⟩,⟨(R u121 Z2542 121),(R Z6980 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R (R (R (R Z5143 u38 38) u84 84) u102 102) u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1869 u108 108),Z5759,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2873 u115 115) u127 127),(R Z7459 u52 52),(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4347,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R (R Z5262 u38 38) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z6445,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7694 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4623 u48 48),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1390 u89 89),(R (R Z5489 u48 48) u115 115),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u62 Z2358 62),(R (R Z6846 u28 28) u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3445,Z7798,Z3445,Z3445⟩⟩,⟨⟨Z678,(R (R Z5004 u38 38) u102 102),Z678,Z678⟩,⟨(R u65 Z1698 65),(R Z5673 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R Z7097 u28 28),Z2632,Z2632⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4083,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),(R (R Z5165 u48 48) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5780 u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2912,Z7581,Z2912,Z2912⟩⟩,⟨⟨(R u71 Z328 71),(R Z4494 u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z5286,Z1182,Z1182⟩,⟨(R (R Z2186 u108 108) u122 122),Z6737,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7727 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z520 76),Z4722,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5599 u38 38) u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2431,(R Z6867 u52 52),Z2431,Z2431⟩,⟨Z3501,(R (R Z7828 u52 52) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),Z5030,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1759 u102 102),Z5695,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2735,(R Z7172 u52 52),Z2735,Z2735⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4147 u38 38) u84 84) u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,Z5209,Z1053,Z1053⟩,⟨(R u71 Z2019 71),(R Z5809 u115 115),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2936 57),(R Z7601 u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4531 u38 38) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1212,Z5307,Z1212,Z1212⟩,⟨(R Z2236 u108 108),(R Z6769 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3333,(R (R Z7744 u28 28) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z586 76),Z4928,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1585,(R Z5625 u48 48),Z1585,Z1585⟩,⟨Z2495,(R Z6891 u28 28),Z2495,Z2495⟩,Z3534⟩,⟨⟨(R u71 Z748 71),(R Z5060 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1796,(R (R (R Z5718 u38 38) u48 48) u102 102),Z1796,Z1796⟩,⟨(R Z2770 u125 125),(R Z7256 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z800,(R Z5125 u84 84),Z800,Z800⟩,⟨Z1848,(R (R Z5741 u38 38) u102 102),Z1848,Z1848⟩,⟨(R u63 Z2830 63),(R Z7413 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4231,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R (R Z5247 u38 38) u102 102),Z1105,Z1105⟩,⟨(R Z2080 u102 102),(R Z5847 u48 48),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7643 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4578,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R Z5466 u48 48),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2325,(R Z6825 u108 108),Z2325,Z2325⟩,⟨Z3390,(R Z7767 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z647,(R Z4984 u48 48),Z647,Z647⟩,⟨(R Z1654 u94 94),(R (R Z5657 u38 38) u102 102),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2560,(R Z6990 u52 52),Z2560,Z2560⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3903 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z5148 u84 84),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R Z1894 u38 38),Z5764,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2877 u115 115) u127 127),(R Z7472 u52 52),(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4422,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R (R Z5266 u38 38) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2131,Z6597,Z2131,Z2131⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7703 u52 52),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u76 Z479 76),Z4642,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5497,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u126 Z2384 126),(R Z6854 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3451,Z7802,Z3451,Z3451⟩⟩,⟨⟨Z683,(R (R Z5008 u38 38) u102 102),Z683,Z683⟩,⟨(R u65 Z1704 65),Z5678,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2638 u52 52),(R Z7126 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4095 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z969 u115 115),(R Z5169 u84 84),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u7 Z1990 7),Z5786,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2917,Z7585,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z332 71),Z4506,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1191,Z5290,Z1191,Z1191⟩,⟨Z2194,(R Z6744 u108 108),Z2194,Z2194⟩,⟨(R u126 Z3301 126),(R Z7732 u52 52),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4911 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1520 62),(R (R (R Z5603 u38 38) u102 102) u115 115),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2440,Z6875,Z2440,Z2440⟩,⟨Z3509,(R Z7842 u52 52),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z719 7),Z5034,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1763 u102 102),(R Z5700 u115 115),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2744 u61 61),(R Z7217 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3775⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4157 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1060 93),(R Z5215 u48 48),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2024,(R (R Z5818 u48 48) u115 115),Z2024,Z2024⟩,⟨(R u57 Z2945 57),(R Z7610 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4539 u38 38) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1224,Z5435,Z1224,Z1224⟩,⟨(R Z2240 u108 108),Z6786,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3352,(R Z7748 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4932 u115 115),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1606,Z5629,Z1606,Z1606⟩,⟨(R Z2503 u108 108),Z6895,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3572⟩,⟨⟨Z758,(R Z5067 u84 84),Z758,Z758⟩,⟨(R Z1815 u115 115),(R (R Z5722 u38 38) u102 102),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u62 Z2777 62),(R Z7268 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z804,(R (R Z5131 u48 48) u84 84),Z804,Z804⟩,⟨Z1856,(R (R Z5747 u38 38) u102 102),Z1856,Z1856⟩,⟨(R u63 Z2836 63),Z7437,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z270 u38 38),Z4318,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u82 Z1115 82),(R Z5253 u115 115),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u57 Z2086 57),Z5858,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),(R (R Z7650 u28 28) u52 52),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z440,(R Z4594 u48 48),Z440,Z440⟩,⟨Z1374,Z5475,Z1374,Z1374⟩,⟨Z2339,Z6838,Z2339,Z2339⟩,⟨Z3422,(R Z7778 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z657,Z4988,Z657,Z657⟩,⟨Z1659,(R (R Z5661 u38 38) u102 102),Z1659,Z1659⟩,⟨(R (R Z2586 u18 18) u52 52),(R (R Z6997 u28 28) u108 108),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4051 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z919,(R Z5153 u84 84),Z919,Z919⟩,⟨Z1911,(R (R Z5769 u48 48) u115 115),Z1911,Z1911⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z7484 u52 52) u108 108),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4434,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z5271,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2157,Z6723,Z2157,Z2157⟩,⟨(R u62 Z3192 62),Z7713,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4663 u48 48),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u76 Z1430 76),(R (R Z5587 u38 38) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2396 u102 102),(R Z6859 u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3456,(R (R Z7813 u52 52) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z693,(R Z5014 u48 48),Z693,Z693⟩,⟨(R Z1735 u38 38),Z5684,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2709,(R Z7148 u108 108),Z2709,Z2709⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4107,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5174 u48 48) u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z5794,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2923,(R Z7589 u28 28),Z2923,Z2923⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4519 u38 38) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1198,(R Z5295 u48 48),Z1198,Z1198⟩,⟨Z2213,Z6748,Z2213,Z2213⟩,⟨(R u126 Z3305 126),(R Z7736 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4917 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u63 Z1562 63),Z5608,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2451 u127 127),(R Z6880 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3517,(R (R Z7849 u52 52) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z725 7),(R Z5042 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1779,(R (R Z5709 u38 38) u102 102),Z1779,Z1779⟩,⟨Z2749,Z7245,Z2749,Z2749⟩,Z3782⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4167 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1076,Z5220,Z1076,Z1076⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z5823 u115 115),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u121 Z2955 121),Z7615,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4545 u38 38) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1231 u84 84),Z5440,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2250,(R Z6808 u28 28),Z2250,Z2250⟩,⟨Z3359,(R (R Z7752 u28 28) u52 52),Z3359,Z3359⟩⟩,⟨⟨(R Z620 u29 29),Z4953,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1620,(R Z5634 u48 48),Z1620,Z1620⟩,⟨Z2507,(R Z6899 u52 52),Z2507,Z2507⟩,Z3613⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5094 u84 84),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1819,(R (R (R Z5727 u38 38) u102 102) u115 115),Z1819,Z1819⟩,⟨(R u62 Z2790 62),(R Z7276 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R (R Z5139 u38 38) u84 84) u102 102),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1865 u108 108),(R Z5754 u48 48),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2848,(R (R Z7449 u28 28) u108 108),Z2848,Z2848⟩⟩,⟨⟨Z294,Z4330,Z294,Z294⟩,⟨(R u7 Z1132 7),(R (R Z5258 u38 38) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R Z5866 u115 115),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,(R Z7690 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4602 u115 115),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1385,Z5484,Z1385,Z1385⟩,⟨(R Z2346 u125 125),(R Z6842 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3428,(R Z7787 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z673,(R Z4997 u115 115),Z673,Z673⟩,⟨(R u65 Z1689 65),Z5668,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u82 Z2599 82),(R Z7012 u108 108),(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4076,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,(R (R Z5158 u48 48) u84 84),Z935,Z935⟩,⟨(R Z1921 u102 102),Z5775,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2905,Z7567,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4470 u38 38) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R Z5278 u48 48),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,Z6728,Z2171,Z2171⟩,⟨(R u126 Z3202 126),Z7717,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4681,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1439 76),Z5592,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 Z2417 63),Z6863,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3471,(R Z7823 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R Z703 u94 94),(R Z5022 u48 48),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1752,(R Z5690 u48 48),Z1752,Z1752⟩,⟨(R (R Z2717 u84 84) u115 115),(R Z7156 u52 52),(R (R Z2717 u84 84) u115 115),(R (R Z2717 u84 84) u115 115)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4130 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R (R Z5183 u84 84) u115 115),Z1046,Z1046⟩,⟨(R u71 Z2012 71),(R Z5799 u48 48),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2927,(R (R Z7593 u28 28) u108 108),Z2927,Z2927⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4526 u38 38) u48 48) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1202,Z5300,Z1202,Z1202⟩,⟨Z2232,Z6758,Z2232,Z2232⟩,⟨Z3319,(R Z7740 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z578 76),Z4924,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1574 u29 29),Z5614,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2484,Z6886,Z2484,Z2484⟩,Z3525⟩,⟨⟨(R u71 Z740 71),(R Z5048 u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1790,(R (R Z5713 u38 38) u102 102),Z1790,Z1790⟩,⟨Z2764,(R Z7250 u28 28),Z2764,Z2764⟩,Z3787⟩⟩,⟨⟨⟨Z194,Z4195,Z194,Z194⟩,⟨Z1092,Z5238,Z1092,Z1092⟩,⟨Z2064,Z5832,Z2064,Z2064⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7623 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,Z4558,Z387,Z387⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5454 u38 38) u102 102),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2295,Z6813,Z2295,Z2295⟩,⟨Z3376,(R Z7758 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u93 Z628 93),Z4960,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5641,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u57 Z2521 57),(R Z6961 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3617⟩,⟨⟨Z788,(R Z5115 u84 84),Z788,Z788⟩,⟨Z1825,(R (R (R Z5732 u38 38) u48 48) u102 102),Z1825,Z1825⟩,⟨(R u126 Z2809 126),Z7300,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35551 ok35551)
