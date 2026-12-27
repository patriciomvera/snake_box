import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s28029 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026906483658555399) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 8486484153190006341676) (lf 1351717) (lf 1351717)) (node (lf 14027448523) (lf 134703328591940) (lf 14027448523) (lf 14027448523)) (node (lf 1657386792662138960) (lf 118757994070048) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1269899) (lf 1008926169741606923) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 1035951066443415604) (lf 95119232770189) (lf 95119232770189)) (node (lf 50033349713947) (lf 7453232278088559411208) (lf 50033349713947) (lf 50033349713947)) (node (lf 69826438225983) (lf 122058139566174) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5570224147) (lf 1035947767908483096) (lf 5570224147) (lf 5570224147)) (node (lf 34638307680279) (lf 16643981398) (lf 34638307680279) (lf 34638307680279)) (node (lf 1859683) (lf 6272568601973985820684) (lf 1859683) (lf 1859683)) (lf 3162411)) (node (node (lf 2214830101) (lf 9371927859933582409756) (lf 2214830101) (lf 2214830101)) (node (lf 13624729795) (lf 9371981937213971415130) (lf 13624729795) (lf 13624729795)) (node (lf 58830516477995) (lf 1071938082557460500) (lf 58830516477995) (lf 58830516477995)) (lf 3309935))) (node (node (node (lf 1335431) (lf 425991) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 9150638997438796218412) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131956429430990) (lf 630578721601978376) (lf 131956429430990) (lf 131956429430990)) (node (lf 1666396739890462770) (lf 101166210678822) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 385041) (lf 1144050653250650123) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 1144046255204073524) (lf 3154468903) (lf 3154468903)) (node (lf 14832853205) (lf 118759604944904) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 999917877686157380) (lf 3318163) (lf 3318163))) (node (node (lf 83417800140907063963435012) (lf 8412490002516081475612) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515703) (lf 128658162139236) (lf 1515703) (lf 1515703)) (node (lf 1876069) (lf 891789699013197836) (lf 1876069) (lf 1876069)) (lf 3277119)) (node (node (lf 2214846491) (lf 954857684640104492) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276495052932) (lf 1103496267042521096) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1071985919098699946) (lf 118759605059606) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3473785))) (node (node (node (lf 4630618117) (lf 12214255623) (lf 4630618117) (lf 4630618117)) (node (lf 12416491657) (lf 704564) (lf 12416491657) (lf 12416491657)) (node (lf 14698569923) (lf 7231799291609604079624) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 999892582744703018) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433759) (lf 1116987273641295896) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 1080963973643943990) (lf 1450033) (lf 1450033)) (node (lf 140202833862875) (lf 972886380290555912) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162383) (lf 999917878491463760) (lf 3162383) (lf 3162383))) (node (node (lf 84023517438318590189256710) (lf 100066027552796) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823216672815) (lf 1080980466318360660) (lf 69823216672815) (lf 69823216672815)) (node (lf 61029942616103) (lf 6272631656766815633428) (lf 61029942616103) (lf 61029942616103)) (lf 3391829)) (node (node (lf 14966579355) (lf 8633895976193365557292) (lf 14966579355) (lf 14966579355)) (node (lf 4765294601) (lf 134700107366420) (lf 4765294601) (lf 4765294601)) (node (lf 69826438324327) (lf 118757322981398) (lf 69826438324327) (lf 69826438324327)) (lf 85771235328024))) (node (node (node (lf 319495) (lf 16643981323) (lf 319495) (lf 319495)) (node (lf 11745452195) (lf 1117009263874179124) (lf 11745452195) (lf 11745452195)) (node (lf 9003002018649834291348) (lf 7453205256490795139080) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144050661371723958) (lf 999906881764573252) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10805715085) (lf 15301640216) (lf 10805715085) (lf 10805715085)) (node (lf 1974449) (lf 9150666024534118629430) (lf 1974449) (lf 1974449)) (node (lf 193520556703776) (lf 6051198665889813790732) (lf 193520556703776) (lf 193520556703776)) (lf 3195163)) (node (node (lf 85232590831888008332066826) (lf 8043735265026314502172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819308721) (lf 1026940568519524438) (lf 12819308721) (lf 12819308721)) (node (lf 1108016365720617126) (lf 7453340371076686266388) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375461)) (node (node (lf 15100813469) (lf 8265096202707324796972) (lf 15100813469) (lf 15100813469)) (node (lf 981897982089117834) (lf 1103489671985922086) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407411994799) (lf 891813892027105312) (lf 131407411994799) (lf 131407411994799)) (lf 126453166161944)))) (node (node (node (node (lf 155659) (lf 1116978478823964700) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 9371927868729675431980) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893198023) (lf 1103512763877933126) (lf 13893198023) (lf 13893198023)) (node (lf 132507192107185) (lf 7674737337554715590692) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 80999653353768227677749252) (lf 1035951068658057312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 1144037459110920244) (lf 130304007577741) (lf 130304007577741)) (node (lf 1558295504352788506) (lf 6494019600652427411464) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 140204310388959) (lf 882809987549134910) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10403111059) (lf 1144037459110920216) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 126458467762266) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6778806307) (lf 7305604284502109274124) (lf 6778806307) (lf 6778806307)) (lf 3178801)) (node (node (lf 86322065875085) (lf 8855446047466539712540) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 8855473108646722584676) (lf 15235375299) (lf 15235375299)) (node (lf 1630361895557480490) (lf 7674566193072293806102) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3441009))) (node (node (node (lf 1597579) (lf 116557561364532) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 9372062976718496792620) (lf 15503581351) (lf 15503581351)) (node (lf 1080987069898670224) (lf 7231790284410349322248) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007219) (lf 7453376409769309945894) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723245044590002182) (lf 10469212184) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 123157516910646) (lf 7449468967) (lf 7449468967)) (node (lf 14832803997) (lf 7231979435594699227144) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 972888583474593862) (lf 3514795) (lf 3514795))) (node (node (lf 85771907383428) (lf 9150359765465805717532) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819259563) (lf 128658296356966) (lf 12819259563) (lf 12819259563)) (node (lf 1603336999258325028) (lf 828744804740546580) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162439)) (node (node (lf 2080595991) (lf 1035922479140732972) (lf 2080595991) (lf 2080595991)) (node (lf 5839052867) (lf 1103472078054785036) (lf 5839052867) (lf 5839052867)) (node (lf 16175177957) (lf 7305793441184017317910) (lf 16175177957) (lf 16175177957)) (lf 3219847))) (node (node (node (lf 10000343173) (lf 14228185172) (lf 10000343173) (lf 10000343173)) (node (lf 101166211170440) (lf 15435874356) (lf 101166211170440) (lf 101166211170440)) (node (lf 186922681647124) (lf 972859992011096072) (lf 186922681647124) (lf 186922681647124)) (node (lf 8523800679) (lf 882802290967740464) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187857) (lf 123151745187864) (lf 1187857) (lf 1187857)) (node (lf 1369155862660497424) (lf 9371927874227233570870) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 140202699612367) (lf 8191264170624869285896) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293455) (lf 130856380121192) (lf 3293455) (lf 3293455))) (node (node (lf 100065692762246) (lf 9150404801462079504412) (lf 100065692762246) (lf 100065692762246)) (node (lf 11732696719070564040734) (lf 8855419056655101018196) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 65427854647335) (lf 747678908983590932) (lf 65427854647335) (lf 65427854647335)) (lf 3408215)) (node (node (lf 1318945) (lf 116559775957036) (lf 1318945) (lf 1318945)) (node (lf 7047094341) (lf 134700241584150) (lf 7047094341) (lf 7047094341)) (node (lf 110621361578709332299202606) (lf 882806692369694746) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 196615))) (node (node (node (lf 1368199) (lf 17046790270) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 125351037157428) (lf 1417261) (lf 1417261)) (node (lf 12618104422856248672278) (lf 720650714149552136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 25233924214) (lf 936857586492899398) (lf 25233924214) (lf 25233924214))) (node (node (lf 11879456905) (lf 16643981336) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 123159530176596) (lf 3691421747) (lf 3691421747)) (node (lf 123710025179345) (lf 828743704692031500) (lf 123710025179345) (lf 123710025179345)) (lf 3326235)) (node (node (lf 120407194837147) (lf 9150539909450900865052) (lf 120407194837147) (lf 120407194837147)) (node (lf 12752191664) (lf 1117015860944044118) (lf 12752191664) (lf 12752191664)) (node (lf 7047274597) (lf 7453376399873705295892) (lf 7047274597) (lf 7047274597)) (lf 3506533)) (node (node (lf 2617548835) (lf 8855392013067104190508) (lf 2617548835) (lf 2617548835)) (node (lf 8634058124478159274122) (lf 1103478677137915946) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773452463) (lf 7305766425083811184672) (lf 140203773452463) (lf 140203773452463)) (lf 139647037456408)))) (node (node (node (node (lf 548899) (lf 954857684640038919) (lf 548899) (lf 548899)) (node (lf 15369347237) (lf 9150593961442522431532) (lf 15369347237) (lf 15369347237)) (node (lf 16040714439) (lf 5460866824533992112136) (lf 16040714439) (lf 16040714439)) (node (lf 132507124990128) (lf 828759099599880230) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 95117487743109) (lf 1144037459110920203) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907596) (lf 1117018059967332404) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610245066907) (lf 8191120055436793167880) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204243271902) (lf 7674737355146901635140) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14161240211) (lf 1080990361923141656) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 139652607492186) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772459235) (lf 7453205258689818394636) (lf 15772459235) (lf 15772459235)) (lf 3309873)) (node (node (lf 121506840682637) (lf 8855464061865049227292) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042021443) (lf 9372063010803357253738) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407411962059) (lf 6493992586751244533782) (lf 131407411962059) (lf 131407411962059)) (lf 3391859))) (node (node (node (lf 7158066364012550996100) (lf 125351036878855) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637157) (lf 981884780365135924) (lf 11879637157) (lf 11879637157)) (node (lf 6107603027) (lf 972858892499451912) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 909818391173873702) (lf 1859795) (lf 1859795))) (node (node (lf 1433745) (lf 1116978477548142616) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 131953610063926) (lf 12819243183) (lf 12819243183)) (node (lf 69825498701915) (lf 7305793433487435923464) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 8191291226307494019142) (lf 3211529) (lf 3211529))) (node (node (lf 116558702747780) (lf 85767678754844) (lf 116558702747780) (lf 116558702747780)) (node (lf 12752142506) (lf 131957099724906) (lf 12752142506) (lf 12752142506)) (node (lf 130307497435301) (lf 972859992816402452) (lf 130307497435301) (lf 130307497435301)) (lf 3293511)) (node (node (lf 6375596055) (lf 1144008871808237612) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 134702523580428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 7453376400973216923670) (lf 1957999) (lf 1957999)) (lf 3408255))) (node (node (node (lf 11074117765) (lf 15301640199) (lf 11074117765) (lf 11074117765)) (node (lf 58826892337187) (lf 17046683700) (lf 58826892337187) (lf 58826892337187)) (node (lf 121510599237829) (lf 6272586614173472079880) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798647) (lf 8191291214212866113584) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957261) (lf 131948911951896) (lf 5435957261) (lf 5435957261)) (node (lf 16174686383) (lf 8486529194683838267446) (lf 16174686383) (lf 16174686383)) (node (lf 1144037465621479582) (lf 936823496263729160) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3162391)) (node (node (lf 13745439023113) (lf 123155772080156) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564831) (lf 9371954912317672259668) (lf 1564831) (lf 1564831)) (node (lf 131407143526567) (lf 855785094202769428) (lf 131407143526567) (lf 131407143526567)) (lf 3440987)) (node (node (lf 87046200935750735069642768) (lf 125355869110316) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1663051) (lf 1103475378200330276) (lf 1663051) (lf 1663051)) (node (lf 132507192090799) (lf 7674737332057157451802) (lf 132507192090799) (lf 132507192090799)) (lf 116557561364504))) (node (node (node (lf 9739988966106397196292) (lf 123151745466379) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3020251173) (lf 139646433148980) (lf 3020251173) (lf 3020251173)) (node (lf 15034163412) (lf 828752500516749320) (lf 15034163412) (lf 15034163412)) (node (lf 136905708437688) (lf 1071965575314260038) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14027202705) (lf 1080980466318344216) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 136353669906516) (lf 12282388627) (lf 12282388627)) (node (lf 123709890961569) (lf 7453151215494289850380) (lf 123709890961569) (lf 123709890961569)) (lf 3277089)) (node (node (lf 14698143899) (lf 1026906483659030556) (lf 14698143899) (lf 14698143899)) (node (lf 1597507) (lf 1117021358502264918) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 891794097059708948) (lf 66528037642341) (lf 66528037642341)) (lf 3178857)) (node (node (lf 11476967587) (lf 1008900880974135340) (lf 11476967587) (lf 11476967587)) (node (lf 6376005711) (lf 134703329247300) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762365821102) (lf 882793494874718240) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 10469212167)))) (node (node (node (node (lf 1204357) (lf 1080958477897957420) (lf 1204357) (lf 1204357)) (node (lf 30239724199971) (lf 9150611975841031946284) (lf 30239724199971) (lf 30239724199971)) (node (lf 7583965263) (lf 6493884492663606050824) (lf 7583965263) (lf 7583965263)) (node (lf 974947) (lf 909828290939273254) (lf 974947) (lf 974947))) (node (node (lf 702640716170477700) (lf 1080990363735162982) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719403) (lf 1080992560946430004) (lf 3288719403) (lf 3288719403)) (node (lf 999920078253801626) (lf 882806691161735176) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195139) (lf 909834883848290372) (lf 3195139) (lf 3195139))) (node (node (lf 29139004497941) (lf 94568469331996) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 131956428636256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504007363) (lf 7305793435686459179020) (lf 15504007363) (lf 15504007363)) (lf 3424567)) (node (node (lf 990879889489084556) (lf 9150638988642703196188) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377182341) (lf 1103469878763061256) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071986469458690250) (lf 6494019608349008805910) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3375481))) (node (node (node (lf 2483101701) (lf 131950724382772) (lf 2483101701) (lf 2483101701)) (node (lf 11879637129) (lf 1080963973643681844) (lf 11879637129) (lf 11879637129)) (node (lf 6107586579) (lf 5682272789415183171592) (lf 6107586579) (lf 6107586579)) (node (lf 2040053) (lf 891813892698193962) (lf 2040053) (lf 2040053))) (node (node (lf 1695883) (lf 954857684640038936) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 981884780365398070) (lf 16040452267) (lf 16040452267)) (node (lf 69825364451415) (lf 8191237149027105013768) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178765) (lf 999907975907491910) (lf 3178765) (lf 3178765))) (node (node (lf 47830836387863) (lf 1053928081825628188) (lf 47830836387863) (lf 47830836387863)) (node (lf 434221) (lf 139654083887216) (lf 434221) (lf 434221)) (node (lf 9003074083391570215076) (lf 7305631310497920057364) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244363)) (node (node (lf 12819112095) (lf 8043600165833586163756) (lf 12819112095) (lf 12819112095)) (node (lf 126457663250566) (lf 134699570495500) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129856929839) (lf 891795196571336726) (lf 62129856929839) (lf 62129856929839)) (lf 9059893259))) (node (node (node (lf 13221798021) (lf 15435874311) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 1026937269984591924) (lf 11745468587) (lf 11745468587)) (node (lf 9003002018649834406084) (lf 6125039683181291503624) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130743) (lf 891820490707484740) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288604689) (lf 954863182198259736) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 8855473083357955145782) (lf 11879686289) (lf 11879686289)) (node (lf 1843297) (lf 1071931485487693832) (lf 1843297) (lf 1843297)) (lf 3293463)) (node (node (lf 1261025489527685128) (lf 131951865233436) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 17114325151) (lf 9371972926716181774420) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365720846534) (lf 118759605043220) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408225)) (node (node (lf 123705863954589) (lf 136350985551916) (lf 123705863954589) (lf 123705863954589)) (node (lf 120410416439491) (lf 134704671260708) (lf 120410416439491) (lf 120410416439491)) (node (lf 140203907735759) (lf 747685506053357600) (lf 140203907735759) (lf 140203907735759)) (lf 123154362794008))) (node (node (node (lf 221195) (lf 131950455947350) (lf 221195) (lf 221195)) (node (lf 3288702989) (lf 1080983764853276724) (lf 3288702989) (lf 3288702989)) (node (lf 136354476007636) (lf 6272640657369000624136) (lf 136354476007636) (lf 136354476007636)) (node (lf 2007261) (lf 999913478834339920) (lf 2007261) (lf 2007261))) (node (node (lf 1812111379) (lf 123151745466392) (lf 1812111379) (lf 1812111379)) (node (lf 3557072917) (lf 15301640278) (lf 3557072917) (lf 3557072917)) (node (lf 1013431976714764448) (lf 666609717644263436) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227943)) (node (node (lf 18143888236565) (lf 8486484144393913319452) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 9150593986731289870426) (lf 13356277955) (lf 13356277955)) (node (lf 13282196226605860044900) (lf 972891878654083092) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3391851)) (node (node (lf 12013854883) (lf 1116987273641639980) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 16443179112) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913489) (lf 8191246169420499304480) (lf 62129856913489) (lf 62129856913489)) (lf 954848892238331932))))) (node (node (node (node (node (lf 155653) (lf 1026906483658555403) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 8634058105779951190060) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027448519) (lf 1103496271203270726) (lf 14027448519) (lf 14027448519)) (node (lf 1657386792662138928) (lf 999887085186564128) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1400971) (lf 1117012562409111563) (lf 1400971) (lf 1400971)) (node (lf 130303739125925) (lf 1053965465221333044) (lf 130303739125925) (lf 130303739125925)) (node (lf 1558297154224275530) (lf 7674593206973476683784) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1720444884563640414) (lf 1071978769453793374) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10134659219) (lf 1053962166686400536) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 17046683734) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913040483) (lf 6493929530858903093260) (lf 6913040483) (lf 6913040483)) (lf 3195179)) (node (node (lf 88521223397525) (lf 8412724189696705167388) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 9372026973210245202010) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098570) (lf 828750302432985110) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3342703))) (node (node (node (lf 1597575) (lf 425995) (lf 1597575) (lf 1597575)) (node (lf 10847144912193109417990) (lf 9371999926323713490988) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 123159329751184) (lf 5534689829625983565832) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023669) (lf 1071957877524906022) (lf 2023669) (lf 2023669))) (node (node (lf 647185) (lf 774704900767711256) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 1144050653250650164) (lf 4228243499) (lf 4228243499)) (node (lf 14832853149) (lf 999900281473581064) (lf 14832853149) (lf 14832853149)) (node (lf 3326211) (lf 118760409989188) (lf 3326211) (lf 3326211))) (node (node (lf 83418980732527781374738436) (lf 8486276978811053899804) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622839) (lf 131956697071716) (lf 16711622839) (lf 16711622839)) (node (lf 57731139018789) (lf 909804097522712588) (lf 57731139018789) (lf 57731139018789)) (lf 3309887)) (node (node (lf 2214846487) (lf 94563771777068) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276495052932) (lf 134704671031304) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175177963) (lf 999900282413105174) (lf 16175177963) (lf 16175177963)) (lf 3506553))) (node (node (node (lf 2483200005) (lf 1008906378532012043) (lf 2483200005) (lf 2483200005)) (node (lf 12416589961) (lf 14630469684) (lf 12416589961) (lf 12416589961)) (node (lf 14698569875) (lf 7305586267904576503816) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 891813893100847152) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695903) (lf 1144008871808172056) (lf 1695903) (lf 1695903)) (node (lf 62125695672337) (lf 1116992771199778870) (lf 62125695672337) (lf 62125695672337)) (node (lf 123710025195679) (lf 8191246156226359771144) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211535) (lf 118761215295568) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279781031942) (lf 7822239228152575868956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823216672799) (lf 1117009263874195540) (lf 69823216672799) (lf 69823216672799)) (node (lf 57731273252903) (lf 6493992585651732906004) (lf 57731273252903) (lf 57731273252903)) (lf 3424597)) (node (node (lf 12819095703) (lf 8855256905078282829868) (lf 12819095703) (lf 12819095703)) (node (lf 7047094343) (lf 1103478675795738646) (lf 7047094343) (lf 7047094343)) (node (lf 69826438324303) (lf 999881587628425238) (lf 69826438324303) (lf 69826438324303)) (lf 94567328481304))) (node (node (node (lf 581639) (lf 16644137080) (lf 581639) (lf 581639)) (node (lf 15772016811) (lf 1144030862041055284) (lf 15772016811) (lf 15772016811)) (node (lf 52232641372183) (lf 7674566185375712411656) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 107764488405060) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 15435874328) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 9372026953419035902006) (lf 16174686353) (lf 16174686353)) (node (lf 123710025212121) (lf 6124985642184786214924) (lf 123710025212121) (lf 123710025212121)) (lf 3244315)) (node (node (lf 10404368998033204142090) (lf 8412670146501176623132) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819308705) (lf 1117012562409111638) (lf 12819308705) (lf 12819308705)) (node (lf 9076870067985174806694) (lf 972881983049285652) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391845)) (node (node (lf 15100813457) (lf 8412670155297269645356) (lf 15100813457) (lf 15100813457)) (node (lf 1053955576127045770) (lf 1103490771497566246) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140203773485263) (lf 936849888300892192) (lf 140203773485263) (lf 140203773485263)) (lf 131950455947288)))) (node (node (node (node (lf 286731) (lf 94567328546860) (lf 286731) (lf 286731)) (node (lf 11611185315) (lf 8412724198492798189612) (lf 11611185315) (lf 11611185315)) (node (lf 14966972619) (lf 134704671621200) (lf 14966972619) (lf 14966972619)) (node (lf 132507191877809) (lf 891802893152731172) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9887580933094851559428) (lf 1080987064931844192) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130303739076749) (lf 1035953265466703924) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610379350219) (lf 828755799051681800) (lf 122610379350219) (lf 122610379350219)) (node (lf 140204310388927) (lf 7674737351848366751806) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013723795) (lf 1080989262411497496) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 128657491050586) (lf 101717107957911) (lf 101717107957911)) (node (lf 7181492323) (lf 7453178237092054122508) (lf 7181492323) (lf 7181492323)) (lf 3211569)) (node (node (lf 121506572230797) (lf 9150593952646429409308) (lf 121506572230797) (lf 121506572230797)) (node (lf 8338874188302428700867) (lf 9150621013826612281444) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407546245291) (lf 972865490508840982) (lf 131407546245291) (lf 131407546245291)) (lf 3457393))) (node (node (node (lf 1335443) (lf 5771788299) (lf 1335443) (lf 1335443)) (node (lf 15503646887) (lf 12214255668) (lf 15503646887) (lf 15503646887)) (node (lf 131956429430928) (lf 7305577260705321746440) (lf 131956429430928) (lf 131956429430928)) (node (lf 2023651) (lf 7674737338654227218470) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 1026906483658555416) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 125356540198966) (lf 7449600047) (lf 7449600047)) (node (lf 1008927827197329564) (lf 7305766411889671651336) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3547567) (lf 909835983359918150) (lf 3547567) (lf 3547567))) (node (node (lf 954848892909928580) (lf 819740897712701468) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819259547) (lf 131956831289446) (lf 12819259547) (lf 12819259547)) (node (lf 1603338648727093284) (lf 7231799298206673846292) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3211591)) (node (node (lf 4228112411) (lf 1053936877918650412) (lf 4228112411) (lf 4228112411)) (node (lf 5839118407) (lf 1103473177566429196) (lf 5839118407) (lf 5839118407)) (node (lf 16175177901) (lf 7674728322658879438870) (lf 16175177901) (lf 16175177901)) (lf 3416479))) (node (node (node (lf 11074084997) (lf 704523) (lf 11074084997) (lf 11074084997)) (node (lf 101166882275464) (lf 15704342580) (lf 101166882275464) (lf 101166882275464)) (node (lf 186922681532436) (lf 8191029983444245594120) (lf 186922681532436) (lf 186922681532436)) (node (lf 8523800663) (lf 7674737344151785357360) (lf 8523800663) (lf 8523800663))) (node (node (lf 1140957193) (lf 125351036878872) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 8412724203990356328502) (lf 11879702701) (lf 11879702701)) (node (lf 140202699612319) (lf 909801898499457032) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326223) (lf 1071978764487688286) (lf 3326223) (lf 3326223))) (node (node (lf 100066162565254) (lf 9371765730346996776988) (lf 100066162565254) (lf 100066162565254)) (node (lf 11732696719070564040734) (lf 9150566961834990714964) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 108203214782563847118798918) (lf 6494019607249497178132) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424599)) (node (node (lf 18143888220177) (lf 11543429164) (lf 18143888220177) (lf 18143888220177)) (node (lf 5436383241) (lf 1103489671583268896) (lf 5436383241) (lf 5436383241)) (node (lf 132507192090855) (lf 891813891624452122) (lf 132507192090855) (lf 132507192090855)) (lf 1105944))) (node (node (node (lf 1630343) (lf 116554004594699) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 128649974693940) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104419007622332438) (lf 8781370829800298774536) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 25233924200) (lf 118760544862278) (lf 25233924200) (lf 25233924200))) (node (node (lf 14026940553) (lf 17046683672) (lf 14026940553) (lf 14026940553)) (node (lf 3691405347) (lf 126458065109076) (lf 3691405347) (lf 3691405347)) (node (lf 123710025179297) (lf 7010429357724455305228) (lf 123710025179297) (lf 123710025179297)) (lf 3178785)) (node (node (lf 10537361555) (lf 9371900838335818137628) (lf 10537361555) (lf 10537361555)) (node (lf 12752191648) (lf 1080989262411497558) (lf 12752191648) (lf 12752191648)) (node (lf 66528037642343) (lf 7674737328758622568468) (lf 66528037642343) (lf 66528037642343)) (lf 3408231)) (node (node (lf 2885984291) (lf 9150539918246993887276) (lf 2885984291) (lf 2885984291)) (node (lf 1695823) (lf 134704671309866) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017742) (lf 855771897110446112) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 774704907143184412)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857684640038923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 9371954890327439704108) (lf 15369281669) (lf 15369281669)) (node (lf 16040845519) (lf 5534653800828964536328) (lf 16040845519) (lf 16040845519)) (node (lf 1085498367919390896) (lf 855785095410728998) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 95118293082253) (lf 1080989264223535204) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 1144039658134208564) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610245001371) (lf 765686710423339016) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204243271870) (lf 972886384317087812) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 7748434236364146507923) (lf 1144042956669141016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 125359358771296) (lf 135802102669463) (lf 135802102669463)) (node (lf 15369789635) (lf 8191075021639542636556) (lf 15369789635) (lf 15369789635)) (lf 3391797)) (node (node (lf 121506572181645) (lf 9371972895929856196636) (lf 121506572181645) (lf 121506572181645)) (node (lf 6778691653) (lf 1103458883646619656) (lf 6778691653) (lf 6778691653)) (node (lf 131407411962027) (lf 738672809240461334) (lf 131407411962027) (lf 131407411962027)) (lf 3424627))) (node (node (node (lf 1089541) (lf 125351036878859) (lf 1089541) (lf 1089541)) (node (lf 12416508069) (lf 1008906378532012084) (lf 12416508069) (lf 12416508069)) (node (lf 5704933395) (lf 8191020976244990836744) (lf 5704933395) (lf 5704933395)) (node (lf 1859763) (lf 8781559997477323096102) (lf 1859763) (lf 1859763))) (node (node (lf 1695889) (lf 1144000075715018776) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 139650191573046) (lf 16040468655) (lf 16040468655)) (node (lf 69825498701911) (lf 7453367386077380771848) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227913) (lf 936857581124190278) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 981870486713958428) (lf 1237015) (lf 1237015)) (node (lf 12752142490) (lf 136355146301546) (lf 12752142490) (lf 12752142490)) (node (lf 1099008066820260036) (lf 675621314945531924) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3342663)) (node (node (lf 6375858207) (lf 100067101294636) (lf 6375858207) (lf 6375858207)) (node (lf 113263053914246) (lf 1103489670241091596) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129856929895) (lf 7674737329858134196246) (lf 62129856929895) (lf 62129856929895)) (lf 3441023))) (node (node (node (lf 13221601413) (lf 15301927012) (lf 13221601413) (lf 13221601413)) (node (lf 10994466657705893576714) (lf 116554004594740) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510599237781) (lf 828747002958528520) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 999917876343980080) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731785) (lf 136347495333912) (lf 2214731785) (lf 2214731785)) (node (lf 16174686383) (lf 8855464076158700388406) (lf 16174686383) (lf 16174686383)) (node (lf 9371954918371161129118) (lf 999917873659625480) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211543)) (node (node (lf 18143619768329) (lf 125354795368476) (lf 18143619768329) (lf 18143619768329)) (node (lf 2089151) (lf 8486529211176512684116) (lf 2089151) (lf 2089151)) (node (lf 135805726941383) (lf 882806691967041556) (lf 135805726941383) (lf 135805726941383)) (lf 3490139)) (node (node (lf 10625756950164884652048) (lf 126455380754476) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12175256455500754599946) (lf 1103478676735262756) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140203907735783) (lf 7305649331493499338784) (lf 140203907735783) (lf 140203907735783)) (lf 9060401176))) (node (node (node (lf 79174032212100) (lf 125353386082390) (lf 79174032212100) (lf 79174032212100)) (node (lf 24741897609229) (lf 1008926169741606964) (lf 24741897609229) (lf 24741897609229)) (node (lf 136354476007636) (lf 7305649318299359805448) (lf 136354476007636) (lf 136354476007636)) (node (lf 1121531563521802424) (lf 936859785516154954) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7674638256168252833928) (lf 1117009263874179096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1466531) (lf 139652204838996) (lf 1466531) (lf 1466531)) (node (lf 123709890896033) (lf 7674512144379207122956) (lf 123709890896033) (lf 123709890896033)) (lf 3195173)) (node (node (lf 14698111123) (lf 1053928081825906716) (lf 14698111123) (lf 14698111123)) (node (lf 4765294659) (lf 1117024657037197398) (lf 4765294659) (lf 4765294659)) (node (lf 7584161893) (lf 8191264177221939052564) (lf 7584161893) (lf 7584161893)) (lf 3309929)) (node (node (lf 12013838499) (lf 1026915279752052780) (lf 12013838499) (lf 12013838499)) (node (lf 7449747535) (lf 134703463465030) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762097385646) (lf 7453376406470775062560) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 10469212171)))) (node (node (node (node (lf 1335429) (lf 1116987273641295883) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 9371972904725949218860) (lf 56628540137507) (lf 56628540137507)) (node (lf 7584096337) (lf 828739306377019400) (lf 7584096337) (lf 7584096337)) (node (lf 811091) (lf 936849888703545382) (lf 811091) (lf 811091))) (node (node (lf 774698310208405636) (lf 1117019160754192486) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719399) (lf 1117021358502264884) (lf 3288719399) (lf 3288719399)) (node (lf 990912328639266970) (lf 891813890416492552) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227907) (lf 972891881875308612) (lf 3227907) (lf 3227907))) (node (node (lf 46731190542357) (lf 7822194192156302082076) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 136354475212896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007331) (lf 972885281047347212) (lf 15504007331) (lf 15504007331)) (lf 3522871)) (node (node (lf 990878240020267148) (lf 9150666010240467468316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125358554259650) (lf 134702523547656) (lf 125358554259650) (lf 125358554259650)) (node (lf 1071986469458690218) (lf 882806692101259286) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3408249))) (node (node (node (lf 4630585349) (lf 136347495333895) (lf 4630585349) (lf 4630585349)) (node (lf 12416508041) (lf 1116992771199516724) (lf 12416508041) (lf 12416508041)) (node (lf 14698586323) (lf 6124994647185017716744) (lf 14698586323) (lf 14698586323)) (node (lf 2007269) (lf 882798992432857130) (lf 2007269) (lf 2007269))) (node (node (lf 1302663) (lf 1026915279751708696) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 1008906378532274230) (lf 12819226791) (lf 12819226791)) (node (lf 69825364451407) (lf 882780300735184904) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195149) (lf 1071965570348154950) (lf 3195149) (lf 3195149))) (node (node (lf 47832447000599) (lf 1080949679992504348) (lf 47832447000599) (lf 47832447000599)) (node (lf 434205) (lf 139654620758136) (lf 434205) (lf 434205)) (node (lf 1099008066820014244) (lf 7674566191972782178324) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3260747)) (node (node (lf 14966595743) (lf 8264961094718503436332) (lf 14966595743) (lf 14966595743)) (node (lf 1035941177349128326) (lf 1103472078591655956) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826572574823) (lf 909809595080851478) (lf 69826572574823) (lf 69826572574823)) (lf 9060401163))) (node (node (node (lf 1105927) (lf 15435874315) (lf 1105927) (lf 1105927)) (node (lf 11611234467) (lf 1035944469373550644) (lf 11611234467) (lf 11611234467)) (node (lf 9003002018649834406036) (lf 828750301493461000) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783975) (lf 909834889216999492) (lf 17114783975) (lf 17114783975))) (node (node (lf 5436088337) (lf 704536) (lf 5436088337) (lf 5436088337)) (node (lf 16174686381) (lf 9371981917422762115126) (lf 16174686381) (lf 16174686381)) (node (lf 53332689952801) (lf 5534689831825006821388) (lf 53332689952801) (lf 53332689952801)) (lf 3490073)) (node (node (lf 1261025489527668744) (lf 136349911810076) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 17114325175) (lf 8855473099850629562452) (lf 17114325175) (lf 17114325175)) (node (lf 1108016365720846502) (lf 999900282278887444) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440993)) (node (node (lf 15100813471) (lf 139649520484396) (lf 15100813471) (lf 15100813471)) (node (lf 129206509461699) (lf 134701181108260) (lf 129206509461699) (lf 129206509461699)) (node (lf 140203907735727) (lf 7305676353091263610912) (lf 140203907735727) (lf 140203907735727)) (lf 123151744958475))) (node (node (node (lf 352267) (lf 136348502523990) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 1117012562409111604) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794139) (lf 828753600028393480) (lf 1794139) (lf 1794139)) (node (lf 1941725) (lf 114361558171728) (lf 1941725) (lf 1941725))) (node (node (lf 3422724115) (lf 128649974693912) (lf 3422724115) (lf 3422724115)) (node (lf 1387137825643986964) (lf 15435874390) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1013431976714698912) (lf 8781316788803793485836) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3260711)) (node (node (lf 18143888236557) (lf 8634058096983858167836) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 9371954915616207143002) (lf 13624713411) (lf 13624713411)) (node (lf 1925227) (lf 936830093333495828) (lf 1925227) (lf 1925227)) (lf 3441003)) (node (node (lf 12013887651) (lf 1144008871808516140) (lf 12013887651) (lf 12013887651)) (node (lf 6375989319) (lf 1103490773510832196) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913457) (lf 891800694129475616) (lf 62129856913457) (lf 62129856913457)) (lf 85767678558219))))) (node (node (node (node (node (lf 286725) (lf 1080949681804935196) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 8855419034664868462636) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966989007) (lf 134704671539270) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792259289136) (lf 828753601907441700) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1663115) (lf 1117012563684425818) (lf 1663115) (lf 1663115)) (node (lf 130303739125901) (lf 1080987063388209204) (lf 130303739125901) (lf 130303739125901)) (node (lf 1558297154224275482) (lf 747672311913824264) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1720444884563640382) (lf 130854232637544) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10403094675) (lf 1144034160575987736) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 123159932829786) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181475939) (lf 7305586270103599759372) (lf 7181475939) (lf 7181475939)) (lf 3244331)) (node (node (lf 88521223397517) (lf 8486511165991677591580) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 9372063002007264231514) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098538) (lf 7231844335302459260950) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3375473))) (node (node (node (lf 1204363) (lf 116557292929076) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 9150666019036560490540) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 131955422773392) (lf 6124985639985762959368) (lf 131955422773392) (lf 131955422773392)) (node (lf 2007267) (lf 972885282792177702) (lf 2007267) (lf 2007267))) (node (node (lf 647199) (lf 85765396856856) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 116560447045686) (lf 7449468971) (lf 7449468971)) (node (lf 15101305045) (lf 101164197412872) (lf 15101305045) (lf 15101305045)) (node (lf 3449251) (lf 999906876395864132) (lf 3449251) (lf 3449251))) (node (node (lf 117108525670547) (lf 8633850931400998748188) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622839) (lf 136354743648356) (lf 16711622839) (lf 16711622839)) (node (lf 1603338648727339076) (lf 8191291194421656813580) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3350935)) (node (node (lf 4228128799) (lf 981879282806980652) (lf 4228128799) (lf 4228128799)) (node (lf 125358554259588) (lf 134699302060040) (lf 125358554259588) (lf 125358554259588)) (node (lf 15906726117) (lf 101165136936982) (lf 15906726117) (lf 15906726117)) (lf 3539321))) (node (node (node (lf 4630683653) (lf 1035927979182309430) (lf 4630683653) (lf 4630683653)) (node (lf 101166882275492) (lf 15033172020) (lf 101166882275492) (lf 101166882275492)) (node (lf 1744981) (lf 7453160220494521352200) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 7305766433879904206896) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695919) (lf 100059182432280) (lf 1695919) (lf 1695919)) (node (lf 1369121227842879504) (lf 1144014369366655030) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 140202833862863) (lf 891787499989942280) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244303) (lf 999913473465630800) (lf 3244303) (lf 3244303))) (node (node (lf 819742003734659206) (lf 8043600157037493141532) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1432179319744348190) (lf 1144030862041071700) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 56631493189671) (lf 828753600833699860) (lf 56631493189671) (lf 56631493189671)) (lf 3490133)) (node (node (lf 14966579351) (lf 9150404810258172526636) (lf 14966579351) (lf 14966579351)) (node (lf 5436399625) (lf 1103489670912180246) (lf 5436399625) (lf 5436399625)) (node (lf 69826438324271) (lf 7305631313796454940698) (lf 69826438324271) (lf 69826438324271)) (lf 9060122648))) (node (node (node (lf 1122439) (lf 17046683655) (lf 1122439) (lf 1122439)) (node (lf 15771984035) (lf 119852807929908) (lf 15771984035) (lf 15771984035)) (node (lf 65426780905495) (lf 972865489569316872) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716307161192) (lf 1071964475802632260) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14026940557) (lf 15704342552) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 9372062982216054931510) (lf 16174686353) (lf 16174686353)) (node (lf 123710025212113) (lf 6272559594774731063308) (lf 123710025212113) (lf 123710025212113)) (lf 3277083)) (node (node (lf 10404368998033136959498) (lf 8486457122796149047324) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819243169) (lf 1144034160575987798) (lf 12819243169) (lf 12819243169)) (node (lf 62129454243941) (lf 7305793440084505690132) (lf 62129454243941) (lf 62129454243941)) (lf 3424613)) (node (node (lf 1008894837821505680) (lf 8486457131592242069548) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1053962173398212746) (lf 134701315325990) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140203773485231) (lf 118759605141536) (lf 140203773485231) (lf 140203773485231)) (lf 136348502523928)))) (node (node (node (node (lf 548875) (lf 819749699509993516) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 8486511174787770613804) (lf 15369281699) (lf 15369281699)) (node (lf 16040714443) (lf 134704133898320) (lf 16040714443) (lf 16040714443)) (node (lf 132507057660081) (lf 999889284209819684) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9887652990688889487364) (lf 1117015861950873696) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 792728653582860428) (lf 1053967664244621364) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610379350171) (lf 7305676339897124077576) (lf 122610379350171) (lf 122610379350171)) (node (lf 140204310257855) (lf 891817186803892286) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14161207443) (lf 1117018059967332376) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 131956025983066) (lf 105015777091751) (lf 105015777091751)) (node (lf 7181459491) (lf 828750301761896460) (lf 7181459491) (lf 7181459491)) (lf 3244337)) (node (node (lf 88521223348365) (lf 8486529180390187106332) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 9150666049822886068324) (lf 1613893) (lf 1613893)) (node (lf 130307900334251) (lf 720658410730946582) (lf 130307900334251) (lf 130307900334251)) (lf 3482023))) (node (node (node (lf 1597587) (lf 119852807651335) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 954863182198259764) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728595) (lf 7453151213295266594824) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 972886382303821862) (lf 2023635) (lf 2023635))) (node (node (lf 1187975) (lf 1035913683047514136) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 126456051843126) (lf 11879702699) (lf 11879702699)) (node (lf 1826911) (lf 972881982243979272) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 8781560015069509140550) (lf 3383707) (lf 3383707))) (node (node (lf 116558702747794) (lf 10469408796) (lf 116558702747794) (lf 116558702747794)) (node (lf 12819194011) (lf 136354877866086) (lf 12819194011) (lf 12819194011)) (node (lf 130307497681093) (lf 7305586274501646270484) (lf 130307497681093) (lf 130307497681093)) (lf 3227975)) (node (node (lf 6375596059) (lf 1080958476085526572) (lf 6375596059) (lf 6375596059)) (node (lf 6912860231) (lf 1103475376589717516) (lf 6912860231) (lf 6912860231)) (node (lf 15906676909) (lf 972885281718435862) (lf 15906676909) (lf 15906676909)) (lf 3359103))) (node (node (node (lf 13221568645) (lf 14630469643) (lf 13221568645) (lf 13221568645)) (node (lf 101166882259080) (lf 16107044916) (lf 101166882259080) (lf 101166882259080)) (node (lf 119311307530437) (lf 675614717875765256) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800631) (lf 972886382974910512) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731789) (lf 126450682724376) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849709) (lf 8855446061760190873654) (lf 132503030849709) (lf 132503030849709)) (node (lf 1144037465621479630) (lf 972891877848776712) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3195157)) (node (node (lf 819742003734659206) (lf 116558702215196) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564855) (lf 9371927890719907987540) (lf 1564855) (lf 1564855)) (node (lf 108203214782563847118798886) (lf 972870987932844052) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490135)) (node (node (lf 53328528777241) (lf 119858310889516) (lf 53328528777241) (lf 53328528777241)) (node (lf 7046995977) (lf 1103490771094913056) (lf 7046995977) (lf 7046995977)) (node (lf 140203907735787) (lf 936849887898239002) (lf 140203907735787) (lf 140203907735787)) (lf 196619))) (node (node (node (lf 1122313) (lf 1117009263874179083) (lf 1122313) (lf 1122313)) (node (lf 3288703019) (lf 131948912230452) (lf 3288703019) (lf 3288703019)) (node (lf 136904298930389) (lf 6272631650169745866760) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775325369) (lf 999907981276201030) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11879587985) (lf 1026937269984591896) (lf 11879587985) (lf 11879587985)) (node (lf 1499315) (lf 128657088397396) (lf 1499315) (lf 1499315)) (node (lf 123710025113761) (lf 7231790286609372577804) (lf 123710025113761) (lf 123710025113761)) (lf 3211553)) (node (node (lf 120407060603027) (lf 981870486714236956) (lf 120407060603027) (lf 120407060603027)) (node (lf 12752126112) (lf 1144039658134208598) (lf 12752126112) (lf 12752126112)) (node (lf 7584161895) (lf 972886381095862292) (lf 7584161895) (lf 7584161895)) (lf 3424615)) (node (node (lf 2886000675) (lf 9371900847131911159852) (lf 2886000675) (lf 2886000675)) (node (lf 5436465227) (lf 1103489672657010736) (lf 5436465227) (lf 5436465227)) (node (lf 9372026984762366017710) (lf 7305793446681575456800) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 85770967089180)))) (node (node (node (node (lf 1106053) (lf 94567328825388) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 8486529189186280128556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712209) (lf 6051162634893771505672) (lf 1712209) (lf 1712209)) (node (lf 132507124760752) (lf 882806693175001126) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 95118293049477) (lf 1117018061242564708) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 1080990361923141684) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 999920078253867210) (lf 7305703361494888349704) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 140204243140798) (lf 8191246189211708604484) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1220629) (lf 1117024657037197336) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 126458870415456) (lf 100617327796375) (lf 100617327796375)) (node (lf 15369789603) (lf 828753600296828940) (lf 15369789603) (lf 15369789603)) (lf 3359031)) (node (node (lf 720662262378037388) (lf 8634112140179386712092) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042021381) (lf 1103463281693196296) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407411765419) (lf 828753600967917590) (lf 131407411765419) (lf 131407411765419)) (lf 3506547))) (node (node (node (lf 872488965) (lf 126450682724359) (lf 872488965) (lf 872488965)) (node (lf 11208532105) (lf 1026920777309929524) (lf 11208532105) (lf 11208532105)) (node (lf 6107619411) (lf 666607518621007880) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 7305703380186586021930) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 94561490010136) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 8855392018564662329398) (lf 11745452199) (lf 11745452199)) (node (lf 69825498701903) (lf 7674728314962298044424) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260681) (lf 999917877820375110) (lf 3260681) (lf 3260681))) (node (node (lf 30238247673875) (lf 1026906483658752028) (lf 30238247673875) (lf 30238247673875)) (node (lf 12752076954) (lf 139653681234026) (lf 12752076954) (lf 12752076954)) (node (lf 1099008066820260004) (lf 828750302298767380) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162443)) (node (node (lf 10805829787) (lf 7822239236948668891180) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177349128326) (lf 1103490769752735756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826572574827) (lf 972886381230080022) (lf 69826572574827) (lf 69826572574827)) (lf 3473791))) (node (node (node (lf 11074183301) (lf 15301640203) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 981901273039798324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307415701) (lf 7231817306008113594376) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114800375) (lf 118759067811888) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288473609) (lf 139646432870424) (lf 3288473609) (lf 3288473609)) (node (lf 1450157) (lf 9150611981338590085174) (lf 1450157) (lf 1450157)) (node (lf 1144037465621381278) (lf 118756383457288) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3227927)) (node (node (lf 18143619751945) (lf 126454307012636) (lf 18143619751945) (lf 18143619751945)) (node (lf 17114325175) (lf 8855464092651374805076) (lf 17114325175) (lf 17114325175)) (node (lf 135805726941351) (lf 891813891221798932) (lf 135805726941351) (lf 135805726941351)) (lf 3318163)) (node (node (lf 10625756950164884619280) (lf 128654404042796) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12175328513094792527882) (lf 1103489671851704356) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507192058063) (lf 828753601639006240) (lf 132507192058063) (lf 132507192058063)) (lf 119855827861528))) (node (node (node (lf 1138699) (lf 126452897726550) (lf 1138699) (lf 1138699)) (node (lf 3288703013) (lf 1026940568519524404) (lf 3288703013) (lf 3288703013)) (node (lf 16644776148) (lf 8191093033839028895752) (lf 16644776148) (lf 16644776148)) (node (lf 136905573990584) (lf 118760813297738) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1204243) (lf 1144030862041055256) (lf 1204243) (lf 1204243)) (node (lf 1466515) (lf 14630469718) (lf 1466515) (lf 1466515)) (node (lf 123709622460577) (lf 972858892767887372) (lf 123709622460577) (lf 123709622460577)) (lf 3162407)) (node (node (lf 8043492070650799079562) (lf 1116978477548617756) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 1144046255204073558) (lf 5033730115) (lf 5033730115)) (node (lf 8121032805) (lf 909808495569223700) (lf 8121032805) (lf 8121032805)) (lf 3342697)) (node (node (lf 15235063971) (lf 1053936877918928940) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 134704134553680) (lf 5302214727) (lf 5302214727)) (node (lf 9372022478413690945710) (lf 7674737335355692335136) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 954848891969896476)))) (node (node (node (node (lf 1597573) (lf 1116987274916986924) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 8855473077860397006892) (lf 56628540203047) (lf 56628540203047)) (node (lf 132506252353743) (lf 7305541231908302716936) (lf 132506252353743) (lf 132506252353743)) (node (lf 811059) (lf 118759605190694) (lf 811059) (lf 811059))) (node (node (lf 139271) (lf 1117021358502264843) (lf 139271) (lf 139271)) (node (lf 4228259887) (lf 1144042956669141044) (lf 4228259887) (lf 4228259887)) (node (lf 999919527894007962) (lf 909828288926007304) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260675) (lf 8191291225207982391364) (lf 3260675) (lf 3260675))) (node (node (lf 46732801155093) (lf 774704903586414620) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 139653010145376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772442819) (lf 7453376395475658784780) (lf 15772442819) (lf 15772442819)) (lf 3162431)) (node (node (lf 990879889489035404) (lf 9372062967922403770396) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 116561454579844) (lf 1103489669972656136) (lf 116561454579844) (lf 116561454579844)) (node (lf 1071986469458493610) (lf 891813891356016662) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3424633))) (node (node (node (lf 1409392645) (lf 136347495333899) (lf 1409392645) (lf 1409392645)) (node (lf 12416589989) (lf 1144014369366392884) (lf 12416589989) (lf 12416589989)) (node (lf 14295916739) (lf 6272568599774962565128) (lf 14295916739) (lf 14295916739)) (node (lf 2007253) (lf 7674737340853250474026) (lf 2007253) (lf 2007253))) (node (node (lf 1433735) (lf 1053936877918584856) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 1026920777310191670) (lf 16040452263) (lf 16040452263)) (node (lf 105785658223678075989245982) (lf 7453376393276635529224) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244301) (lf 999910174930747466) (lf 3244301) (lf 3244301))) (node (node (lf 47832446984211) (lf 1116978477548339228) (lf 47832446984211) (lf 47832446984211)) (node (lf 368669) (lf 981901273039814740) (lf 368669) (lf 368669)) (node (lf 1892455) (lf 972865490374623252) (lf 1892455) (lf 1892455)) (lf 3342667)) (node (node (lf 10671579287) (lf 8412535047308448284716) (lf 10671579287) (lf 10671579287)) (node (lf 5436399685) (lf 1103478675661520916) (lf 5436399685) (lf 5436399685)) (node (lf 69826572574799) (lf 972891878788300822) (lf 69826572574799) (lf 69826572574799)) (lf 85770966892568))) (node (node (node (lf 73735) (lf 15704342539) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 1053958868151468084) (lf 129204227498147) (lf 129204227498147)) (node (lf 9002984002601856041108) (lf 7231844327605877866504) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783927) (lf 936856486981271620) (lf 17114783927) (lf 17114783927))) (node (node (lf 5436219409) (lf 14630469656) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 9150639002936354357302) (lf 132503030833297) (lf 132503030833297)) (node (lf 193520556818512) (lf 5682263784414951669772) (lf 193520556818512) (lf 193520556818512)) (lf 3522841)) (node (node (lf 1269787) (lf 139648446742556) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 8855491114249139077204) (lf 17114325167) (lf 17114325167)) (node (lf 1071983720075411622) (lf 101165002719252) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490145)) (node (node (lf 10805813393) (lf 954857684774584364) (lf 10805813393) (lf 10805813393)) (node (lf 129207314800843) (lf 1103478676869480486) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773485287) (lf 7305703374689027883040) (lf 140203773485287) (lf 140203773485287)) (lf 125353386082328))) (node (node (node (lf 614411) (lf 136347495612427) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 1144034160575987764) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232909905995) (lf 7231871349203642138632) (lf 52232909905995) (lf 52232909905995)) (node (lf 16376496348) (lf 122060287705182) (lf 16376496348) (lf 16376496348))) (node (node (lf 1812127763) (lf 139646433148952) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 15704342614) (lf 1499191) (lf 1499191)) (node (lf 1013431976446263456) (lf 5903633720499123699724) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3309863)) (node (node (lf 15944730714125) (lf 8855419025868775440412) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 9371972930014716657754) (lf 14161584323) (lf 14161584323)) (node (lf 61030076801099) (lf 118757188763668) (lf 61030076801099) (lf 61030076801099)) (lf 3457387)) (node (node (lf 15235113123) (lf 8265123224305089069100) (lf 15235113123) (lf 15235113123)) (node (lf 7449731143) (lf 1103496271069052996) (lf 7449731143) (lf 7449731143)) (node (lf 62129856716849) (lf 909815092638990368) (lf 62129856716849) (lf 62129856716849)) (lf 981870486713761799))))) (node (node (node (node (node (lf 548869) (lf 1116978477548142603) (lf 548869) (lf 548869)) (node (lf 55528894275589) (lf 9150566939844758159404) (lf 55528894275589) (lf 55528894275589)) (node (lf 16040730831) (lf 134703462809670) (lf 16040730831) (lf 16040730831)) (node (lf 132507192107217) (lf 101166076461092) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1155085) (lf 1144034161448697946) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 1117015860944044084) (lf 97318390243469) (lf 97318390243469)) (node (lf 1558297154224209946) (lf 8781397851398063046664) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1720444884563509310) (lf 7305793463174249873470) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013707411) (lf 1026943867054456856) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 125358956118106) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6778806339) (lf 675616916899020812) (lf 6778806339) (lf 6778806339)) (lf 3309867)) (node (node (lf 121506840682651) (lf 8634085118581622439964) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161633475) (lf 9372063005305799114848) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545428901930) (lf 7305631311597431685142) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3408241))) (node (node (node (lf 1335435) (lf 116553870114827) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 9372026947921477763116) (lf 15503515811) (lf 15503515811)) (node (lf 1080987069898670224) (lf 828743704423596040) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007251) (lf 882796793409601574) (lf 2007251) (lf 2007251))) (node (node (lf 647215) (lf 819740897712504856) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 119858981978166) (lf 4228243495) (lf 4228243495)) (node (lf 15101304989) (lf 1071957875511640072) (lf 15101304989) (lf 15101304989)) (node (lf 3482023) (lf 1071964470836527172) (lf 3482023) (lf 3482023))) (node (node (lf 117108525670533) (lf 8855211860285916020764) (lf 117108525670533) (lf 117108525670533)) (node (lf 2039993) (lf 139653278580836) (lf 2039993) (lf 2039993)) (node (lf 1603338648727339044) (lf 999876090070286348) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3547567)) (node (node (lf 6375612447) (lf 1026915279751774252) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 1103463281961631756) (lf 1630279) (lf 1630279)) (node (lf 15906726061) (lf 972881983183503382) (lf 15906726061) (lf 15906726061)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 1116992771199516683) (lf 9463472261) (lf 9463472261)) (node (lf 96768164659336) (lf 15301640244) (lf 96768164659336) (lf 96768164659336)) (node (lf 186922681647172) (lf 7674521149379438624776) (lf 186922681647172) (lf 186922681647172)) (node (lf 8121147447) (lf 972885283463266352) (lf 8121147447) (lf 8121147447))) (node (node (lf 7600842271574581133446) (lf 426008) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124826914795126800) (lf 8412697182392592056374) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 140202833862815) (lf 8781541966586139164680) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260687) (lf 122060287049822) (lf 3260687) (lf 3260687))) (node (node (lf 86871553228934) (lf 8412535038512355262492) (lf 86871553228934) (lf 86871553228934)) (node (lf 1432213954964602910) (lf 8265123246295321624660) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 61029808136231) (lf 972868788909555732) (lf 61029808136231) (lf 61029808136231)) (lf 3359063)) (node (node (lf 14966841503) (lf 9371765739143089799212) (lf 14966841503) (lf 14966841503)) (node (lf 7047012361) (lf 1103490770423824406) (lf 7047012361) (lf 7047012361)) (node (lf 110620845065368920025317422) (lf 828753601236353050) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 9328558104))) (node (node (node (lf 1237127) (lf 17046683659) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 123151745466420) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12618104422856248672326) (lf 8191075019440519381000) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 206716307161192) (lf 909835988728627270) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10805715081) (lf 16107044888) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 119860995244116) (lf 1466419) (lf 1466419)) (node (lf 123710025212065) (lf 6493920523659648335884) (lf 123710025212065) (lf 123710025212065)) (lf 3293467)) (node (node (lf 10671595675) (lf 8855392004271011168284) (lf 10671595675) (lf 10671595675)) (node (lf 12416589985) (lf 1026943867054456918) (lf 12416589985) (lf 12416589985)) (node (lf 66527500755045) (lf 972885281584218132) (lf 66527500755045) (lf 66527500755045)) (lf 3457381)) (node (node (lf 1335331) (lf 8634031084182186917932) (lf 1335331) (lf 1335331)) (node (lf 1053962173196812426) (lf 1103512761730449446) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140203773452495) (lf 101165808025632) (lf 140203773452495) (lf 140203773452495)) (lf 136347495104523)))) (node (node (node (node (lf 286739) (lf 11543085067) (lf 286739) (lf 286739)) (node (lf 11611185285) (lf 8634085127377715462188) (lf 11611185285) (lf 11611185285)) (node (lf 14966972615) (lf 16443441256) (lf 14966972615) (lf 14966972615)) (node (lf 132507124990160) (lf 828755801064947750) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 9887652997285959254020) (lf 1117015860944044043) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1062946280693907620) (lf 1080989262411497524) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510733373595) (lf 7453250292487068925960) (lf 121510733373595) (lf 121510733373595)) (node (lf 140203773386943) (lf 118760007335998) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013756563) (lf 1144039658134208536) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 136354072559706) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504023779) (lf 7305631306099873546252) (lf 15504023779) (lf 15504023779)) (lf 3260721)) (node (node (lf 121506840682645) (lf 8634103132980131954716) (lf 121506840682645) (lf 121506840682645)) (node (lf 5704818755) (lf 9150666050922397696102) (lf 5704818755) (lf 5704818755)) (node (lf 130307900137643) (lf 6272631657866327261206) (lf 130307900137643) (lf 130307900137643)) (lf 3359091))) (node (node (node (lf 1597603) (lf 119852807651339) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 100061329932340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839167571) (lf 7674512142180183867400) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 891803992664358950) (lf 2023603) (lf 2023603))) (node (node (lf 1302673) (lf 1080949679992307736) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 128655075131446) (lf 11879702695) (lf 11879702695)) (node (lf 53332690034775) (lf 855758702970912776) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 972891882009526342) (lf 3178761) (lf 3178761))) (node (node (lf 116558232961156) (lf 954848888547082268) (lf 116558232961156) (lf 116558232961156)) (node (lf 12013887643) (lf 139653412798566) (lf 12013887643) (lf 12013887643)) (node (lf 125909316706469) (lf 7674521155976508391444) (lf 125909316706469) (lf 125909316706469)) (lf 3260743)) (node (node (lf 4228112407) (lf 1116987273641361452) (lf 4228112407) (lf 4228112407)) (node (lf 6912925767) (lf 1103478675124649996) (lf 6912925767) (lf 6912925767)) (node (lf 1080994218402152620) (lf 882787997316579350) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3383707))) (node (node (node (lf 10000375941) (lf 15033171979) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 16643981364) (lf 1400875) (lf 1400875)) (node (lf 119311307530389) (lf 8781325793804024987656) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798679) (lf 891809490222497840) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 128649974415384) (lf 3288473613) (lf 3288473613)) (node (lf 1450159) (lf 9371954895824997842998) (lf 1450159) (lf 1450159)) (node (lf 1008928926708908190) (lf 8191291192222633558024) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277077)) (node (node (lf 18143619768341) (lf 119857237147676) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564847) (lf 8855446078252865290324) (lf 1564847) (lf 1564847)) (node (lf 131407143526599) (lf 972874286467776532) (lf 131407143526599) (lf 131407143526599)) (lf 3391835)) (node (node (lf 10625473221738958618640) (lf 123156845821996) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7047094281) (lf 134700912672800) (lf 7047094281) (lf 7047094281)) (node (lf 132507192090831) (lf 972885281986871322) (lf 132507192090831) (lf 132507192090831)) (lf 116557292929048))) (node (node (node (lf 1677795333) (lf 123154362794070) (lf 1677795333) (lf 1677795333)) (node (lf 26941055131661) (lf 136347495612468) (lf 26941055131661) (lf 26941055131661)) (node (lf 136354476007636) (lf 6493992579054663139336) (lf 136354476007636) (lf 136354476007636)) (node (lf 136905708437720) (lf 108864000032838) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14027071633) (lf 1035944469373550616) (lf 14027071633) (lf 14027071633)) (node (lf 12282388643) (lf 131955623329876) (lf 12282388643) (lf 12282388643)) (node (lf 123709890961617) (lf 7305577262904345001996) (lf 123709890961617) (lf 123709890961617)) (lf 3244321)) (node (node (lf 14698127515) (lf 1008892084881113116) (lf 14698127515) (lf 14698127515)) (node (lf 12349472928) (lf 1080990361923141718) (lf 12349472928) (lf 12349472928)) (node (lf 8121032807) (lf 8191246162823429537812) (lf 8121032807) (lf 8121032807)) (lf 3457383)) (node (node (lf 11208532131) (lf 981879282807259180) (lf 11208532131) (lf 11208532131)) (node (lf 5436465223) (lf 134701986414640) (lf 5436465223) (lf 5436465223)) (node (lf 8855513644349823500462) (lf 972885282389524512) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 85771235524636)))) (node (node (node (node (lf 1138821) (lf 981879282806915079) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 8634103141776224976940) (lf 1368103) (lf 1368103)) (node (lf 6510223439) (lf 6272523563778688778248) (lf 6510223439) (lf 6510223439)) (node (lf 132506990543024) (lf 891813892429758502) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 6346382602072256233604) (lf 1053968765970890854) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 1144040757645852724) (lf 1433647) (lf 1433647)) (node (lf 999920078253867162) (lf 792708308187611144) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 140203706269886) (lf 891820485338775620) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 46732801122323) (lf 774704901304713244) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642742935) (lf 128657893703776) (lf 105015642742935) (lf 105015642742935)) (node (lf 15772475619) (lf 891813890684928012) (lf 15772475619) (lf 15772475619)) (lf 3408183)) (node (node (lf 990879889489084564) (lf 8855473069064303984668) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377182403) (lf 1103464381204840456) (lf 125908377182403) (lf 125908377182403)) (node (lf 129207851638955) (lf 972868789043773462) (lf 129207851638955) (lf 129207851638955)) (lf 3252619))) (node (node (node (lf 1409359877) (lf 126452897726516) (lf 1409359877) (lf 1409359877)) (node (lf 12416589991) (lf 1053942375476805684) (lf 12416589991) (lf 12416589991)) (node (lf 6107586627) (lf 8781316786604770230280) (lf 6107586627) (lf 6107586627)) (node (lf 1108019663920054450) (lf 882806693443436586) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1433739) (lf 11543085080) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 9150539923744552026166) (lf 12819226795) (lf 12819226795)) (node (lf 69825498701855) (lf 972885280778911752) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293449) (lf 118760544206918) (lf 3293449) (lf 3293449))) (node (node (lf 30238650343447) (lf 1035913683047710748) (lf 30238650343447) (lf 30238650343447)) (node (lf 11946770586) (lf 136355548954736) (lf 11946770586) (lf 11946770586)) (node (lf 1099004218327990436) (lf 7231844334202947633172) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3195211)) (node (node (lf 10805829783) (lf 819749695953223724) (lf 10805829783) (lf 10805829783)) (node (lf 126457193447558) (lf 1103496267310956556) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856929871) (lf 8191246163922941165590) (lf 62129856929871) (lf 62129856929871)) (lf 3506559))) (node (node (node (lf 13221666949) (lf 15301959780) (lf 13221666949) (lf 13221666949)) (node (lf 10994736874783047434250) (lf 1008922871206674484) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510330671253) (lf 7305604282303086018568) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 104465953521726) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957257) (lf 12214255640) (lf 5435957257) (lf 5435957257)) (node (lf 16174686381) (lf 9371972910223507357750) (lf 16174686381) (lf 16174686381)) (node (lf 1144036915530023070) (lf 999873891047030792) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3277079)) (node (node (lf 1261025489527685140) (lf 128653330300956) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 17114325167) (lf 9150611997831264501844) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 936849887495585812) (lf 131407143297191) (lf 131407143297191)) (lf 3342687)) (node (node (lf 10805829789) (lf 131952938975276) (lf 10805829789) (lf 10805829789)) (node (lf 99740291233317385788735498) (lf 1103496268921569316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058031) (lf 7305658338692754096160) (lf 132507192058031) (lf 132507192058031)) (lf 119852807421963))) (node (node (node (lf 106507) (lf 126453166162006) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 1053962166686400564) (lf 26941055082509) (lf 26941055082509)) (node (lf 16644833497) (lf 738665112659066888) (lf 16644833497) (lf 16644833497)) (node (lf 2007277) (lf 118761215950928) (lf 2007277) (lf 2007277))) (node (node (lf 1543675923) (lf 119852807929880) (lf 1543675923) (lf 1543675923)) (node (lf 3557187621) (lf 15033172054) (lf 3557187621) (lf 3557187621)) (node (lf 1013431976714764496) (lf 8191020978444014092300) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211559)) (node (node (lf 1286173) (lf 8412697168098940895260) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 1144050653250650198) (lf 5033746499) (lf 5033746499)) (node (lf 8121098345) (lf 8781559987581718446100) (lf 8121098345) (lf 8121098345)) (lf 3359083)) (node (node (lf 11476983971) (lf 1080958476085805100) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 16443441336) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 972886381901168672) (lf 1974385) (lf 1974385)) (lf 954848888546885643)))) (node (node (node (node (lf 1204359) (lf 100059182432267) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 8855491092258906521644) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 132506252353681) (lf 7453115184498247565320) (lf 132506252353681) (lf 132506252353681)) (node (lf 679987) (lf 999900283486847014) (lf 679987) (lf 679987))) (node (node (lf 253969) (lf 1117024657037197323) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 1117024657037197364) (lf 7449485359) (lf 7449485359)) (node (lf 15101305051) (lf 936849886690279432) (lf 15101305051) (lf 15101305051)) (node (lf 3293443) (lf 936856481612562500) (lf 3293443) (lf 3293443))) (node (node (lf 46732801187861) (lf 8043555121041219354652) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 126459138850916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772442787) (lf 7674737324360576057356) (lf 15772442787) (lf 15772442787)) (lf 3244351)) (node (node (lf 1302559) (lf 11543150636) (lf 1302559) (lf 1302559)) (node (lf 125357547602052) (lf 1103490769484300296) (lf 125357547602052) (lf 125357547602052)) (node (lf 1062978719843958954) (lf 936849887629803542) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 136348770959412) (lf 2483134469) (lf 2483134469)) (node (lf 11879620745) (lf 14227767348) (lf 11879620745) (lf 11879620745)) (node (lf 14295916691) (lf 828744803935240200) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 891806191687614506) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 1080958476085461016) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 1035927976699150390) (lf 16040583343) (lf 16040583343)) (node (lf 123710025195727) (lf 7674737322161552801800) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260685) (lf 1071967769371410506) (lf 3260685) (lf 3260685))) (node (node (lf 84022336846697872777953286) (lf 1144000075715215388) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 1008922871206690900) (lf 1564735) (lf 1564735)) (node (lf 61029942616135) (lf 720657311219318804) (lf 61029942616135) (lf 61029942616135)) (lf 3375445)) (node (node (lf 12819095707) (lf 8486322023603420708908) (lf 12819095707) (lf 12819095707)) (node (lf 7047012421) (lf 1103489670777962516) (lf 7047012421) (lf 7047012421)) (node (lf 69826572574767) (lf 936831192845123606) (lf 69826572574767) (lf 69826572574767)) (lf 85763786211339))) (node (node (node (lf 188423) (lf 16107044875) (lf 188423) (lf 188423)) (node (lf 15772000427) (lf 1080980466318344244) (lf 15772000427) (lf 15772000427)) (node (lf 9003002017000365523092) (lf 7305631303900850290696) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 118760410644548) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940489) (lf 15033171992) (lf 9731940489) (lf 9731940489)) (node (lf 1450129) (lf 9371999931821271629878) (lf 1450129) (lf 1450129)) (node (lf 193520556818464) (lf 5903624713299868942348) (lf 193520556818464) (lf 193520556818464)) (lf 3162395)) (node (node (lf 10404098780955983101962) (lf 954848888681562140) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 17114325151) (lf 9372026969911710318676) (lf 17114325151) (lf 17114325151)) (node (lf 1108012517094375590) (lf 1071957876316946452) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3514795)) (node (node (lf 123705863938193) (lf 8043735273822407524396) (lf 123705863938193) (lf 123705863938193)) (node (lf 129207314768067) (lf 134702523793446) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994831) (lf 882806692772347936) (lf 131407411994831) (lf 131407411994831)) (lf 126452897726488))) (node (node (node (lf 1155211) (lf 136348770959446) (lf 1155211) (lf 1155211)) (node (lf 130304007577771) (lf 1026943867054456884) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232909840411) (lf 7305658325498614562824) (lf 52232909840411) (lf 52232909840411)) (node (lf 2089087) (lf 14497022056) (lf 2089087) (lf 2089087))) (node (node (lf 3422740499) (lf 1008926169741606936) (lf 3422740499) (lf 3422740499)) (node (lf 34638307680295) (lf 16107044950) (lf 34638307680295) (lf 34638307680295)) (node (lf 1013430876934635680) (lf 6051207673089068548108) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3326247)) (node (node (lf 18143888187405) (lf 9150566931048665137180) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 8855473103149164445786) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 999880488116797460) (lf 61030076604459) (lf 61030076604459)) (lf 3285391)) (node (node (lf 8338730055520019054755) (lf 8412697176895033917484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449862223) (lf 134704671522884) (lf 7449862223) (lf 7449862223)) (node (lf 62129454063665) (lf 936836690403262496) (lf 62129454063665) (lf 62129454063665)) (lf 981870486713761803))))))
set_option maxRecDepth 524288 in
private def p28029 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6848044f3181063cc2795c0831e553ba60358ee89df703bc77d43e1810a0f8204dc07f013514d631d85349dc701a477143e3810a0f8a1f3c08507cd08be034822e84cf020c133445b8c7a116a0a6c0670299025e03f8096828f019c0a345338c7614ca29dc63b0a7514de31d85368a7318ec29c44618c7a118222ec63d08b9116631e845888bf18f422f46738c7219ca76bc0811dad05d60408174876f01ac1db43b980d60ee2806c6571e7d3c1e1c08f06a017013477f4ed180d23b420e7c1cf00e1402603c80f902f2057a803c51d00614016081814980ce05227cdc0d51f35400e2d186169ef706dc0a5c0670295026603f8098828b019c0db81448e073dec3814f0f80ce06dc0a2801900ce3c3a039c04700ca01ca1dac01f005a0ed2800c4f508513ffe0dd84eb03c90eee03583ba9ffb1b5438f4ffb89d606ec26a4ff99e2213527fbc5a705211c8e2e686968dfb1d5439146e78dce1bf27fac4b313dd1cf6392873c8dbf1e9c36f469f80261a7c37e4ff381ee053c09f4ff1810207047f54fef836e031a1d1c02f07453bb60268eec8d8f0ae42fa422180c20882054c6c701513fb60788403018d3fae0788fe9880a031a7f3cf8f01193f9616780c68d9f1dfc3674fe380f63e7a7f0c6e10e553f7e13482c48ed71e443b54fc986ee3f227bacf7501513d7e1508f5e9fbb03c47ec4fdb8e561cde3d487369fb3020c15680c687cb02141f242dd85ba031a7ebc0ed03c93dde0548f7702810fa604283e89fab01a415780c69fa306ac03c8fd09fa7101426b4f6b86063daa7e8c0fd1f9f0c0c7cf4fcd8d661c12365c6cb01510d2e340834a9f9701740a981409f9315fc1eb46c18d8202a27b0c2e106d91eae7b082208f231eac3c886209f8b01747e24fc78d661c327e2c03900e13f0e0a980d305363daa7c0c05d1eb13dae02e8f810eaa1bf410f800f000a3daa7c0c05d0d6e1b647c04f759eea088a390c77f0e413f0636a86e29ee3004c0548f710d311c1e3aa87069f7f019c0e281469f7b040c7d247338e4a1cca373c7550dcd3e3e7c780a88d871b0c0544f7381523dcc0af4fbb8566183a0e7cfa1039d3ee621a84af0909094e03d82529f6f1904258871a9f2f01fc07182871f2d1a7e3aa869e9eaf10c47ab46a98d521d127dac42b09bd3ece32086669f631ec43a7c7ab0e9d1e763cf879c8d931b2405447418f561d027d7c32106d13eb60f0836c9f57192c25986869f53159c77347ad8f5e1eb47a74fa7880e031a7d2c06703860c3c0a247018f4e1c027d1c1ed0a8e089237cc7970df13e8637786b38f2e1aca7cdc0611f353e7e02f80a91eee050a7cec7031ef60b1a7cdc03700e11aee3d486ba9eb73d6c1634f999db61d827cbc051012d3e1e03d806103da3e1c12a86f71f2b1ea43814f759eea1be27c9c1e106dd3e460308f869f1f1b043d386b89f1b033c13b82c69f17248c49b820513193e26023804903351b1636280a88e5b1e5c3964f8783da08827c2c37708c60ec27c1c0491dfd3e060388003027d3dfe04482c51efb1aec7bdc7a90e153de60428401018d1c4638880a88dab1e5c36a4f778daa3dd63cb86c48e231b1c785813e8d431a8438846d18f4e1b427acc07101523d6435746e58efe1b9237ac7a70de91b863d486e08e531e9c3944f738dc23dc63d486c29edf1b943bf873a9edb1bac0e846d78dae1dfc37d4f6b827e01c47b4c6d10f4e1aba366c7a90d993d9e06c8f5c9ecb1a8437e4f638f621de63d587789ec31bf405486a10d913d7e0f6821e9ebb0b147adc0a90e123d663d386c08f171ed430186a78d4e1e2a039c0df00e53b7676e86649dc319047704f278ba61a4a38dc41b0aee3c9a355c6ab0e353d5e2248f558e8a19a4354c6a90f451ab635687ac9ea7073426f4f518c8615bc3324f4f8c821a1a389c7ab0e251ab635687990cd13d3632783af08cd3d2e06284d49e93196431c83230ce519c631c86709e8f19043344f458e8611227a1c64d0d0d1c563d787149e8304ec1834f3f8c720c9c33947938f2618823a1c79f0e853cf632a86929e77131479946db8d521b6a79cc1e109fd1a963528719060d3cde31087510f3e1e4a39fc73f0e8f1ebc3a34f3586660cd417982669e670b9416980c69e6307f415c82669e5f194c796c13b08d13cae15a82668cdf18ac312846d0cdd3ca634186010f5a1ebc3c24f278cca3c9626e842b8f3a1e7c3ad4421884202cc2154f23803200b41ce41f383e607c419b4f2186660cdc04181f1056e099a78fc35306653c76042840907020fa278dcccd0786330278cc2c71e2f1bd43d387089e2b02bc05984ce9e27103c0e284ce8e3b1e9c38e4f118166030c0f243b380d60eca787c0e700e53c363978f0b8efe1b5a784c0b9017e00c20fac1f303ea18da783c06b08120eca782c65509993c0e20980c69e0306ec2674eff81ce3bf603280728ceb18e433a4efb89da3be620284289def0acc2f94ef589e619f2779c4e50cf93bae042837b1dd53bc620184d180d60de41da44cd89a2030c2664eef80ca100c1da4eed80ca03ac0394eeb88020f82774c40307653b9e33385271dcb1e6c3b1c7ab0ec53b8e2ab8ed09dc3199c76fc6851dbb1e6476dc7af0f593b6632286689daf04440ba4ed58c8e19a2769c43d087e00c2768c1f7056a08ba767c4af086a120a766c41b1635) (q (ReplayFast.packedGroup 6 0x1aac333505d810a020c82e515585aa0a42352c6a50f651aae35587a4a2a71d143d18ed4a2a312c4242514f8eca1eca8a6c5cd0c25452e029809a83f707ec0fe8636a29318dc0fe83368eb31d3c3ac84dea28f01ec14c86c89fb70fd41bb83b11fb60f5a8a2c3f906ee151c1d8514380fa0fdc3605141854e06cc362513f809e44f6071827d013544ee3248684a27303b489bc1b9018d44d607691338376031a898c411077144be1b383631c891eb63d68798a25b1414773512b88621212772cee50ccd14a62828528a2533b441235127a21a031c040833690a70e4c42951258c06448e35387a0a2431e6c3a084489f633ec4242511f81de0384679511d84d6094a88dc0350115446623f83d2a22f0f2c6d6511580aa04ba889c557045d41560d49054a223404c35e510f89da108a886c083056e031a7bbc05f1eed3f0607b817d02bf06a40af8fc102813f367e68252a21709bc884c1ed04a5441e28c865f0c6d441605980b10d1e17c2381c299058a1c0c1295103837a04240a650df8812437a880c585067e093c19850ff8c321a0a87ec28901c6026a87dc36b031e19f22e1c34d05da0cc225dc4bb0b861a0a87cc36f20a213fa87bc5030a4d43d62178448a1df10bc87750f389663eac878c4df0eba1eda877cfab08921d0c3d950ed85aa0dba875c3270ce943a6252867c8263129422c412d8262006409650e78b6a1a12872c4bf07c5438e21d8458a1c3168c33e50df87020eea86ec5ad0cf9436e39a877a874b16a430b439b873600741d250d986f60e7286bc4a10876116a86ac7410ec6149430d8446a1a710ec22f50d18c7619f2867c16f03354336170861086fb18c429a853300b20df41ce50cb84be0cda2c3c5b50b0d43262888598a18f07841b550c5867e0cca861c4a302de125a243c4b1090d3d1603c807d0e6210c47a28750a183169c33e50bf85c20dba85ec79b0cd142ee28a8513006142e621d8494a16f01f403d858685bb0b3416e50b58c4619f2859c5db0bb2031c857841f09f542c62ed80c6a15f077c0ec80c6a15b0d4c34b50ab8c4a1662854c25f0b35429e2888534a14b097c19850a383e2099a850c07d00f6422a84fc665213b1e743bd509b85aa0da284cc68d0665425e7dc90958ea2424e3ce8668a1230d4c349508f880a423620f80c6a11714142c4473188621222396c0610e621cb47b286c500160882844c07f01c2031a3b5c76b0a99421e0298098a10b06ec0778fe89e1b017c231878f1e1a050a044c17f0111420e14e8344a103145c2cc507f853a41f636486fd068941ee253819c9a2341ec63080cb1a2141ee06980cd183d41e60238098a0ef124476b5041811241040e841cf834a073a83ac1af060604fa81dc5a52075095613581eb04a90c4e0a483131dd141ce277867ca0e3182c21450078a3e401a2a9c47b099d153e2a785530c6d41be29e83b8a0db013c04c506b8c7a19f2834c4a90cf90c4e1858313070b0e141c186369ee701ec1518f729f933f241ce5067832219f2832c2890135418e2ec8690a0c30de47744f6d8da23db282fc5110a6541762e6859c9fdf019c7f7505b8c1a19f282cc0cb006a01c282bc0c50845415607e815ea0a70d4406350518562071c7f54f03838e3c0a827c0e91df941362f985f12097145c2cf50498b9e031a823c147208b00b41d9504383a2022c820c6bb0dd9408e2099022a07f0a6c2a085fb0b8d3c0e15f8f02a07b103c1dc503b8a22167a81cc103028d3e867d081d0a06f0de481ac40f0765408e3479022a067100c211503186f20eca817c5310cf940b61bc839ca05700bc1cf50298c7219f278cc29b0a8217ec78c8220a04f118c0a150258d823db2811c2bf0be51b3e01582148d3b1b3c34e5021861e407e0e1814aa03b1a3c26b501b851619f20fac1f5042940660258efca02f0afc7cec411018d095614c8f9d04a940563a68620a0271acc0384ff381ca026a7f6c37907413f9e7e680709fa303bc0f24fcb9ed201c27e4c37f06fa18da7e1c75d09b93e8e09784a903313e1e07784229f0b033c14d81e904ee087c384c6f50e120b127bfc6f71f2a095a18ec6f9043d0c6618c862f06393dd603b8f7e8f5f01dc7f347ab80c21eaa3d4c0611ee91e9e0248efc8f3f0a74164479780fa3f223cac2a71fa11e4e0318fa28f1f0fdc7c2478d83463fca3c1c06b1fd91e060d18fca8eff068c7e1476d85423e1a038c05d00e1057e03c815e843f018410f408d80ee0232047c077011d095603d825482c301e40b0416580f20592044c07701110f5603e83d48763018c1d8416380f2058a112c0610449088e03082228287017c0a1414180be050209fc05f027d0f4e03e83d2811701dc045425780f6095a1ebc07d07ad1d963cf87928ebf1e7c3b6474b8f3e1d2a38cc79f0e311cd63cf87648d371e5c34d46c18f4e1b02393c7a70e691b7639386dc8ebb1d7c3ae47538ebe1d4a3a6c75f0e991d163af87448efb1e343be476f8f1a1dba3b3c78d0ecd1a8e3d786a28eef1ebc3bb47258e4a1e0a3bac7250ee91d5e39287568eab1d543c047738eaa1dca378c77f0de11a663d486988de71ea437946218f2a1882351c78f0c41004e35180128d3b1a74009469b8d36004a34cc6990025073e069805d039d40460d582a30689403e02e81a101aa055401b8179039d3d7e0308f5ea013) (ReplayFast.packedGroup 6 0x35bc23387d5196a214c1de806519763a5622a91fe90a71f5423380651ade32d4668484990a6212265ac065004600541e183bf111232d23eac4671ade01ac0328023002a32fc3ea83c9111232c23eac46700ca01ac6624467826a35bc035806900ce3a541e583cd0782484c2368eb91d6238ac6d984eb1bea034c0a981a30fca1f4c32286650f323b6c3a38467086a1f5426087e9242e1a1a75cc06b09d23ae274acd6f026a3a54274921308aa01ac90d8e91078e3a7a90dc06b078a48561e78e96a427007c00a812e9d2b01ac00f801524263a5422a812ea4270f1c90984551d49484e75291ff804600541ce488d9f423f12444c455073904d68ff813490df32941df8c98826b484c09a888d078a0f1c43792151111223609a91d1111a019490d88890ade335290dc0bf017602b4035806523c2135466a91c908523c6a437c3af10dd484e8ff806b00ca330490980bf015a01ac74983cb2439484e6b780bf015a108c0118015073a11540358065198246d675783cf1d6d35be0358065236a30ac6b78d6b24070f3c6b84d6fa36a04d40358d6f017e02ec0568d711ada13a48e8888d085215bc9098888a36b02fc05691b5078a0f1c6be8d7b1afe47162748422a36b019461991b523a211dc61851b580ca30c427491f1185d158633286a30f3104d605f80ad00ca13649008561026a108c617413589b21584900806b00ca04d48e98cbe9ea30efc65a45498fca19a47a8866b0c7e1f7c2ba91c48a8b143c29a4135817e02b42b08423240201946668065240247449018cb5077e334207fc29b00b61b0c36491b50d323d942a4854501fe040410f86a3026a1e6433287e4a4331cdc37b5217854e3daa90ac0bf015a3b0c7639215085115862b09201017e02b4035921724320f3490d921d88463aba90dd1d100d6480c8e98e90a43301ac8e98eb2a42f480405f80ad07820f1c90b84231d3d485e8e8856124060f1c05f80ad2402108c7614561a40202fc0568561078e108c6bd5215817e02ec909d1c909a9158690080bf015a01ac909455d8ac218ac2ae5213884635aa908ce6b078e39fa907cd9b02a6377a904d209079a0f0473752099cb20f1c7314dc5a0b6092a684c0ad002a02620becd091b8a05f46874d0982fe05e46845201a4120f3c90091d100d611dc75b520d80d6019c6c381511a71482e3208682a41301ac900806523fe3302903c1e9236948068e89200a40b008c00a85a9073d480e22a8478a40301941e183c508ee33528e4c65b239147fe8e88476a3fb19f48fbc0bf004647da8fdc37707a547e6250867ca3ef168c1f151f5a3b6326a8f9c06b00ca326c1e18ca4a3e301ac0328c35078630aa8f7c06b00ce019462683c3188547b6035806518d20f0c62f51eb8b5214ca8f4c5030a49479e16d836ea3cb01ac8f283c5079635928f2c06b00ca3dc661583bd185134d603380651a6904d609b81351ee1476e1e283cb1cb1475632c83230ce1474619391d500ca19c48ed91d1078a0f0c66b51e3823a112a10ecfc50d5e087436051db817e02ec8ed51e180ca334a8edc65509a947568e691db23a934d66948d35184e019c0328d83829e30fa69ac0671a52019462d4d299a6a054c0aa8d289a6b34d40a88d82a3bf089436b8142a3bb311c0a78c2ea3b702fc05d84d4a3b305446cf51d5864e47528ebc3c71bf1475605f80ad084639e28e9c0ad017e108a8e8c06b1cd93f0e7e187b6a39f196433851cd8caa45fa8e5c4a302de065a6f5c3031bd534be0a981551a5d472603580690ba615828e3d1bf074147168df87dc8fdb0d4c1b647c58fda1f128e1c4a30cf947063ef83af0fa546fe0358069237b143c2af51bb878239728dcc6550ce11cfe21791b70e7e3cba8dbc11d21e9420e0d29082a36b0a6c3d551b385da0cca8d8c1bd028d46be0f491ad8552088222ec01d004600a40178ed308b946ae20883baa35302cc058868f0be9469e1bd83e0a34b03e40be8160a347197434951a188fe05921a5c1b305560d2a8cfc1a901fa050a8cec05f03621b228cdc2a104490b0e03e857f03da1eac110876d0dfe0b0c39285c6a33310342c8838907c5465e857918691db0c841b547f5828e0c7a3e7c7cf0fea22ac08e89628feb046408f88ec8f9f232c49a811b14b11f163de87cf023e1f123f6d1970fda04743fa51978236046441251958f361d8c29251938caa3cfa8c8c5d30cb61a428c7c6430cc9463630e82faa3170e4c8c4c5050a49461e25384faa30b19741aa8694a30715cc8c0c39321a945fe1938670a2fb19ec8bdc199032e013c04d50d98a6a14cc02c90d8890712c4241504b810a020c82551798582180a8bbcc7b1c2a0f0470b51759c1e38642bf8e22a2e71c4c17d5171823643d2793c65b1e4d45be32b8670a2db3b6c342516b895a16c434b505d8b464172310c62122d31d14223516785c2185a8b2c59f0b42168c2f951638b621a12414c49f1051205609d8814a2c30844146515980fe020c16d91588ff301fc04087f88b9317243aa86c8a2bf14142934829810a020426084988ff3129c0f081988fa310c422447c7810a0204250915c8f831f043fc87c7023e1f423fcc11b023220a23e0c7c10fde04743fc4f418ca63d027d1c07f004a005c0408fa30329457621d849aa2b719ec0cc51598b560a428abc67b22ab020c03f91548d57))) (q (q (ReplayFast.packedGroup 6 0x1ac0338c43034603dc0a781410daa1bbc056801501b621ec0e8479589b648022c5c17f019a022a20bc06b00ca33040338c4301ee02fc05687bb082e108c65f441780ca01ac0338c4306c632ac0d7806918fe0d9c64a829b0606050c36c86fd069219fc2c580dd082e3e7c3ca807718ae061460e441780ca01ac5cf80bf01760fc420b83ed0832330c65e888b09a6122c8fe47bb80ca01ac0338c4301ee33040f0858b80d201ac0328c7f00ce310c05d80ad1ffe0794661836706c613d40d88c95195632fc14d80dd06060fc43dd8f9e8273019403581391981086e0118015094a0e7209cc06500d61f7465f87d50082019c62180f719362e7c01180150f9604ec0a7813918be13c42758cc30cfa162c2d6839f0435162e1f8806900d6019463f8d6d0b160a6c153912e8b173924034806b00ca31fc05e805b004202a436286e50e421be47af8c8d04ce163c2c58cbd198e46841a58c57065a32aa724c0bd00d60194010807b00fa323465e858f04cd35b6056806b00ca0054068809b183921ee0bb817f0132307243cc17f20851f763ea806500d6019c62180410fba317c437c14f0f951f76032806b09ea33023eac06500d6326c032806b19820c9c23b4041817e02b402084231ada1f7410d445398ba318c161c3bd18bd086e0358065026a086c65841359ea232ec1de8cd080831f746b687d500d6019402081351962317c27a821b997e0f24662413580ca04d462e84f51ea232ea09ac065026a13d41df8c68826b0efc1de806519a101063ee8d6d00d60194020886f1935010672487dd1ada1f5409a806b00ca086c229804119620b0c662484998523072161c06500d60f2465f81a70cfa02f403580650042489c30685a30b56181c8fb8c9504ce331c65e829b191a0ffc2a082c280831f546b687dd08a604d40e48e49095a01ac03491e509f6212423680411d22150c231887510f615742bb860710f101063ea87dd043635b42298135095a072427d8041185302fc0568eb1084901063ee806500823082424c135095a07243ea8d6d0fba114c8f284fb00ca484c61480bf015a10942d4884888a7007c00a84ef094a129c0958452a3cb1f7410d867c9f430ef46234f5187863d42229c06523ca30ba10dc065003e005431e812f172903fe891860080831f743ea8065003e0054020846d025e30d2020cd6d0fba019465d80cd00ee04d43ea8d6d0fba39240d38e9108c60fec032805b06e60104229823d192e0a6c36580ff0e66086a229c3bd017e02b40348065174a30d4668824708a6416c2124e9180ce019462083bf189939263ee8d6d00d601a40328c7f18fa0efc6424d7b86061dfa6b2c1531f4201c2229c01f002a114c09584a708f11f763ee83cd1af635940358d709acb1f7401d83cd079635ec3ea813500d6019c00f80151b723acc0d891d30fc613646fd80d302a601c435a86f103a205dc094408d84ee02323f1c4f523a51f766bd8d6d00d61f743efd2151d211f7605f80ad084601ac6b68d7b0faa35940338da9003e005427a8ded02a639243ee87e508da04ba3eec56f0aee15d43ef87e30fba47c62d48e978a1e14ca724cd6d1af601ac74b4e2788c61f4a6bdc3c7078a0f0409a83fb1ada1f5405f80ad00d2019c02d8e9f180236bc7138423084a06c423184f509de37c40a987b90006416c7244d6d8faa04d405f80ad00ce008c00a8d6d073a11548f883c5078e34cc6bd8463084613d43e981531a7d47c60328023002a0e7422a8451111247c49168c2ea407114491d421b8762003c10d8f9e9d2b21e4902867c9adb01ac0328d6d1d2a35ac9018c2a9d2b3a543ea4eb98b76152a72ac6a90cd535b63ea8853a3a613bc91c47d59caa008c00f80150faa129c252839d0256214a3ead1d30fa9214e0358065186235b41e08d668fab39540358023002a489490e88531d5e0f2c3ea8e929cab119c033923d245e0f1c6e081351d7248f48e9922f07820f1c92092351d463954914923f1dea054c700524180d248e4712522fa47a01ac917523f87f6016c0d884630f76000e06a829b0d823ddc357800300e148f6035806519822e8c66a83bf245a32da91dc8890cf948e6444922ca4670f1c6be522580d648946b683c51af148960328c309d73019475c8ca100d6484290ec06b00ca48c490e4eb99d7204d2911c46310f215dc43d4eb79d260f3475b521f87820f1c7514eb9895a0d9c27c8d6fa3a6119a429c06b00ca3302233d21f2462488a09acd6f026a119c75c9225078a0f0491988531d42139474d52339d7248942339232a46f07b43d55233878248d49199230a46b22245ff5233878e0f0433e92291d4548c61e383c51d8548962338eb900d646d409a84671d72489403584e5245f301475b83cd245a3a4a7c8c2a11f2148b6914867ca457485c7175229817e02b49028424a44f02b405f8424a44b01ac75a522380d646d2910c1af1ed53ae62338eb9243f01ac032921d9e3633528f0c7ad1f653ae609a84671d72478290dc0ad017e10949028ef29d7302b405f842509ca01945d1806b198219f466a9205077e32da758c0151fe61ebe2d5867c875b0a6c0f482770f5e02341d686bd0df2088265ac5dd0d25222601180150c7a18ec1d04853804600543eac4570739119e09a8d6f00d60194011801508ce1f542748cc319ae0efc4448cb88fab) (ReplayFast.packedGroup 6 0x1040338065002a02ec5cb907324523a42020c06700ca00540208135a3de311a020c0bb002a019c1e283c71b7d005605d813507820f141e380151d3e086c3f18041026a054405d821b0756010409a815101760f1c1e08037002a086c07b84e908ce37c209ac0410176086c00a8139029e019409a84150fc611941df8c5c8273086c05d813907571f2c23b4139802a086c05d8065026a1f4c274846319720efc66b405b8862111a00ac05b043604e405d80410f7a00540a891ff0756119403283ad240a48a4631847709d6488c66743ab8cda2224228846d23a2118c1d5887308ca15cc74a446580ca33443f18c68875702fc056806900ca46fc211887519a2150c6414015843602ec1d5801508da1f2a00ac13904360eac33680bb004600543e243ab8f7a016c23287d90a920eac3d147bd84361ef426c84770f7a1364020814f01761f2e71391d08f8b471c8e047bd8082053c3ec8465843602ec0358069004600541ce839f08da1f4c8e087e508c611942ae91bf0b62196c3f487bb8d5a1a0a02dc04110de016a18ec03d10f1016e05d83c3078a086c02d8889015a01940118015073a0e7c228867d0b5a026c610405b8176086c0208139007a47fc2288889004600543dd83670cfa1f2c1cf80d107860f14034806500b614c46428c97063a31da3ddc3c523d90eb690191fe863b07a414d808d075a1af409b831c8aa713a42a947b9892605d23cac4d908451e360d180d91eed1c1e36c86fd210513961298707228d119e06983a91f96086475243a991120ea210dc0bb243a086c05d83c707823a8c05d8d6f0082086c0a88e2708ce0f0491a921a88cf02ec1e0923507523a821d5c75d09c1086e1d5806508ce2e8c05d84e500ca319405d8ccd077a1e5465b87d9043613fa272c3a9196e0efc66a4467817648741d580bb017e02b4211806509da389c66943ab80ca02ec020814f18ca0eac65b83bd199a04548e984f308c21ef21d5c0bb00ca01040a78c65243a01945d1922909c904e6020806502720eac23381511941119e1d580671b410eae0208115027234d403280bb00ce0eac61f83c50fc647621d5c065027201040a881151a6a1f8c233413980ca04e41d58467a3e6327a1d5c0bf015a108c0328067027230fc05d87d31942118c2748ca2875348a405f80ad0846086c33e4139817602fc056806b078a0f1c09c80d3242239ec3dd8de68273010401b807101760f1c1e280bf015a01ac90492111cf61eec35786d10d62010401b80bb022a01a4033805b0f720ea44298de51b423874424878d034603dc73a83f506ee04e21d4c04100ce1ee435786d10d6202ec1e2803700d2016c6f18d9f1c361e340d180f702820ea41d5813982721a6210cc1b108c6050209cc2190d8102ee3e2813900d6119c05d80bf015a39bc1e787bb1cd11f160358e6b08cf02ec035836708ce393423387c5017601043ee8138841309d410447dd8fba045403591b51092054406a80bf015a01ac034805b1c5a3aa414d8f9b0d5e443c3ef8eb49093008c00a8eeb21ae0e723efc1b122851f7603580671b69119e020813901761f8c23347d5836204fa233c36708ce05441b1846700d601a43ea8e2f1d66393c746829b01ae48823eac06b00d20f3c7158e4b1d160a6c06a922088cf01ac03384668f8b02ec09c806b1d6e1f8c22247bd83c21f123ddc4f50845139605f80ad1dea108a222c7df07960f34759417d847a14d2091c3cd17f502ee09c804100d602ec6f081231bba05f46fd806b179a02fc05683cf1bee37d43ea842282fb01ac01b8d0f019605f422286bd011511160358d0f0196045490687ba82fb01ac68780cb00ce361c0348dd7022a483401b817d088a37a40d79216888b01ac1968ddb088a09cc11e8dd2888b01a40358dd703da0a840658fe704a5048e020806b00ce02ec6c380f700d2375c08a8139241a3e6c14d86af0e021b4483a8de902461114687817d065a442c6ed4445808204e405d806b024605dc08a920d00d2375c7cd86b70d420a6c06a80ad002a3f7c04b412380d6019c6c380f7022a48340348dd71f361ac43668037024611148ff8ded079a37ea233cdb3079e36e205dc0bb0f2a04e41e787bd0082034c01b84e508cd1e5626c879488cf01ac0338db881771ef405d81390082019c0358db3034603dc0aa80d3006e119c0388d650d6213643668123088a11c23dec0bb027201040aa80d3015a01ac0348067002a05dc0bf81790fba38ac6d98d1f1ba2068c04b82690f7a3e5c13e8e091c7a3f140f482a11f991ef6033806b1b6601a47158e4b0f7a3e6c7b586af1d161c0419691091c791f76020817702720f3c0bf806b1a1234823dec06b05360a9c1508e45065a38d2272c1a31ac9105e0d180d31ac902ee20b81a300ce01ac0d38db7178e04e40208155022a474c27280bb185206743de4417817e02b420b84228f7700dc8094417827201040aa80d3006e1eec20b47d589de30a23ddd0130ddd105e26c81390082055406981d1017702ec0bb801f00d6010409c841702fa05d424f817f0f7648a468c83cd1a411eee0358bb50cf9105e0bb8d08827301ac032804100ce2e7c64d8c4301ee04e4660841718be053c0d181410daa1bbc3ea87bb197e13bc3ee80cd10911f7627784d900ca01ac0338c430346053c5cf81d102fe21223ddc4d900ca)) (q (ReplayFast.packedGroup 6 0x496e78683e4a4b300bc1335257a12a48341f4525584ce0cc204bc0e1012d494e08d88d4a4a3188c3128558a4970b9c19b492f93420cf4497524786a647dc2d580850d2e222c20685db1842031a7e5c6551d2a3f2c34883e323320e1c24b832b0c6d311e1a9888a8e33491c19c92470e3216ac623924aa49f0b8430a524d85da170c1a686590646119418d524b8b56492619d8918a48f1c642d58c47248e0cf449652478e3216ac4cf524589661a0a623c67b1906311a921c33d126d490619e8934a47f0ebc2b786690f421dbc2a54fa98a06190c7d4523d85d21944351523b85c6185a91cc2370ce148d628585c11f3548c617083689f773eec30b522f85c6031a916c575231548a632a869093cf279c19c8a5ca44f10542d88612a44b0ce449452238c5e45fa61fc4a3187d484690683e2992f142c2e085829907320c64b8d652421488619c89e6a4370ce448d47198e32486c7a8921f925a487619c891892430ce4490521b8e32485619d921290bb197c42e49ab867a26aa909c33d133d48460b7812f03354836200840d0c1d320e015802d1905482602880988e331c647a882d723ff0a3c1488617041e039404c47198e320b5c78683e3071243627f3c49f0cf93c362008fe68e333c3416d871910e647fa38cd2091e1a1c641278f5107a2483419d8956a41b422c19d877b0f3a256c7a3895ca4133c3438c8f51240b0cec4a94f0d86a63c3434a848f10bd1c665238719147d480e2d886108e331c64525520188020f8a38cc3d1049e422c3be87b514a21c645279029093e29149008873149148062e086490d0612cc520471987a215d438c51ff8c2e184420086c6a3fb0b5c30b51f385da441a1c0c38108120f8a8f7c63506653d46251816f1ea147b6108828e9dbb0dec76e51e58c5e0cda445c88b0d29476619881bf02e91fde19d87f6a3a7047c7a251c7810a3b4c22c845b06f647060928030a36b4194770494b8c8e252a8d9ced5147934260428031025234228d8c2d70c2910ae26f842b0cc946b6257871a96c312cc5b0519b803a0dec8cd51a38c82424a8d0c3210631466e22f9195820a04a28c7c02d003a04ba8a3c11d017f0ba417d4023804602fa7abc11d1ead450e16b8294a28312e4533513982ce066205fc0bf07d144be0778198a227142c32185608e8b1d143b4510f8cb6158a84ac38906f614ca831c641212a418a79bc56b231d187e2858f368893187c2244ea586a63a92885c15d22130d348d950db881a17c2864c79b0cd5429e19f815d0665424628790789d6f0b5475b50838c9216ec34150798cae156283bc5b50b822d6a59ec4b109662cf2459c11f023a22ca832c5b50b822a52831c43109053f2e32a90628e3314147e5918a8c3b187438c50438b82119a820c0590741404e1ad91b29fcf10343094fdf85b20a527e6c42b0cd53f2e86d85888f5b1eb43344f9b875e152a7bac5b50ae2119a7b9c1f10a713dae16a82949ea3125c313867c9e6316d47704f2b8d5a3eaa6afc5870b6a356e3be87b50d0935466a88d5f0d02356a78dc5bb22753c3685a86949dbb084429c4eb9a1b6149a75bc21105293ac615c86149d530ae43084ea58d2e1a5432d87e29d2b195434a4e918676261a73ac1c9067e0db2727c6410c8e28f2726c015018d392e06690409c9306ac7b94e45819e3dd2033c56700cd0c76066831c9c7b192475c4e3580c24502717c1b11e191f1607587a6827310543e2408d8b4e04e201fc03f011938b61e38f509c4f487c75b4e09835a46826fbc2b12271057e07e815e811300f4044479f81b21e7a3cbc3f50f2d1e4e15287928f1f018c3c74c77894631da43ac4a110e91ee60e087b88b1700f42c54ded836e051a6f4c109236137962b290f69bbb0af48894ddb8b52429a6d6c0e520c935be2d290c89adb070483b45938b263cc26b2cc21192e026a69ac051042934661f283e3087634261bd845e992f006c00e8c8384ce03141f14c7782de1262623c67b187f05bc24b8c298c6a0cda610c0b10166099c01783e2979b104c5e3c2b9018d212e425882297170cfc7d6488b8c5e0cc2444c2c106d921ee8db86a91db121e60f0918690eb05bc2a6485f8c5e3c7a425c84b0b5a21d2425c8551096217c43ac339101d217e2d5885e90bb0bb418d484b8672212c2d3880e90970ce42b9880f10ba42843bd877d0f3a1ed419d87f305aa212c335886090970c9c1b783691096078419f88751f56213a43ac35310cd21ce32b917e90df196c848485386aa468a424c5110b4a14d23f4c153242d1f9630291230cd51f8e20682b90b2a17ba3efc413038e1a3c26947dd83da466a3ecc33b067a26ba3e9c4a508b51f2e2b9856d0aee2e2a3e2c3c50889187630e8f1a8f7b0cdc13d8f208e33335430ed231236917b60f482a7043d17ae06f90788a9b10ec24b45498a3600c2233c6411dba1a0a232c1f71e550eb60848fa48757129c3d743a983de08ba10dc5eb018a17b209cc25f051d04d62dd86850f661c643af83050c3a153205dc04d1df9019e3218503232a199a020c5472359005602080150176019c09a83c11b5a0f141d48dbc826b019c0328c488083010400a80bb026a0f1c1e28067017e02b42118dbe826b019400a80670082474c09a4041802a02ec020813907820f1c10d84ef00ce19f49148dae8437019c4448bc48273) (ReplayFast.packedGroup 6 0xbd485692bb1e124b3478080bd245146b683c84a9251614348d652d586660cd404192b8a35b4b148d692d3867227628d6c33913ae27344d989cb0c8e46b2968c08101060cd205ec0bd237e17ba967c4131e014b3695c8031259705ac4df52c5a02605ac809925902ce051a95fca071f7227e295dd0ad033a065c8a5816b015a00c295cc2f305ea00c2856c08100fe066a782c4a925164ae495d84ad25963c148e892c5253e4afc254845f024e049405c840b081e3c24856838aa5974b14964c4a9254d4ade19a833301064ada962d2bb25160d4c95752bba5164aec962485f90be4aa2963c35306d54b1625492a725164b0e31692a8a5830ab413352bf9e02133c7d192bd8382139295dc65525514ae621d87c710ea05bc264849b07c600bc4df92b78c5e4ad61a98f35066a4ace15c8692957719143238abaa5630e2c018525985da0d6c32e9259063d4abe31a862d06660704956c4cf2557104c34945938662164c31b52a986a61a52953c47708b14a2e254928b254b10ec3e3887502de126c20584e509a93f0e2da864d1f854a8e1bd83e2a54316d4905529f8c760bcc28a8636a53b0ce4508528ba51649e294dc2330ce14a463258fc39f861a0a89dc71b13ad440628585c1220244ea945d277251641e42588587067249f44eb85b513b249344e589b30c9610d434187b30e963cbc45b528ba0f2161c92fd25f24ef0ce44e6525f8c8212c438d924f8672275a91cc1dd06d9484e32f822b0a1e156a906c339140947062d49028a33718b42268f3e8feb0d3417687f4a15b12a431885150a26470422f50798672273a7e5c42d08b13c768928fb29d4b157c2ad8da388220eca2c3c4a90a1b16a486844e58182071c79a44bb883615dc07fc0ff1f650d0e2da864d1f663b843cd87a10f320d041a187790d4e3b6c2c385830c06180425d850d01ba13926b2c4a31aca066a64bc1150392065a1c4c3890a65320e2518c83187d2d863a8874b1e5d2b7e09d83271b4526ae1bd83e692df0ce450f49398672280a492c74b0ea10e1e19c83868f4b3a9462347198c82191c56f4387943e3edc51140238046493a098c7a51da90406492813080471c642508875004618f433e85ab020204c64d58938820318f4250867d0b5621d449240238e32008c08084a508da13dc200927307c610ec1bd81308203040401183e507ce00741c3802f08021034943920d0b56085406283891e3a41e4942822f251924d619c89ee8b8b12c45b0410180461c6431e84a11f961c642508875004610ec24b919b07020f8c200840d0202195c2ae92390c29040638c843b0942125c43a919b07c610042069287241a16ac1e88875020217145288935125a29248c584b3067a268a49aca812426299a2e2c87524f2171419d8955231612cc19c891c8b8b0cec4b79213130904064908a9314fe2a2c53484b32315008e38c89350046040493983e7005e00b400e83870b8904060808a4f126a0f942068401236224d438c8c9707ce12a40178023003a497a64bc10124492da625c84b116d1040649a83e5081a42b449a83e7070e0074016802f07ca100408080230e32171493b83e5018a0f9c017840d080246c41c4802d01863c7404283d102ea3cd464b833f25224a2c921d24313514a464d8833d127d49de254925f88ee471a92cc4650661495e0828336a13f3bf41264c97a4ee26fe19b8333056e099a080c93500461c641f283e708021034017802d003a0e1c8d885c524b204022e2c4a510f23422080c3e7005e0f940628401081a46c413385c306f60e241c3837124ae3c7431e83d1253a12a422f867d022a212c8d88c970a0a46c419c925f0c82427c334879b0f321e7438987790e2a422c2c185c5137e0ba43c882fb0406081c12987050df23e44184805f02021a6a4dfc9bf13724a6c4dd525fa362276a64bd25f0c8219a419c879b0f3a27fc50587792522325c317855914294a761f283e7005e0e1c00e802d0046342433d920ca53749dc94852478c660cc27dacfb50cd124d638c863d094221d433e85ab126a491c931c7d91279491e49a8719094218f433e85ab10ea489619d9224a427192c28285c1192e0ebc2b4877b0ebe152a49ac7190876128424b81710c7a19f492385a90b5621d494d9213122e24fc49a83d124c5484e94d8719094218f433e85ab24254a6e38c863d094219f42d58875243b0cec90e52998a2a083429a52978c7a16ac8fc5295894210ec02c929380aa117a948c4b10ea21ecc24390a7a14e3d3a947c5a921294a3619382e104894a2e2e08c971ec644ea944c33913d94a1e2d4860ea50b18e417686590c6d3dce7b98266a4c715d4931509f8c82159c84f8c96a5073c947d9528185ea0cc2772cee52311462e64b8f6324dd45a61c98769a31645a43b452578b52495a490c33b124149661a98697111610342ed925907d149fe19d8922924b0ce419d8924a4fb0ce44ea527b8672285293cc33913b51c6638c924f87ca1004206924ea4ef18bc2ac4f738a2a3dca507c339141d49d6501833914ed2a7654e83391445288619c8a20a4e710041f252718f6e49be2e086490d0549b619c8a06a4d70ba43c890bca4d30ce44fe52678cd248b63cd87632459499619c89fe90bb08ac42e52638a0a3ecc3cd87630ef2149c138908aa4c30ce4509525f8672286a92ec3391411)))) (q (q (q (ReplayFast.packedGroup 6 0x12c49788a3709b91cfe926874d249a2a6419c873f09623a0c4db864d146d3a0e258864b146d1cfe31c85af20d21cfa54cd24d25e212c48328a37864e488c17081c906d20cfc467d0f10d0d1d6e881814900560bd44df474d953a141497b8a51067227ec4e388c3086a0ba432990151e5d17e619c89f513822b7c45e44dd89624bc454c8a6b146e3494467874d0e9604ec3db875b09ba1a0c2fc8dc28e7f12c4926906506721cfc2da832710e6086c74152f980aa1b3a39fc9f7138622fc39f89e8a0cb12c41938873043641947414f999f32457a97bc4af235a0ce44fd52f5a1de49de93b8a42a1e7483453c4f059fea0ce478250efa4fa05bc25188370c6a10ec339c673137d29765358a5d192f43cc64b90eea1ff0ce450e4eb995420ce4513496fa1fe16123acc7591d9d09d64b78a9884db1414301826d04ea3ae497752f38c96193455e4ff589623fd2978c64b0c9a28ba47bc4b1096623da6adcd5b25df14142c25149a29226fa41bc4a302de430c24d84e5106d4b8e193836a924b12bc7dc8469924a11a2953c40b099d3e760358f9ca4fb4adc0b792a6a25749f4895515d895205bc8ae4c83886a2d862578b611f7119ce00d802b25c5187e0cb81990ac7013c09740bd8c3e4bb405e8c830ac6128c814816f09ca02f426a80b9018a02cc2058f3522fa126c1b1862d08e219ca976c16f256d3b7e76f86689843128c0b7835106c619f48be80b31842135463b52eb8c8a425a974c0c30845187e30f92a70ac54b9e06282b924dd4b960b38413099d49be2678696a2a3196c34944278186109a7e1c9251d9d3dce20583e48c3f187c7b946ad8b6a3c7230fc61f017a29148ea8a511456290c52584b10d5a293420d8fc28d5b12c45258a3f0d5a4b940ae8a4924de454294fc4710ce9187e05e861f02de320c94f84a302de18d417a849b08160f8c00e92e3825e038293ec7510e86016a911c327217d187e05e92e320f2473493e88730c3e0574911929e8c3f475419c89c91366276c4e6915108621934174861f13a54b962d4865723e24ad62a292b50ce14b86070805303354b7e21a84af1e5d4a7e94f89bf1e42006c017839d0a6d4ad602c850f073a0de4119855ea4e318bc338526f8ea649c28b9d1730f611ab62d492232569158e9718a4f1ee605bc95b80bd1ee64b7c9718c83095a158c52592e114a1158e0b7929f09462a8432086ad15323d3c937920b067e158c54a52e3a5c64b4a2b1c335066616c423286350c5e158c1c0849aa5c702f47b9816f256e320c256910925be0ce44ea89d71366191c33487991db64a844ed52e1a5421ecc3ce85771f654ade1a992b6a5bf128c28652dd88160f8a641c16f0946320c24c469d85d61a7409052db83ba0b7c1b647d1823a1f4296cc2270abd492e0f5869b0e0a094a8b5c1f12581454e2878536a227093c92550938b521512821c5a90a753dce8498a4f212602f43368a4525b2290c2188a4b1456191c8218a5106a619a43d086a71ee6293420d85770e3645ac3004f7386a6292c2d4850d1e4e29242b7911305ce0ccc19881871ee60ab41b650438c8e12c438d8a4d22a6016c1c691f1149215bc82152d9a12602f451f513b9daa28b2849c66d21264b6483c833913b20ce44e68339086226cc4ea82e90c8e0d4c334879b0f22142c4e9865b1e4e4aa4256913aa5b302f496c5093817a4b6483c833913b20ce44e68431067226cc4ed89d505d2191c83184b1212619a43d9879b0d0615f43c84f559eaa016a96cc33913913c9679286688cdb0c8433640e1832e066c070809a8cdb170c232910902d619b296bc5b50c013dce7b98267259b006c017839ca57b013412352b5a53e3c8429a515188624542957c33913c104d63268134860b0ba43238304a53f18cc28a89be89cb02d427251c1a5720cc2130c02103fe098406350ad8766157256dc6410c8e190c56d4e51a21219b61a6816704f3051c18c40bda55e09e472892a704f212a495791c1084239441cc8397017a13345228a4d235a106c8e88ec1089a115485692cd253e19b473c52af8952143421080bd148a11dc526841b1d86293c2bb8a4c9ca312a421d887502de126c20592a284f309e47288655255e1f1c0b792b4a5770f046d952af84f23944953c65506a64aa479e8413099e02d495e4e518952394421d92a69ca312a472892a69a4b29ac4678a371a4a10d47974e519ca209e2952c50b0b661612945c6470c8a28ba728c62d06a64abc9544d2594ee12bc535427989524a9413c483788161352296c55f0ab208a42f84279a51620dc05e84a9238229148d691d1099a1084296845f024e293420d8e9d079a333c0398efd01d234947288279133d14b631886350a6e3c84040852ca51702f42548837238229148d684cd0842293420d8ec4a35b3c1453e84af14e13c1625984b114c920de2548f05095220dc9534f058c6a4a9a41bc631106e14dc0ae8f20906f3c2431a86310c5a02f42c38a4f1e0a14dc7908081106e3b645364f05948a3c1419f8333030614dc8cdc36b047a0db241bcf370a5a46fc41b4f09895211dc230452d841a14b2782c7991db61e6c3a78f0514ca3eac53e4f059f722902296c2131da502f6254928b1e0a02f421d887502de1324951849a817b3c141cc839709524a2c286863b235a195433e852d2326466c31b8455253e) (ReplayFast.packedGroup 6 0x29ec25784350f221d2479788d28a9305bc95b883680cf019c4ff8a0f0a921414033883b0d1a27fc46789b70b864424962824f08ca059c3fa863f0cbe26ec4f889fd1426283425c85c10b121a0a4ddc33913fd26de282833913e227f44dd88c9886a0baa2a4c9ff00ce137494e45198a32152241dc9ff00ce283c41d882f13fe019c46492af0c8219a419c8a37136e27c2464c01313fe019c930483b802620dc313842d105e019c0b79109066e093c199833f1e42128c28289ff05d62b3c41d8fb30ae223245664a118a364b624ffc067148926e60b78332936f10c425c8a328e0b0e347e5469b895a1a5a033c9ff00ce20bc34d87050962190419c89f5086a094a382c69b13fe019c4178339144624d44fa469b93fe019c4178a5509623dd4467833913721a6c21a89f7142226da34dc64104a728cc33442078a0a160c845824f054a0cc419f830503da094c38286f90d363e44103856721ed295628289ff00ce20bc19c8a5513f610d44ee910b25d5295649a89ca827b16d409e49ff80ce20bc4ff8a3094671e6c3cc874f1db6429c2424a3194d619143348a6b08f61e6c3cc874f0e8e3ee48858d24926b191449a49ff80ce20bc4ff84b11eea233c4dc84b10c8228065008a39145f27bc3344a0189622804508c9ef1da9280653688d1086a40524ffc067105e27fc884815d258a4bac53849ff80ce20bc94589ff145e28f449ac9351e3d27fe417928b00ce27fc46a8f1f02ba425c52048d594e223548d984351ac927fe23d84ad235a0d4c76a869706621e6c2d8824f0ef24bba4f7c7990f463b6c3ae8f4f09be0cfc0e48f609373170c23283211ca124d60ae9096924b19043d64469853a03747ae4067905e11a43468a4303f6019a39fc321246107ee93a864106723fd44f78f75140a19a417087990f463b6c3ae8fab1cea137a033c4690d1a290c92e882f08d21a345218f1f06a64b140b383310e7e4b9c1339275049e12a431e8505067226e41758669085a1e6c0fd87790cb64bbc50085b300ce28141c682e108be060c1b64469905e233c2348925148627fc2e1910908ca059c3fa865f24ea0ce47fa8935140127fe93a85050672277c4dc89ef085e0baa49ac5c10ace119a492c82f08d205bc7908333066e249400988370c4e0cfc2168339126a27d47d591a30f6524d6251824f067e05bc884850510760bac7d985711192270a492c16f049e0cfc251864114ba19a441dc79b0f321de476d908b1e9e0f4425684988d1b05bc199863d087621d441b868d22911cfe3228647157111a64178013107624d439f910902ce05742e18465069a233c2348a09086246843fa89fb026618fc49244698e7e44240b3815d0b8611941a688cf067229f421891a10fea46b453881330c7e11a239fca9d0a0a27842ba83390e7e29f24f0ca090862277249ac013107605bc19983371e422a7400988370c4e10b449a916893bb26c417589c6926b004c41785711d72232623282e11842091241dc0132512298a417c4dd13b20ce426e8a4e8ecb18d441b40fb81f627aa2c4cf630b09004e05e80131416162400980bd256e05740b792c50eca27fc4de8647212e27ca416c5d915bd1d963b28ac725d62af23b2c6470e9a425c3adc33914d11c9e322864715791a764f1833914b1162600984dd017a286419c8a90888f037438142ffa45a3b5209ec571027909c62e991910c224144307426d8e4e1ae209ec26d0f0e1d8c3bc915f04e24bba07dc33914c1004e0098a67258a004c07d813d085e0bfc22383391375111e1758505141d0bfe07d842f256e05bc9628013027a2aec881815d06a613745418a731466141423988c902763b646d384690f3612b43c8888b05fe11946cb413d89ba284419c8a8681f7004c4f0833914ad004e96292b702de277409e801301f6111c19c89f4888f141449a843105d60ce44db42eb8c8e49aa07dd2b702de0574322909724ea10bc322850524d60ce44dc4013a58a4adc0b7815d06a64a2c0098a6b14ca141421890bd0e9e1de43c8848505ce12b41988697049e16c42c24013a12e29dc5188505085e0d4c416882f1daa1e6c3a087790f2243d422382e705d603ec1c883950662004c127873d0b0a16241fc83d2827b277496292b702de057426e8177027a1a7419c89f88d3b10bc34e850514411a7619c92bf0eb6271209eca6f14f620f441d8a9b147610bc2578fb90a0a194c5b0912b08d21d441c88395027a1d0c3b2869d21e9277696292b702de057455b8a5513ba4884282833913be26d421a8fb90eb71d6c3a84a5594aa294c21a84af0c8a3ee4234875102661e7492c913a956f4adc0b7815d09ba4b145a58ab693bb0ce44ee50159daa359679787470f31320e3298d6496972d0c5a58c8311e53a0e2d7867c9acb04ec2344adf8bb63ccc91c80c688d311a424247458e8a14a2505ca0b067229fa3c2d16d0f09137626e8a9894cf27c419c8a66953341e45224a37a4d229ca50dc64b086a12e47d88686919f00ac965475b85d2194c3b2473f886245a226ed27d017a13742fc873f099a1714926875b148e0ce44f989bd15be22ea3a6d26514e91cfe05e924d25e649f441b86350876110c0b789bf00360ccc19f83370946187c09781c91aca31dc25688ce8bf3286c19c8a9289bb493493e80bd21de133497a874d0e7e12c4926875b0bf2)) (q (ReplayFast.packedGroup 6 0x190476f47bb8c821eea001c061000523262598b6290772cf441d48bd895e2d12244c48914f920de41b8da690772cfc25c8b46906f0544656482d91ee23fc25c88f8904b2414409c4af11f9204633086368feb015c09747ad894e40a22fcc6410bf11e76178831a8ed304140cc471981260662346c443092d19ce8b986848cdb0844149448994e210d424444e58b4e13942c1c63b2385139612f85110b4e167c2cd840d1dba0f8221cc34f20a510de0b383348717169c0fdc4a70cf902f604982d90521008600984a7017a18f40f0867d087216bc0fd838b086e008427286410cd21e643a3858324ea19b419c89c08cdb190419c866c8b071904334879b0ec615d42c144e5953a1414272443780424a2c52886690f321d1c9458a43145629040fe88c68717008400984a70c7a19f40f0843b02de21d421b847d032e12b417991f7024e471c1c5833f0ce6249493c4673a5161eb4528466d93ea07f445e44e5a4ba0ce441d44398026129c05e863d0cfa13942d7802103c219b427f841f22fa05bc21c466d802611b496945c19b5631041e28da889cb004c25380bd0c7a19f42d785c100261fe40f084a709fe13e420e841f20b613941b6834f1c99170600980bd08da293a2c1c50522be08144e689cb119226ca2a4c6410c8a2dd226ec6410c8e2b8a242c5670ae22a5223ec16f093510e600984a709f213fc272841d09ad10de009843b02de26fc01784a710ea439424d438b802605bc3e3887509d6004c2538199105a3cd21a1c015211d0bfe27b84ff098a42ba173c38b257109d61bc83b684c3107420f9126840f14142c1413d8496406412240fb8ad22e3a05ec0fb04c203ec0108207027a02f438c89e724ea0e4c7aa4207802619cc17a893481f719b409e80bd01f609d44f387190ae219948c0879a81f702f409e89e7256e05740b784dd0c5e4aa42569275086212143a8879d01f507f625c82e68043004c0f084a7004218a431788d50cf904f6009813d03fa0bd425381e105c2187c195836c83fb004c253813d0c523a0a09ec5050026078405e8673027a008413081fd106e190493386410a0a277c4088813134226d41758437087219a4170879b0f320db43b187791db61c5419f820708fa1a1a0fec013119e19cc01081fd0ed20ce45214261802607840fd41fd83fa19043fc81e1094e0ce4412861f05c2059c1b68669067e0d3c3cc8edb0d0e12b42a4887883fb0ce453141fb869a3d82010c0130ff207841a989bb06620db431182d303f60084133413d8ce6141400981e1017a07f43368261027a26dc21887f505d617044e1413d8ce619b413082ff068604f41afc33914710d0e19c8a3c84c3141413089df13d220444d089b5068620da130c3390d1a297a0fec0130ff2078405e835f06a64b14198836d049e1194156826701f607f40f8879b0ef24bbc2d88697098a0b7c13049bb80261fe40f084a706be0d4c198836d05a6416c133887900423cea4dbca05141215c44b7cf310d5a0cfc444476988620e4c2ba8768905f0ebc235475ba3223c9c3ad835d211d1d6e8c885d31e4e131430a835d245d1a3609e8a6285cf10d479640fb8cd219ac32286470ae22b0205ec013094e02f417386290c5e0bd4176875b105e19f40f088d501f624d45278a210a0a49b421883930d1a18841028a290c9a271249ac1e1094e05bc30f48d586a60db43048692905f02f43148013094e3a0a416c0b101351fd62e089ac8ecb130486147458b663e6a346c74500b502f626e875b0eca19cc59d868d02ba2c3c5808a4f017a12e424287510e8646dc47447658eb62bc2339c013094e05bc339475b8026129c81485af03c2488a346c013094e19ca272c16709c917e6325864d1585171621a8c828b830e4c2b987688b03192c25c84351f621a0a2bec0b309ad152620e908c86bf0d7c0b3833289bb004c46784a703c20d4c1b68331055a099c00d913d025e06721c3c4c50d2d094e25390b30d2102f621884351685019e1ae92b30661004e03380bd141602f40338013142e0ce45464013817a004c31782e70c6a20bc03385490b821d342fc83870c82171433484350f361e643a787790f223b6c76785810afa25ba009c0bd00261a3441780670e9a0e1c3228935095e10d412985f8870f1d6c4f9401380ce02f41c3882f002617e42e2874d09ba190452c8a69085e094a2dcc3391379137632083390cd2278c4f9842f14650e1e05e8067105e004c0b784a306660cfc2fc8641070e0ce479589f2870f296464b8a6883f70d4c95b869302ce20b2033c1fb00ce41e21a1c50505d615c47ba847d068507ee522806780ce07ec3b284dd0fea0bb42dc87190672280c51184b10cd227bc1c347f58c6a152226ec76503f61374510476583f6137454d8765146229da3b2c0670eca16e6033862f25da17022c4c5b91ecd07ee2c4806705da18bc31a85490b821fd419c81fb0a0a20ec2588f75136612c432082eb0cd210d44f789f6907727ec21a89dc83f707ec504483793c227b23fac0670c6a152431785c1235a0bb42c4928b0fea20dc7ba8a00906f235451e47f5a35a4a2c53e8f75145e29e22c4c50500ce0bb4173863509ba15242c489c513f2281c32984af086a1e443a48f2f1181162626e806705ce0bb428286350a920ce42c445c186a64adc95492e50d25162651d8a6f0ca6) (ReplayFast.packedGroup 6 0x20461443258cae19c432b8083191a01fc40a823704660c9464a828d18e609ac3e148158102020c2af880d8c660cda192c0b5004a0c940a68c430106323403f8237046632541468c7304d6205440647e18fc215a442b48778ad22252422ccc70a8231fa3f0c89b016a00948ea88450fc20534621813b10ed449e893825b2381449e018817325a940ee2d690d091b3020c042903a81c7097c046829301c60262462c0e72031229e46288d9023e229a891c1b10f5515ae31c863d08e912162428a8b0ad62a3a890c63b0aea15bc545452b8ec614aa885c16f221143c68d88012a1df10042124f8597de2f6c5dc8f8517c943960f084f8a1c70a6c11050bd87362fea859c1af13e142c60f889f4a15318a450350a78c7618f41cd4fed809a3fb284cc63b0c7a3fb284bc969023a24f2416c5db0c212096416882512110c7e32f831e9f333e64873508d8b4e420628b859a90a7461454388529e7b168c2e6860f1e7a184272bce211b4a0c0c72b507f836a3f5a83cc1bb036a217a835c327213541a631e906890df1774437506586aa426a82dc35306d140ae00d902aa0a703547e25027842216b429a4a8788262a1a502c1c11409405632d85dd0ab51d162b68744a01f017406a829901510b161628fc4a01318f48fc4f3da452414479e4ff58962482a06fc04701bd3fa60288ff29fbf015c22c4fcb8b6a1612087c5a704be0cd41988633021e1ee42cf4a0d8a2e28327e3c4a908bd3ca62b285bb0c923ca27d8c5cb21013e6e04182b915353afe10d85ef08261a52756c403077138ce54186949c6311b479f4e299c5238c475585471d7d38a67568e290a7e38ca756c5430a823ab25a5cb4b0c093dd644a881d040a20fa7b3c0351c893d8e15f85f09e1b10147864f61805604a27aac4a520d5050607e81409e6b3cd44f74f4f8dda1b848044f438816469a79dc1531a6535fe6bf8d329e6b129427481c508b610fc0a34d7f9afe118c6b84f2f88f605d2796c37f073d0b167e382c49e570e7c01681289e1b416c07884249dbf02bc06184249dbb10049514e8f80323a3a76ac1c502953b2602c8031072e369a763c1eb04d61c0a75ccab311d604ec5814eb592520ce449e4e8f805a0e7a741c14f19d139d62b989969ca306dc0cb4049809204ba713c14b029202bc6f7c0191df900360068ded80221eaa6e7c5a9219930c62d28c309b57017c03083088b7b16ac14744b58b7a12d43414da98e8246da6d3c0590429112e08d844a8d0f453c3434da1894640a26cbc40b07c1362e0dc8d8381ce07926b2cf0d0b9e1662234c3f1036611a269ec6a70a4a38f41de86009a530b540464d2585c2424c30b86110a6a14ec20385110bea24d415e80bb048d2cfe19a836d036a2a6a122c873064e475476882448efb03741f88f5c8ecf14143b3877d167e149a669c2db06d927d602c89f4995b151c2a08e6e8d4b19343528f429943098c12c8012992f03ac03281c71fd1320e07c81a102c131a60d8902698cb03ac62dc4e911ed30c6288859a98431734308454d894215325c7c66308ed2de628b869e96eb05bc8f74b698c5e18b40b7909921852d8e1e8859896c30f0474f4b4ba246199a5a3c151029e31a25a2cc7b0a8e326a5a1d1210cc92cfe9778201049e0a3a59ec5cd1add2b7e2d582db0c212b3e34f825f248d1a7e2d390a88bdb07a434f85ec9587053c5614a0d8b46283223ec4a308f900fe067803e81130334044468d89461a32566c4a121c5040e0818dec843b018410e471180be1c42563c1a520fd2236069888c9587068c4f846fb8df61ad4038800504410b660fd801285970b6416580c69583015c791812a957b11d45fb4abb8cb617a43494ab98b5209c47934ab781d6109254ec05707392a6e0778fa680cf1a4c15c8067066a043c0ba4a918b5214d2546c5d921612a1e159913495070d641ab80c694f7078c1b64a779ab232840a88da094e3024c7ef4a6d80a6015c0ca4a6b8182030c2f84a678b52299631d81fa93bf389c65b89df19a929767638eb5078e334a52bc2430c39288e316862f022528062d4863b1446084416b85450a6a14445004a558cbe08ac75240df81be026a51ec513072e14ca51cc1e1217d28de29d85350a260e72500c1fb14011ac637086b0946702d426a45558aaa18da518c1e120f528be32f855e944716a431d90690b5218ec0fd80130a2214d4109853321b2167c51189b5227a185a511c63b0b5207ec009851121b214cc29a81fb0026167c79182e111fa07748cd832d0fea0652510c19d0332041488a48c996d223245bc4a17806205ac96a4a139a52316c6c18c26941f0e5c21e845e941b172c2cd4a078102020c19b49f5810a27d2502c1c706651a360b6868c940702bc9744a0191fa24d430849ff867e3b824fbc0590a6519ce174867293eb0dec01849ef93de34f461881531a6127c607b814093df27bc62481551b1527be0a7815118c9279e6f78cb71c8e359c8078dce85cf18d431982e693c718c424d457d815e15f24f0c2bf0be9277e1df8cc093bb4b7424d49bd82d2125a4ddc62f237e4ae247ec61711fa184241bc8371ac50bbe32f82ef0c6d26de086863685e30f0c1e78c9a85df0bbc17849b580a63fca49ac0b1016617d247fcec91d1e1a0476348fd880e108a178c2f1006123de202842291ab31342318cc4919f))) (q (q (ReplayFast.packedGroup 6 0x325a3d5c5fb0a82171c3aac07b00f233941968cdc8b8f0a6c03087ab0d923d6c0f381ed0eaa09a467285c7065a15ec19489be92cb102403585fb0a820a6c8868ce51f221bfc39285c70af60e0249fcc111237090467449179e0e33ba45cc1bb081e01ac67c8317117242140638cf301ce0f3c60848b98aae338c14d853d0572175c672807b03da1eac77d8cf311670fb4456cf0719e1226e1198ce891330ff48cc8cfa833f067c0a54893808233ba1b9c54706e60ff41d84287850e26d2431c863196e0f1474d4863877a0f0466648398752093240cc81904e609ac681481999fe09bc6c8480b874623d2402c8051016246c08e89169017046408d89a0900b22e4451811f11691fa625189bc8b9f483c64c452d867222da271c4e30a82150c60444e397ce14fc5f1448d89ea11e2245c053213106fe19b81bf066111162798f86838b22b44b2811d126d04ae31c87ef0256168c77981c4874722cc929893e874336346f58dd8838b101450184d482c7281426a412b8b46183c30b85cb207a058c09581c508a240a20e2c5a30c1e172c81e861702c618e433e84e308e104ae2d1860f0b9640f409581c51c5a0dc474f83c119a10dc61e283bd197507162d186170c1e172c81e812b0486071473d83bd1cc507161df83c31cb9058e52b8674825704ac00a85a30c1e173c7dd861702c61874662844506e207149174371802e00a446c852d074107160958eb302c6331406b85a30c2e067c0e281c7037636e47468dfb02a639bc11b922a82c704ac2d18617048639ba095c5a30c2e04ac0748efd0486013472c83c91cd104ae00a85a30c1e173c7dd8617062e44d43f7861d025632fc62f83c91962058c814417ba1b20e6a0b1c57b08a2138c2458cbd07da133423d84a3091a0e6c62b8849034201647cb839d183a0dc40bd83d71ede058a095c0150b46183c2e78fbb0c2e0c5c89a85cb0fde18e422283cf1bea034c33e845109c60e8c715812b09a61f7c0cf81c51d161fa46d9412b81a611ec251848d1e460e6c6e88849034201647cb8d1f006a05ec0b186e30d6601c40aa812b1ad5122e2458f42874708c442491d5045e006c1d147ef8b46464c82e85cd1e7a48a430784ad09d247423f5c7eb067620123f5c7eb0fdd0c5e40583171071202e40c8fa3062e1fbc8ac87eb867a202a18bc33b062e206403f808110c606543f548639032009400b88628fd70ce48ac87ea900b0ce43f54317862e15dc40248639f4604a2402c81906763e8c4024819862e218c41c889b112615bc44c850f204e0ce440c489390c6226c18b85751125226e2bb831690730c5c2bb8838912f16b475b4863816a02ac43181e5102b45640418a0725a2004c1a98633141a2052431c8630156005c0139159042a0b849688363213d221606e8ec690c718ec2d492d106ca3bd430b484586c64b4241fc07f01063fda40ec27304de350a18bc317017200a41d948098b4e412a3e3c62f0c6615622ced04d0b390c5e3e3883f062e0cec404431782ee0c5c03f808325a23e8c1b18365103a38e47218d17053209bc7b3481d878e0c5a406c3c708891f1e041808123ca45fa39cc3c71b0d19b683986168a5b02e405a87c708da133a18bc863062e2034336850f11b202e4041808125a20d4c19b862f05c214b2336c317101a19b4041808125a20d4c39c466d80fe020c40e85ad0cd92076121808301020cdc938881c901b21fc9688353108a020c0408739866e1ce4317880c908b4b4418b888506a6225c40ec83f067220723f0c7e1108a30541358c18908b09bc1398c6e8e7302dc18b88d9017217d4013822f0e72211244bc8d9017202dc84888950b5217c239cc5430e71225628786570abe4a6c2a2488580fe020c8b043178156005c77e831690ff02ac00b8efc90ef33842918cec864b135424f849a862f0c9418b887f23aa21da43fd1d51135218e1768a06864b0c5c192886310fe1ce42a1880da2fe226a39cc0b70172020c04087390bea203440a4739816e009c1178085190202040418739190e14fc44b880d0b4121fe43f8543239a226a43fc0b7004e08bc0148017077e0e7c63e48638c5e281a40ac0b9016e021404191648e7331e42bf8c86862f020c04091e50106020418b880d0ab10c5e43188850e72205418b92d1064a02e405b8085002e020c013904d1ec6169c43f48858e72205418b8325002e009c8ac887f90e63dd410a887f08c631d239cc0850106020439c8c2909391ce64318895010a020c040849f1852126a18bc3250052005c39c8317102a1f1c1df83a1188120564318814862f4b4443183168e7705ec0e84317817202d404280250102053426a84d7062e127c4f18a2e8e734b44042808301021ce46288c8f187a324423f88848e731cec96880b5004a1ce40a68085061e3272442c0b5004a053404280810cbe0c3c18b8a2f0c62127433888848e730c941bb83f525a214f405a80251466304c1e987390df20efc0a682fd062e1f7463e4c1381020efc62a847f197128ce0148017073d1cee192808500fe00a400b80811872304c6258c4508fe0fec0d6837707a61cec37291a5077e308c6248c4108aa0e8244ac0b914650c6e32f831a90c7020c040835306690c6e115855f0c660c6a42bc78f1fc238223f0cc1718da09dc64443258fc20c944314815817202d426b47c38106) (ReplayFast.packedGroup 6 0x6ae01685551bb2067c0848cdd00f2044406a80c5005a2f8c1d98cef0a8e1ea417e814a833f035406280b10212337400f8025014a06b40d081ab19ee337c6758f030eea33ec608819f19de0f1463688f719e5067e5f1822519f1035601680d5033e0ecc677419f833e33ec012801f17c6035406380c90f7a33ac2a88ce302123374088854707fa072a0cfc19f01aa0c3c2f985f717c6042408587bd19d60f8c2c88cf1004a007c06380c919ba044407a83371e66339c164870b0dc23824721430f974e0424085810d07c61644678853d0a9e0c3c67745918b2a0cda1f1c19f01aa1ef4675810d021600b45d389e10a7a153c677830f07c633c2187c025003e2f8c06a80c701921ef4675855119c6042466e811107ea072e0e581a1182e337a0e5c0790f520bf480f419f804a007c5f180d5018e03243de8ceb0aa2338c030810919ba01e4086810b022203d40168ba70d161a3c31b8cf7035a072c67883f7033d072e2c883e2833f02a43728e0881ab067c3de8ceb0aa2042408680d71a0633cc2028401093a072c60880d501a6339c1b28cde8397337406b8cf3080233c42028cf708fe100c67d8775032a15743ba8cdf19c6035c679840319de151c4bc81cb1201067e3de8ceb1bee33a4187819e9bef006472c8409080233bc67980b31bed39660848cdd00f204441f5855119c6018405486e5016603d400c8cf11c1233dc207840519de33cc6fbc3c51dfa30426f6c1ab022203d401681ed137a3e440b283f50dee11ec6788f9507d215ec12b4d91a35633ba681c01f004a2f8c06480d7018e101c6794cc79bda0ec2519c02d0032007c96a47bd82120cfc08583328aab0fcc1fe8cf31dd233ba2a8ca3305432f8c0a54111804a0a5c00f8be30222154467d802b05421ef411785df018e33e42aa8cef0786306667980eb18130f1c60847bd854232ec673829d1b21155615085550aa233ea2aac02d192915462a882a082230a840888cfb0aa30a7c681435b9c1233c2088c111080e104467982e3983233ba088c025052e007c5f180c7054200b400c802b174e4ae408883d7045e17bc2fa82e306b6302467343d78aa21552088c02d004a007c00c92b905420a5c07a802b17c60434221811119b60fa466e8cf107ae14f42ab8cef0666215c80e8cf687af08bc80985f48543028414b80f5005a006400f802500562f8c67182a9054e0a6c1508cfb19d6339c6728cc71bee031c0748cdf18224ae41968cdd07ae099c3de82dd19c244142f78cf71cb204342218cdb07d2054c6788fc50d62382272ccba70a9e31f21ebcce3054233941538ceb065a331c1548cfb17c60f5c721ccf7064b1a3c192844309ad0f5e67182a119ca0aa467d859519e215ec1538ceb065a337405380f5005a11fc70486e90e7a0f5c1bb8da319dd331e67182a919f61044677801f1bd631461548cfb17c6101c6284c918d2218ac2cc471f8366067c1878cea8daf0aa423185470dad0c3633f8cdf03460bf406480ab17c601b40a980f319d20c346758c9106921c7c3598233198d38e63ba8cdf0822390c29e83bb06f238e2721c29b01b207a41108f651c8633dc1f8919d115b01f44564e43a06e38e66768e2b879233e26fac2b31f4d36ce7b287dc97c736cc6088be319de030c0578df48e4b0f2c3924df58766374600e8efc81af035c06d8dd097c72f8c6f5cc1919e5345e2a18cf897c7345c6738db317c6304268bcedf1b66304448d85f71b6630447768d1719c633840f48db318221dd466f80d9053633e40578ced077e33bc77e801d1dde14f411086f90e1a0b226ecc0d901aa374666f87751821345e6d98d16992f0a7c64b4db399f2030c1e68ced078e40c46774d9193c633aa6a1c4a508bd347e8378cee98730ff41fc8c389a2f21dc6084d039976339a162cc1119d60a74069889b19c20b141358ce51dc633fe1e38cee998f3f146704cbb846e33a264bc5fb059131d663a8f8092cb0f346764725a06233b2112c06b062e031c886829705760ac46728ce319ce07b411282210dfe1c9481f857f12ca33c264ac557235531d601c8c7499230a741558ce719f603c42038fd4927f03b47f747758eea21de11d8ce88eeb1dd443b893f19dd21de8058ced077e33e23bad00b19ea33ec6488ced19f2338c2a088c519c221dc8d783c90dfe33cc3ba84f5171e15e2648ccf90bf62f9a647c3cd07760de4676493f9dfe00746d14225862e150c2a08cef202e33ea007c1af00be0c0c49f86c51f3e1be40078224927f002400591de858f17f406e829705760adc6718ce5127e33847c88f17058d1b5e11286d7233d322664081d4936f042c4db4c87878a33ca640c153182931fe14c911c98fb33bc63cc3c719f10c960e3868f0b2a0c9426b4c7599d208cc6704c6f92363382074c06501d2031a636c3c519e613a467a43ed814602941f783ed07e20fcc6778cf119ee33ec04290df150e22e46734c5185360a846738fdd19c930f6203868f09d2135261cc8ad19dd30a61c28ee898330f0c67c4c1794ae447a60ac14d19b526861fd89a119ed304e007821e98130a746754be799ce2f8e1218ce894af0f141de8c11201633b23f1c2b9081a16543f183e307ca00bc24787af04cd0b1e13582c694670c446744a0d877e33b24f1c30d19d126f603d9236927f0f1449f49a187ea0fbc6788cf3010a)) (q (ReplayFast.packedGroup 6 0x337408889bd0541072e12b8cef01aa336c0b68ce30606072c67d8041075e04440b687a919c5072e0e5816d19c6095c67781110a8e1ea412b8cef02da338c2a385b1021a33dc0088cdd005a007c0128be300f601f442d8ce519e2102c24983e9018e15f42cb910e839705b4671810d19ee004466e825719de00b45f180c5039601ec03e8ce519e20ae424983e919f6135c2cb8547221e216a0e5c16d19c6035466d805f02221b1437c81cb19f60ae47af8ce48397095c67781110a8e088a0b6c10d19ee072c15a8ce5057a33ec03d8111055e339c6ec80d519b6017c15d8ceb035e1b2c39e82e30d821bac36486fd0d8a1b5406280f517c605b466f83491eee1e04741823b18210d260d784cf09ae136433f81d502760d22171c01119ba095c677847b09261e5c678416d83960314058810d19ee004466e8be319ea3ffc275816d099d072e0e5825705c50d2e1e28cee864b124c1f041cb821a33dc12b8cef003e00945f18cf3080a031c60c8cf882cb007c0128be30192035c063840519e50436086855519c504360e58cfb02ca339c12b8cef01aa336c07a810d056233ac181834b1ffa31a2086c16519ce095c67781cb19f6151c06a8cdb021a1b9c1818ceb06c233a20e5c16519ce035466d81b104ae33bc231811101ea0acc68180411f3e072c1818cdf06ca33aa020c01119ba00b402041cb82ca339c1598d0301aa336c0d8825719de118c08880f51eee054c7418243182105966ec810d81aa336c0d8825719de118c08880e99a2e0032020c07b00fa3394678840d0b2a05cc1f4400d8e5a00341d8401184ae33bc06a8cdb00be044403c81a90aaa338c0748ce70396376429e801119ee118c1fd86cb0e66331a008c0e90396155406a815d1446095c677801107ea33c444c855e8023004467d810d19d61a3c01280e919ce010400f8be31bb20c9406380d519b606a403c805f022203d436186e102ca11ec2be410d81d2339c2aa8ce301aa336c181810c81d3004467d855519c6035466d81a900f2095c677811101ea007c0128be30566340c19280c701d203b40788c1119be33cc0a983ef19d21c44181836119d50c960088cfb04ae0c9467741cb802233ec12b8cef03960c962038dea839705740168019003e00942a8825719de035466d8be302ba004467d8ce70082072c2aa8ce3060633ac1928cf708c6009400f80c71bb206a4088807900be154c36587570d861b8407a802d06b619fc25e847b08fe33c42ca83e886b724d42ca835a864b009400f80c7005a00648d492b9064a0cda2a9c0d519b6155467181cb060633ac6738041002233ec0ae825719de00b400c801f004a2f8c1f583fb07ea031c67b8cf1235216542a8d2b9066d072e67380410aaa338c12b8cef01aa336c00f802517c6043467581cb07d60fbc4d080c7223e30443bf8cde8397339c0868ceb1bb2004467d80d519b606a403c825719de044407a801f004a2f8c7cf846319ee33d47819023235230f4801410d808237642aa8ce30dc6095c67780d519b6007c0128be307d60fbc0638cf301d6447c6088d7b19bd01066ec801119f6155467180d519b606a412b8cef022203d40168be3018a0afc15c8ceb19ca0c0c086859102ca0fec1fa847b19ee33c41f485e509ad00462aa8ce301aa336c0d4825719de04442a383fd002201046738dd90e160c0c2a88cea80830044062825719de155467180d519b606a407a8be3055a0ac46728ceb03da0c0c36b87930e1633dc67a86f701ae1b84679855302c9004612b8cef0aaa338c2a380d519b603d400f802517c6004406480d7018e33cc202840119ee215c678401184ae33bc1fe855519c6151c06a8cdb035201e402f81110d921b2c7b287330e161ef467381cb008230440088005076204ec7ac47bd81aa336c2aa8ce319d2095c67783fd0352044403c805f0d923d942a3823d235e3382385c25719de0ff406a8cdb0352044403c855519c6151c3d446e784ae33bc06a8cdb01ea007c0128be30192035c0638cf3080a100467b8e2f19e115562aa8cf88dc7035466d80790352044402f907c8b23035466d80790352044402f86c90dfa40422aac25719de33a411d8c088aa30ac415b8ce719ca37644de43e390ee338a1dacceb221a3392187c0d519b6007c0128be320a203c46758fd50606338a150c32d19c9095e822840319e602cc00c8efd044b30440d5c3cf19f1067e65d8ce2821b1b8c37c81ed02130c0c10f40d5805a06ac67d810d1b2203540d58cfb057a338c08482b919ca3d7c17e82a0821303540d58cfb057a338c030810919ba0ae467281ed0566339c6ec819f018a01e408880f5005a1bdc37c8f950dc21b1412b816507ea15ec112410d81aa06ac67d82bd19c60ae467281ed0566339c6ec82bf19d603140848cdd021a042c0888ba70a7a153c6778ded0dce08820d5c0d50356339c15682af19ca338c18786f7076a14f47c843b5861e1bdc06a81ab19ce0abc67182ad19ca07b444980d5018a0ed2187c10919ba03540d58ce7055a33941578ce303da067c062811101ea00b47ca86e104ae05942bd857f044b11ec1f48cf08357089467781ab19c60354062802d04520eea112c225182201740848cdd1bb2067c03c811107fa1b243508dd9192e33e2112c0d50356338c15a8ce51bb23b1c11a8ce0839737642a3920718dd) (ReplayFast.packedGroup 6 0x29c66d800f015a003403d807d0002002c6728cf1001233840f889f519da03a435786f50212226c67140e9801e03240328c11001a2f8c1e58071223e03d2004c07d19e2031c675800f0012337c60b891680130194608807919ba01f467880090002029c66d81af001e03240068be302a6073c7e281770d5e1ad43dc871d0da21bc467b8781191212cc1a340c7814e336c67581af001e032405680651822003417e80c719c603a403d807d0012339467881f7021a33b44fa8ce10222447c66f8153027e3da47e2410d801e0194608810d19ce03c41e58cf2821b03a400482fd014e336c0d7800f00ca3044715911f19be054c383813e81d30bf40328c110356035e00780c900ca304402e8cf3223e03c466f8ac719cd031e0538cdb19d606bc00780c900ca304490b80a719b6003c05980651822027e0a98cdf223e0f2c035cced20620d2a00fc00f019203a2007c14319de003c00f840f021a33da00fc06b19e6050c67780650e4a3042007c06b19e60194608800f079633b2007c14319de0de40a18cef076601ac679800f028633bc04f801f19c63764208840919f633c42fe807d076e14f40cf85c719d501ae007814319de01ac04f801f19c60a6c0328c111bb22f8c201816519f20c5c06382b919ca05b44de853d079a035a0b6c165028633bc035840317c633e418b80c7057e05b20b2c14319de072c0b28cf119f6050c677840317c601ac111816d221a33942bf801f19c607b404f829b1efe3e42111c16519e201f40a18cef0806003c035809f003e338c14d8dd917c6088c4de819f0769088e0a18cef039714f4756419f801e027c00f8ce3053637640068be30f520bf41818c1482db33ac2018be30366069467b8cdf207a3bec2768f2709a905960a18916801f33d40538cdb07d6050c677806b013e01946088be3187233ec0b28cf707e20fdc6798cf11ef2437c00785d72002337a0b2cc3919f6029c66d80a5028633bc04f8dd900ca40dc6768e2b19e6004445c9130826f0bf40068be3026e305200fc01f00d30444679401f803e0ad467282bd19f6027c6ec8065182233e42fd889b19c209542bd857f19e23b744b2401f803e050c677401f822233cc0348be30806007c063414380ca31e4608410d821a33a2088c0650449043638f81b119b5027e673809f19f103d66408cde813f067c04f831717c615042a18cfb19de0acc7ce409f80ca304404f806b19fd027e0868cfb062e01945f1814301ea338c2ae81111fb2031c672809f056201ec7c88ceb0df2019460883cd19da40dc61c8e3519ed03d60328c1119fe019460882af062e2f8c07a414380ca30440888cff00ca323c6084111862e01946088be3018a0f1c67780f58f0603d2086c31700ca30445f1804101eb0f3c67940d586f20f24676406597ce246c67c810d19f60c5c03280d519e603ac5f180f50806031c67083e319f217ec14b8dd90eea337c2a081e904423c6437c826b0e1a33943cf82b719d5043667c831700ca035467980eb17c603d420180c71bb20ae4672891b1d8e338207accef01aa33cc67c8eed141903561f1800d17c6035467c80f5078633ba07ac77519be068c14d806119f217fc6ec88ad11661b24350879f19d633a43d5824119f638e467040d79de233b206ac14719b5029e0068be3028d028e00a8f9a813f304467f8c1101ae33cc1e6906119d901060788df48023005400f8be300220acc7f5401f862e33e2008ccdf1822339c00783eb17c6031c0088ce30082027c18680a309d2423c00f85f281470fac5f184d4813f30440a982c519f1010666f8c110022338c1f58be3001e1a3c26a8c1117c613a48479023003f155c9198cee8023003c0a980a3014a029c0068be30efe35ec17e8ceb002213648478c8920461bc429e86fa80231a3c1f584d4801f0af415f8ce31af633aa006c02d04ae33bc0088cdd001a0fac1fd83f5013e33da006c01119ba035466d811101ea007c0128be3021a33dc0e5800f001a33ec0208413018e050c679911f1fe203ac66f8ce71822054c3c64143801e043467b8165039605b4671825719de035466d81110286337c0d180e88287095c52b8cee813f0c94678400d84ae33bc0b68ce30a8e043467b800f02ca072c06a8cdb0222007c012800d0346337c3ba9085190e3042007c1cb02da338c12b8cef01aa336c0888223013e0a8467d8547001e33ac15882b719ce33941638f9119e61bfc399914506e633c47758cec813f03140e5816d19c6043467b825719de035466d80f5013e035c6ec8cf319ce0c3c15982ad028633ec67286d90a8e36ca150c1cb02da338c06a8cdb022203d415f82b919d633940d783031fc5088e0e5816d19c6043467b801119ba035466d811101ea124c678807d04460a8467d82bf19d606bc7e742a18446004466e810d19ee124c678847b039605b4671825719de035466d81110a8e003c7ed8ceb0afe0adc6724223818a072c0868cf701aa336c07a809f01ae37646798ce7061e0acc156814319f63394369873705c5072e0b68ce3021a33dc12b8cef17c633d40e580d71bb205946798ce7018a13a418782b3055a133c67d8ce50a8e1f7490c82e28397095c67780d519b633d40868cf7003e00940e581a3035e337c67587751822088c8428c86844703141ab8ffa8397072c675825719de0ebc0b68ce30022))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e1619d891c8f032074000477f8d262a1c34a4775806e034c0aa80708eb3034c0658d0e8eaf035c68c403f807e3df47c64755881a0f8239dc21105ae410c1d286c505291cce1d1880b12d60464531472d804a04a2392c20b041e00c238fc71f212e046c08c8a608e3f23cc458811f11a5029e05389148e3b34fc5a38d8c8e23144481343fd9d1e117a084c29b03d20ff4084470d9da208bc15e8c308e17191c3208ac48e1317e43298ae48e0f23245c2468183421a02003c0ef000d07be25481ee82130a9c08447018c9649121b8c3c306e11bfe03d900e8df716a469246f98b463592010c521004109c61388f268d43030435046f587ea47ea10fc625043d102607884088dd71fe440a46e786424192372c517202916f616d85bc8dc705e464146d78b56450a365c4a121711b262d2905e8d8f168c7d846c581ca421a033c35d00cd1b06322923e83fb192c0fe4271a39209c2350c35725cd1a4620183e88b3f16642cf8411178d124e41c824a814b124c0524681819a1cea0a0c1a90281186636a86f9182641d2304c05306f60e7a2e4c1b30d021722035c86300d63a4a2ffd1f51cd1087e3158633043d17ee09381250a3117b67e68f528b8f16ac83444918c6a18b495484911e3d0ade19082b681d304ec074459785be07741b743f395be0fcc0794591a30243222aac1bb1ff1154e25390f9218d154689286668a97129c79c44bd877a12f22a2c22b234114e608d8b4289ab129c8724007880e001a268c66308e9130e1cd8d66897b140c2b4854a80d701ac757443d8b5a0b548f64409880e41c21fec277019e1c220d2c1a7034a47821fcc4a302de03821f9c407246242fc077800687db1e1430043e989ea3e1a15ac2b5103234021ebc0b301620f5c2f943e380ae1154791812e876b37546ca815318f50e1615d822e86e711b433a435b86a60ade15b92a88697140430c91630b35056602f805d02b10d260b7857c864b0e4c577430f85be0dba186c12708aa4ac2163c1c70d1e0b1c0cc841305c705bc26b42d183460742163c4a3094e1f7a162c6090cf90afe32d84c50bce1a4215bc36b06d22a1c34942b5810e20646c782771b310ac61c283b2838b0714158811b023e2332158c8ef0232296a150c5b525dd0a6632d8694852710041f0425787ee446212ac199009e065a0cdc05500a2066a112c6c713c20cc2111c5a7205108860828174843f0e141db41ef92ba0cec52841ed8cf6459a0e7c41b1619072e4648b8681f71f2c07d85750ade2e2207dc7cb01f62e320d5c4c30fd103ee29087cb01f5067e2b88ee082db42ec29b41658b4e097c14941578ec61c4c8c685268287168c6ed805920bd04fe2d5820f228504de2e68692822310f452a410d85a220b207ac5cb16f103ce2d591fc81db174482440e98cd6055c36d87a281af00b400e812881ab035408d811d127503564b3811914bd031e042840b226502b62578758814f266c08c8a9e814b0704953409f85b60da2035c86307963302034c5ab084901962d18d6f1e5a166200fc5b30ada1802008c5ad0a71003e2d3908d051e16c48bc400d81360652005c5a704be167a004c5ad04221512003c2bf226d001607b83030bd9000e1f880d108fe058437486e50e7a1afc1e98007011500060008ce3197601946088ce7000631f2000c001001e02b462880688007000414e8ceb0532339414f8cfb0536338c4f18ee28003003c056800100060fb488f400380020194004800f01e6000c6788005122d000e0538cdb00ca0fe41fb80028013000405280a719b6003c0648065182203c40768cf319be00240a98ce319d20d8490b8cea8013001467783f107e633dc67d8557207900160538cdb001e01941f783fd07f633cc88f800399f6004467b40018002000c0538cdb00ca30440a98cdf06c633a2001c0050002000c6718755001e03240328c751821000e0328c11000633840f4800f0192000400586af0dea087c00687010012339c63f8ce50442029c66d8755065a08740d48cdc801b000c67081e900161abc37a821f0002003c06480651822017409b87550d81002e0018ce100ca304401c80a719b6003c06480b3013e01c2001c0a719b6003c056806518220034001815319be447c1e58ced00163d9400f807b00fa33948588cf0803f0194608800f014e336c0a98cdf223e0f2c67680c9233a33dc81b834a8017003c0538cdb00ca3044001815319be447c1e58ced00b2002c0768ce700020324110821f0a7a04dc09d801f19f233bc3d580d5235633ea005c06518220f2c676800f015a02ac00681e700620f141bc8cee800700043aa8003000b003c0538cdb0346337c88f81b119ee019460883cb19da295c81b8cee8007002467380a719b6003c06480b300ca304402e86c51eb2000c37c800504420ebc68f400980021d540538cdb001e03b466f81a301e233cc06480b300ca304402e8f59007601aa000c00f01920194608805d014e336c67581af00021b0435780c701660024676800b19c60c0c3d480d70a7a0f142688cee8017031c0538cdb19d606bc0328c1100ba003c06480010d821abc0048ced001600cc01c8ce103de003c05680ab00ca3044006803106f231f2005c0c7014e336c67581af00ca304402e800f019200040068be31eb2320466f8111223d00260328c11007603a2000c0c719d6) (ReplayFast.packedGroup 6 0xce493f49118aee24424cbc33906e124462b7873f12220c7c2f4833b132e0ce450e85ad042244240b58c7e92230c7c2f4863b0223143c08891f314a90c7e2bb873f063e29323ddc33913c90c7e2bb831e8a930ce44f4431f8bd20c7c28890270e7e152419c856f143915262f486c90a22197c11591bd06f2295218fc73f0a9217a4488831f0f760ce419d8f57143e265c8858b7e8f771cfc18f821b12222d7c5ae907716822f345a788cf0f760cfc2568321218e04b406a8d5092230c7c39f856f12210c7e39f85e90c76197c287822b242646f420882ed063d323e2b78a94944f0b547c94a1f8c8619a43cc8edb0f361de43a0811d23c60bec1c682010a7614dc2d68633144e440450f4a6b93520cf4009893692470ce419d8013124526b653589ad002624ee19e893a94d70ce400983708893084c106803085f719a43cd87410e26112417d48d1a22a1fd429b431f8cbe29ac7b188d1063d31b6287839918d932261858fc88e7f17a418b832105c2373c39f8c770749321e13382ad1d61320e904829099030cfc1b09203119d31fe18b853b0a6a0e64562409fa3ce0c5c003cadf01e6001c04f4c7d85c20e922f4c5e918f30d3439f4c77800e0dba63ac5b10baa175c467896b1c9a0cfc91c4c6f8aea224a636c63d10520bba634c83b2415314633b8616987f0de46d14c3d9d1e05d261ccfdf08b5308632084b11e49306633d8610982f016495e4c158aea29a2609c575152530462ba8b58981315d448741f5887607d223ec3d108f92f9e19d8a928bd3198c42e80fa87b312fc24a887907b20f74900422d845a28ba2f3c5e90bce39320fac63d252a07d242ec34d064221725f1c317056d2f3625987ba94ff2a2c40ec33b1319178640e89908bbf260c19d8a7e861f078c187443796f2177c2f08439086e39324ffc5b113fd13ae2758874978f172c8664ba789da0db25cac47509a91a9609d84b90d49154e0f087f90aa61352466c8cd23c1234e2ef85e11c9900e601c84168eaf1d5c96e43879d1e005209bc5cd0b4604dc391862f0c56234c19942c586a64b4431e84a5093e438495b82c5070e3eb41feced702ea08841fe42c586a6131c83c8697058a0db245cc5c70c7a12a445c47779d7e1a4a3b0c7610eee4bba5c6c353095207840ee81d7171a060c42f8f1f066a18bc4058692971b116c3168b3e970f059c1654b7583ba075c780880b02de0cd2144c35305120a143f6818506691dfe1b2877e96c323bc2d04b1f8d2a4b3c349476588761d92088c6310221278e58f89e31c9a039483d4b4380e60a241234965816a03044b2438785ca0e1a17fc2ff150f0b8437cc35325a20db491c86f903ae2da454386928df30d4c968836d2472075c5438b3f24de1a5c31584050df243c217fc35325a207841b682d308ea0bfa1c3c96b150e0e1a59fc353255a4aa255cc4910f4a12524d0d2d110af0b7c55c45939ada05d417a85928983078c72642ff89aa0bfc26389a0893f130424f42ff894e0bfa3add191098e1d6a00ac01510ad202e00a880a86b700541ad477f802a1dfa392c0150e49167e00a859e8bf700542fd4007802a001a2a9c0150aa50fce00a83f2861b0054186416d802a05b2063c015018d2c7e00a91968a33005428c40ed802a03b2575c0151ef127d600a89f4808300540204ac7802a449a177c01505dd2b1600a90ba957300547f24853802a214a54fc0151c652a6e00a8ab8951b005476442cb802a0b2a541c01515052a2600a8a9a950f00545464a73802a2a1a531c015167d285e00a8a1685cf00541734439802a10e23adc0150eb5098600a826094bf005495c4a57802a4b52511c0151a110b7600a82dc941b005484449e3802a42ba4dec015210926de00a8f02934f00547f849a1802a3faa4b5c0151e6500c600a80309053005476942718b5609c2313c4a707561836870802085ff005417f4253802a128c260882910f2094c33e860d083e10745418fac84a7005441484c10c4e188c0d5825292cf005443c80411f25259600a80c31dbe465a15bc65d002a0d5415b4927802a168c2e6860f0fc64174648859920a218ac09b491d8cb632d248dc25f248e002a48bc63d02de45748e1858f066924065ba847c89d713ac86b48f398ee3d442c78c3e91df005480348d58bba2de2469c0a50b310d761ae85e50d251f8e2d18c20893f4aa4311862d06a60a6434b888b10be127c3f1849491a326dc0a347458a161d12466c4ad09a922e687080129167054c0a78b949163128486948af9c6211b431687d2915b11ec1f0489b8b5a41a244cc1a703a113ae27591ca8d533b6435490f48ac310bc2b045658a061594292471983ba1c62449c9212482269a1b8c927067626b21adc35325a20d6a09cc13919a22d84759413982720dc466245b78b6e10643004877895211823e5d1ad0f9629ca431c07700fa342a385c6450e15215e769845e9073002c206869e8eab1a7c3aa800a905b107c309481d86762a3a40cc45502591ac637186b10ee9147e46a8cd684bb169c28f825d0b35205612f8ff6888705cc22181129017020c5e647dd95d60e4c58f4427815e109a3e5d14115111ef61a983308f733cdc84e92a48047008c36547ab9d4e38ec2bf8e988f53069c0d88d8c8f3f03ec73f47979d0a32b47104793800235341378d4e8f1b0354457811f11a1)) (q (ReplayFast.packedGroup 6 0x28642b98a2496b713fc78684f88e3b101421245c18e3a055479d445388a617025a7c42116b5114e5a78453029e2d725adc39b14d52d3e0a88b4f16b52d767b88c2e96b734dc1e08d38969f05540a98d2b078234b24b2c1c712c92d1e6de9117189129ae5358b4707920f2c66a4b47999a0f347614af9968e31323d5cea313be1eac66a4ad1989a0c0c64243199bd20c6255fcabf11bd2b1e2c78336951f3c1c5474007800e479a53fcf07226235ba531ca7f18f517062e08a63158d24565808b3b09722c3a486c9150ae62432563cfa118852afe20d88e6953710e41b44541953615042a18e709537385c29f8e22952b10942038aeb01722d82547d1310b412a2e7668b3694ff385c1e28e1a94f7380466a81531b8129ae7518e9b079e32da51bc39b00d5244e77a8fd0800f456400349038196034c68648fb91f6240c25c89128f570f2c7748ec28aff02c406081e485e315fc3d583c1146d09ee13d916a83ab034c0ea413985e204e2531c3cb257515fe6658c930afe336252ec40509f129567658e410afe3af251bcebb1d5615fc71f4a11942228dc1e783c9193128de65283cb1cc50b161628a5487db16d41f645ff8bfe28dc8dd8c9e94ab329473d83c51cdd28f62108e76946f476c1de8c98943f39c471185431d09284673d8c9f079a397228cc43b0f1a0dec24d42efa20e146417745838b5a160a103d0a1040e422c152924a93df14c47aa49dd8b5204fc51b47058a0a149438286a291e31284286478d887627742a644698b6a1ab479892a108d2180206ac78d01aa23c24f4d205148d0abe157822e91c335f466a81551c0100360a59103200a02bc0db800c9197052c88190051ca11c26455833b119516ce4708af925be2c1a25ec33b1495007e2d984bd003d1916322870890c7128c867430d80f2218a030c44f061900160308004835b4b4453140678182019a001c1ad0005038e2d380e28e8b4b4456346058c9e1d122dbcedf0295162620d85b70e36180430284e1034e16224f2c5ab1ea926ee7468caf07823a224d4c2cf06c249524cbc3530eed0d261a488788ed3078425387691461260e1748f4083ff089c0ff47d38b6a1c0221fc149200a10fc3e941ff84b607fa49dc353053124de2f59128924b258c87a897092470cec4a34911862e18b450888288be3101c2f848f58c8e190c56846b188fe1ac209fc095027d0b7616e827b037d0bfe32182fe88870bd422148bb85c20aee126824b07520aec1b448a383ae0db22e4c3ff0b91207660c836918ee185a2c9c33b243515f619c88a28747280c54442ff8c8a191c55f402385fe008c2ba856f074627a454585870aea15bc545880d0ade490a1d1c56f0aee008c59582ff0746171c2c943a38afa008c1d1457d85fe18f440e85a921d215f240ec57512411cee2d688ba8c430b6c37c45b999060a3a17fc5b9004615d42bb856f05fe2e2454a85ad0422409c29d8501071a044456c82e90c8e2d6c310842f16dd0bfe2dc802305fe1cec2d58023062e0b5c3088617083e10747d68a8313c11cee1d185ab0ade15d439d8a8a874716ac39d856f0aea207217fc5b905fe0e8a45dc91105290bfe011866305ae16ac56f82ff126a23f21d1c023074616e4406c5ab0e7516e62b78575004616e4545912113d216a416c89370ade0cf44d445b98ade15dc01190ff0b2715bc2ba80230afa164c253850d24f5164e2b7802313c915f6011856f124629aa1d1c56f0aea29fa0f6c3a311f9008e011800903d9008e2bb8023149a008c2bb924e87e715f427d435f86be270a0f7c1c10b2507b601185770aea2c8a011c1ed0c7a008c0f784a50f5d0e8e072829085e320347168cb1079232fa162c2f1193e0f1c73441ef8046027c0798adf0baa07b42d58a550c7a1ebc7c38cd3190207ba011c2c5004607b41a1c5a91ea90b1601181ed23e20e642d48a3d21260c5c54d863d022219f44dd900908a2115c79083a3099a440c2ea85d71b46428c198835112d60e947c38eed04a727bc4128a5c804715d40f68c6f0686191c1f986690f321d1c2dc88cb05c23eb419f802314ea0b1460981fd1829008e1298c13124a12b401145b98686191c2ba8c6f07e619a43cc871505d20b847d6833f067222ec7a089f2868715d40888a35022215d42dc41ed868600240f64793825a00023adc54b136a28c20f6c1ed0aee11169278a4c86e30dc44cb893a87471844118860f20c215720f6c3a30686424c8f88663062e2a6c50085a90c7619f46e781ed0baa11147918ac1217e466c7768fa508ea32044f788f487470d0c0048343212647c43318317153628042d4863b0cfa373c17081ed0baa175c362844521463c8c56090bf233609047d28c8108ea0e8c4f7879311850d0e2ba857716460d0c18b8a550eb60fce0098c6e86870d0c2ba857716aa2dac485887b151d0d0e2ba834314f60fcc7a3879b0f461d043ae80f3082a2b7c2eb809f0b560c5c6408cd303922a2427081db03ae2d9c483917113050d0e2ba8663062e11d417088930026287c26a854b069e0d441a14a7b96da3044609887b1811295618b827087e7296419d89630b560c5c56f83f318ea32040eb8cd2943f3eb40094a1d83c2004a088cbe30221244604a8a368e7f0b2c53d45e980a201540ce431f872e31b2088c911063e1cfc2f4863b022227a62bb8c8e93cb) (ReplayFast.packedGroup 6 0x1e84353876f0f3646045768ee5064a007c3ee428f85aa3dac49b828e8e472bcc8c08b268baf0ce449644ed89da0b840119003083a0c5c20f843905c2008c801841d0b4643342e8816c89db0b8452e84ed22b203cc56f841f083a175c2e9ce4d06a205b2276ca5d09da17542e985d705c216c40b6833f1dc2269a0b6d2d102da0db2276c2e10c2a276c17089670c2a0db40ed84ed0e4529761708cbf0b7a1b5c7688073048d259e30a8353174e1a5a3c6c45b18723cac22c41ff841607fa28cc4a10a310c0e250878c854f0c0c15343db8a3a0f6a499c41316e91d5e205875680c30494030473f81561cfa2e4c28b1685010e15585c8800b010c00246198ff2259a153c2a70c31247e49983390676247a4edc41f083a1fac21c4723829613d439149a7a42a257247fc9db06722942391cdc111fe3ae2292c52518262532172ccbb12a10b4e49387e30b9a168c16982e50c1e2bac1ac86930e4618bc4d38f1e941b097c087888a8bb30d4c12c8cd320f228342ec8c8323610f662d3808d02ca29c403f809513ba10e441c863311de05ac86541ab8ff2129c1ec81aa8eab237c7ab8b0481c7097c0718ca9189a006400e88b10eaa18cc8ec90ca94b70cb48ad48598c7a2162529caef21ea2bfa50bc8e7156a2d240fe8b4093bb097c48d8335159e10345c349c3948627067fa92271841264e2d88ace801f264c7d987a10d4e1904046825f0582003a4c9c2db0119003e526800f0aa216ec52448598b4e43a2420cbe713251eee0b78f51238612b431490c523c11dde07588fc8e3b25ac54d469d95b619943cd87630e821a748f490d50f76296a34ec74d00b61a7237cc5c713b9170e57f8b39166248d459544bf897e0f7436544e582a2361a260ca5d09fd11162d88b6287e72c5c5988fb7161506562a5819509a90d161908319869a426a13ec1e1094e45ea0cac0f10e3900460ca82d5002109e6176834d0b86119418c4011832a2124008834d0b864424960846500560c848d081bd04f1096e25283f2832b00441a68fae82db076c26040119982004444d816c8023330412d80110c7616b45294011802221240ca8ab1192619ac3cd87a10f321de43538edb155e2acc35692a11e6216d414e81b3216e18041a280dd07e21c8442080a8832b0654660825b05b61be4500425b909233040098195998218ec25390dd0eed06464e0896f138d044e19c89c2802333040b685ad20d233040b685ad0c76294c0c885f71926191c660816d09ca111433387990e2a16b4004843d1ed6093c041825b012a065400886310c66144c5628a1702d60cfc61a811302660c1c1748a4b236a1ee454b4195887a093c0048c930c8e199c3cd874104d206543dc885b0f323b6c3d086a710b211a45974195871a31d45764191998205b42d6863b14a633040b684e5088a16b431d867d0b5a28047b58095087a020c0048c930c8e199c3cc8715032606440c58195067e0ca413e80110c622b140898133060e0ba452591b5154109f632386670f361d041c6827c94a719f416a8f6b03221fb2272ccc109ca05b2222c44502db05b46608849002527560b592e082db05b42d68a64888b160c660416d998211143bb89d5024a049c3fc81e1094e18ec3f68b5b07c605b23bbcc491982294c0f0844513aa4adc1a987ed02d60b3c3fa91530a6e18ac3bb49d583c2129c0cb83530fda059c4d084c5190621e2222ccc1189207845298c93088a332c19c81e113aa25bc4ed4ccb949625bc5284c498b4a29965328cc0961b16945324a5394ce330213ecc49161906560ca827d06d926961d78a529267269419e8932986317346184cc783c603b2660ccbf0b5a3dac21e800905aa24da497c35306da3c4483c8a0c916b01341ce45938b2624ba452d215125915f6452833b0af9229645a833d114912f625e8956997f485490f4cbb867a273a65ac33b12b932c62d2863b21d132be1a985a50a224b1c0be836c9957131c7264ca981c6014c0b24c978c763f9a408c44d1021324e4248022991f024c8974c8591b21792641c407080a1a5a568cad1195d029605287a48ec31d848af40e1833603822f2c5e50bc6393255dc9cd13964b7c45b496d8b4645324b0c3571575257e4b6895f086a25824b6c431085e25b263fc4a5141d1a6e0e483630d36137a63bc57f06d931d602d8b0a96db2db41234bcd873611bc2108bcc98df34bc8ee4c6d8526183a3f4c4cb0fd10f6e1ed85e30b313136071804f02c9312602d8aee986b064c81d4c2f8f02350260cc6891b2e1662594c6650f361d8c89690f716510c6618c8332982b11cc73f4c138726254a608c2310c21302623c8be3876e277a110c9bf044206fe0608267037d2216442860295f3070c19941ff8a3607fa0d5c1ab1c992a3e10f8a8e8fc3089c12342b5856a05443f04a6b88ea29aa2e0c5c115f230d25a7c479169d2f36545890d1d352e268988ead0c1d26ee5c489ba96df406411f8b6e97132e2465483c71d0d2e261e683bf19552dfe486856f0fb92dbe20f861696db0134776923b1df911060b784a308820f7c24d45f3816202cc2f94b5788de277a486c90d16da2d5a157c24d055e09225b6c393164924361c98af0893b125c24e867b2421232648685770aea242a383c8d30ab9072e2668e7d1192072c38384af16ed2d866d783bd1b712d7e1c98ae896bb))) (q (q (ReplayFast.packedGroup 6 0x80c4d982e9060a0c1c154884b224511168f08a430972290218cc0dd1f5a0a3c1a78351067e1fe4099843904fa05ac196831910f20c9625691e111fd0c662038aeb152a168400d81270c62145c1c28c171a850a3e19f80dd0cc60a3c47f41ab887606aa17fcf1511ed04ce06e8133150e0374170813304e307843f6413381ba04cc2e380dd026618f4254860c82670bfc06e82710b560b6c3318479063229444758ab30c8e0ba433287990e2a0c9419f83070266001c07988fd06c603ac53d43258b560b6c91c88fc86330bfc06e82710b560b6c00388fd190248e217fc0dd04e20b6c7d6862706a20d3c314826101e509c613882f780420372147c475119909c606e82e105ee23fc1388fb30f323b6c2d185210f761a745af839313822b9a138cfad13fe168c0fd86251f5a166c416832d04f9067e280883882db0d4c49d865b095a1a4c7da85b10392222430141179fea111424140f583b6331a06ec57501ba03d4007820104e23ea43ee833b243e25644a882ff06762de446a85b10976257206ec57501ea0bfc13880f502da0a3c32382e9001e08043558dab0a2e3b9c333833b0a0e14243cd87a10fe6487c4ac81570a561a9c42c869f11aa01144a685b112ba045c0cf84671e3a180434c81b306820fc406e86c284e309c407a82ff851e191c00782011dce0cec2828956851f0cec4a0427185ee05b607a800f04023ea43ee40f581ea008c2b8856705fd03d60b68a451456191c496800f0402199c3cd87990ec61d3c19e8edb22be267c52585a704e2145c773861b01ea097c00588d516f229341e88a510b62120c1a58f1d14860cfc16083df102a01443a24271801e080451586470cce1e6c3b190f7149105b60b6853d04e2008c2b882fe84e328ac323892d001e0804773861b0a0a292c1388a3f0a72231a138c92d10b248520b6c00f04023ea4524415980aa1b3c09440e3a056369a00fd12d1495003e00f8011001e038c0ac88930bbe24ec46a84ad00461c242f6895282b3007c00880e3001e224c2ef827105aa23d433487a30eba0d4c82d808d06da15fc788869b125e1b5c2f740e3801e09c40b68cbf01c60564007827102da32fc16a89610cb6007c46a8353127624bc349836d095a0a342d881c90cd6093c3cd87a30ef21d7497784df1d22292a138c6e70fd60ada0b6ccbf02da32fc16a800f003e09c41a9808d20b60db42bf8f110cd624bc2f787a3051a1d74127869b051e0cec4c289890f72261a147ca81150a1ee45254271997e003c2de85d90dad05b601185a7051d038e8ac8270801f003c00889e8801f15d40078cb514a2003e0078fb30f421e643538edb02da0cec19c8319123225643f987f108d2038c4ab4319803e05b419d895106723ecc3cc8edb001e0b8448c85ab252e27044a7416d9f661e6476d87a10d4e003c0b688a51042208c526826908d2038c525416d9f661e6476d800f003e0b844528a450b5605b217fca4d14920bde2d18bc682db4a5c4e14159804615c417b400f801e0c8418c8cbe801f00440ac800f00460bdc2b88834801f0564007833b0cd61e6476d87a10d4e32fc19c8325196a0b543f987f1011a11a425e400f82b200440078a470ae22932007c011148e056465f8269149a29440f5800e82b305640b680230b4643342e5828f243905b60ac833b002219ac3cd874102da1f3c492416d867616444a6415982b2008c2d190cd0b960a3c45241599c9e004452386670f420b84452808d0b56292c3b385b115bd003e0078a4a803f007c1a281590022224a0acc01f064205b400f834502b2007c1908111114a0bfc42e801e85ff381c10288ff13ae274c4e585030b761b020b6c65d06b5056663c801f82b2004400f8835004505662ba801f85fe007c276801102b2224c2f0872704d20b5442c86670f421e643538edb0e2a111c19d88ab128e200c4008971131e0ba47a08469067e05b442044478e4e199c3cc8edb0f421a9c44982d504d220c44198a4b08d2111c549416d857e25840b641598d46007c90e82d5088e0bfc385866709da1a8c90e8859064a0ce419d815912b91a8e276801f05fe2934452826905aa2164223928b0cce0564528452593460cf449841598f461b6c3cc8edb0f421a9c3cd8779097a25bc8508469039205643e442ff803e004417f86a30a4a291c19d8963115621ec4b84525997e09a416a8937088e0cec29286411295149619d86670f361d8c4ab85050a4924de52581eb088f0afc4b0835302d907ae2828e4f14a2199c77385b50d5a1e6c3d087790d4e3f2c30081eb088d20d669488928d4734a465f42ff89da1a8a17bcd2906e1007e00889e909da32fc17b885904d219ac3d087990ede1a9c351883505fe007c19d893706762abc4ca8973093e140c91e843512f5007e17f8cbf10b2292c772801f149120d633587a10d4e1dbc41a833b15b612f449bcee5003e255241acadb0cd61e6476d87a10d4e1dbc3cd877914963b948508adb14a2007c41a84688d472934192c33b12b10bde008866b0f361d0417b87cf064a0cec49243258f9e296487a8a6885ef0c94335879b0ec61e644b389370c860cec49b850321ee0bdc351849f12bd259e51f88c70e8224b48b88a40864b32fc2768324926f29243eec33b12a90c9656d812d00220a3c2d3821b064a21043e78d81164216d459143258cca) (ReplayFast.packedGroup 6 0x3b4431184730306061c17c867d1ac6353c6a38d31109606bc14d877c82db1d545744169954a235c3e88aa682af17945674117803e04cc335809d06721e643a387a10d4e037429089b313ae191c1748117139e055c83485af06a6245c55d41578672273c4e4816d13a6140c2b089ca822f26cc174864713ae19ac3cc87470e2a045c4e490690b5e22dc4e58f4102760cfc1848fad123a0b0416f82cf13a615440d58547139a10d42354117939621ec45b409d8266007c335879b0ef21d8c06e809d20d2045c16a85a7149614148af8201149a0d4c144828d049e16143dc85b122a2292208bc0dd003e027483481330cd61e643a385210b5e28ac4638117148a0d4c48b8a4325be290208bca2b0c8e231c83485af0cd61e643a38a4102760d4c3b2891d1486292421a882e813b04cc335879b149a460c51f402185aa09c200fc133013a0084134801f01ba19ac3cd8763022e219458e886916722acc433864702ae2cd433587a30eba1e84353858882af169c1ec825f032a080405e8439033e149a08bc66b0f361de404e802104d20374528886515e62acc86a864707220e5408b8b350a0a44b4175842d086210cc588847d040d045e57983d90402055c08e88ea813b0374099801f00423ecc3cd81690f323b6c3b1826903a6045c04e81a50cc60fcc0b7843b0a324b220e9c0dd0266007c0108fb30f3605a425487991db61d8c3208a4d15620ba40d28b31171e1c120d2c2d5107e169c1ec825f034a065625482d507b2097c40a90a51236083c105833505ea27d40c4801482d3045c01082d5003e3ecc3cc8edb04d204cc06e8169032a02740e9833f23c23b8478d8fab095a12c42d88afd16f223cc58441d39f661e6476d806103a62b9c57689931fe9074e7d9879b0e82074c0f5409d9f661e6476d87a10d4e1e6c3bc86410d5a44b485082a1040611a404e870283d723943e88b0a80c305bc25189011372018419a87190c6a328406390c283a73ecc3cd83d904be246c100833507a2055c0b79063023a23720cac1331f661e6c3a08aef11ce047452941699f661e6438a8edb0f361d8c320826901ba2aa41748dab163206542d3883f07b2097c0b481a584020cfc1a58526832b3ecc3cc8edb0f421a9c4278469162d05a67d9879b0ec6169c1ec825f159e080405e83351bca059c4698b14822f3ecc3cc8edb0f361d3c3b1802105aa09a4099801f01ba293452281eb14960f6412f85a7107e080405e8de50a4e2924280861b06962de408b833f11a6290c0b48334804323fc010801f067e478425680dd153212c400988f324ed008647f8021003e2a6406e8013122e04cc92f80dd0026245c0998a431f6e2932030c16f09460652010c0dd0042198c099801f0cd61e643a38edb0f361484210847911fe01840d2836d1cfe090c5a741a5a5a203740eb81dd1c9a06948c084cd0c82198c23c85210736285c41d871b16be3a820d2c3dd120105368818a330299065619982f50c3d018606e80c1018a3284167833502de134c8c0883b142e31a472985fd1d81007e06e819505aa3eb43fc81e1094e04cc0e9885920d20d3c00f81a51ee607fc8ad8719032e0a1421c833704aa103c31982f300c2152a0ffc85901ba0b547d6834f034a3dcc19f84ad23c21fe40f0832b04aa152c12d84390e16103c332879b0f421d8c3b781ff165e170c58186051669095606e8fad069e06941a88fd2834b129c0b787190355007e06e819505aa3eb40e9834f06a221643fc84a710f21c2c332879b034a100c21c89e30126323c08a832d051a08040ab801e834b06540e9885901ba21d443c927309aa41a43fc81e1094e04cc0d2825522b6065c14283e305ce0cda0d2c0dd09aa1c2c332879b0ec60b547d6834f10b221e42f8887524e641a425381e11f260694196832b055207fc13282f083ff21643fc81ff054e0a3c1c6918916690bc652a8b348553037416a8fad06560cb442c84d50e1619943cd8763069e21e42f8887524e641a425381e11f26069419f87f923c209940ff82a714620a3c039838d2312170447d42a78bf60182147c7f9094e005404a8a3084cb1c2c29080dd1652080414680730b9206241c285c120560bc447d41d38a4203740ca82d51f5a0cfc0e984ad23c219ac391879a83a703743318b94834b3ef41d68196832b0bdc06e8133051e0b7c167819504fa05ac0b382a903a6069419f8361065a0c9443c861915d62a542d081270c62350a0d2c0dd051e0b7c09981950552074c13e910320d21fe416781671c9a07848638243046e069443c840f0271074e1f1914b1461069606e8167058213640bb8663082a1e0c0208aeb0fca1c1c47f835f07422b440d280d303a61bbc359877504ca0cc431985a084cb18f42c68265065e204403089bb0b8235241538d3285530a3c06e813309a20652147c0dd0ff23eb41a8828f20d20c64059830509ae037415484d4860b13ac0b7844122ba049c52f8ac685531c2c33287a10d4e1e6c38980c901660374834863d1f5a0d3c1a8833f02661fe40f084a70cc621e443a89e3082a03940758115024a113c093819911de0574195832d0c6e198429e82a907a216842d883d70c023b841238ae31542080405f42a98e1619943cc87150f361d3c15484890672271c4fd898311850aa638586650f321c543cd8ee123c20ffc222833902ae)) (q (ReplayFast.packedGroup 6 0x1146ea83fd18f635140a88d95036e02e41da43fd8006386c02283f39baa0e547768e1d0f8a0fc627a901907e20fcc784847887e713d423886710c5a3f1a1f8c4f503ca109c946847687df3bf400c814687db01146ea80031c3601cc63d8e1d0d220eb21ecc07318f50bde27a8e1c8007000c039827f98f603f61e78e2080070bb470a8003018640c41ec4025872a02ea001ce1d072a01146ea82ed1c2a0bdc0128d95017631ec0a88d4506ca115400190c70259000e17b80451baa00946ca8bdf072a0bb470a80bb18f605446a283651c2606bc02f8d1501a207940bb818321f6371c07e83ed1c3e0fc40018e491c32383c2c7827f00250fb60688077072a40dc70b83ef1c92383c4058e2305563e3c88d4025808a37540db8147004a0ed60e5814a85ef0e5409e42ed87923882022c39505da31ec0228d95029e0bda022cde900890bde3d38d44808b0bb463d8395076a37bc7df8e1f1a8a0e5405d8e15008a371c0bc80731a2a033417b8e1907bb388470a8f07077e385a1dac2ed18f60df61ca87a685db0bb403681c9076a0f7457c806d03920df21f3c2f71c310f7603681c91bd20ed2176c06d039205546a283b505da40121cac3951c3602cc1ee8e21079240c470a43e182fe3db456143dd872a386c1ecce17078638821cac0eb18f60f5c830839487af31ec1d6ce1707430f1c71043959c2a0e461e68e2086fb0ed40aa837c87130cb4707437da07235121b0cbc10cf90d7e10d8e8486970d4c16d80f315be101c21c89e101ca2052087c5a704be2b3c48d810f0f4a10342f9832f9dee16e2195d0e70f6a1a9c6ad8f99110a0fb2192c32121d90c6682588d2861319443248ae4860b0b8427b867b0c2d0be6259929081131afc19c808885ef0dd412b826d01150bce5b08dbe856b081c13a83b71d5a00b40a48b4682cb0ad40b28c2e85e3006c7b042eb8222007a173cddd005e3252163c9b700fe0b1a16cc6df20a90ac6570801f15a50aa623d84cc854f010420984fa85430bb450381ca85372cb459b908316750a2e364828a8527008c7704263a44a498a129c32d033107fe0f0919a821b16a41a982e11b9e0e9494c810d0fc6099c0d641eb842200420efc327000d076640e867c82af008c3564143810a16a40a1909502ae0f9c1f080b3018607aa0cdc0f70fa9055e2d48157091e43420abc5a9033614d40ab819b8b524254318851125ba12720abc5a9212a47ac02c8a56828716a40a185110d9210048d388f102f5050e9008edd071101260ce8199020a0122095cc9d194611fc62940518286249a025c1f10256129c286828b003a0164025805500a217a443181df03b2055c23290a3190e031415c84f5215a2f8a0abc0830b4643840a180ed215504ae00985a3025628042868511124e12a486c412b802604ac0f8828b1b4e055c69a801d0096218c0cd84a902861b1c604419b83e2004c69a815710c60a2c025801d0256369c65080830bd2066c0da81ff04a6172c8d5813884a707c4145804b0c2a08f46d38a1083ff369c2d182931f0e2a242cc84030c6207fc5ab41438b461654636412b853616a431c82d90d9204ac11f8eed074904ae14d85a90c720b64131906906fa144494290d90d92050c032839d06f23c8c09587ef03f6368404187f5253e11c411e83a50292280c544825285370a2c02a8051146222e4147c327253d0a2e0f8821480c30d4c0308a0c840b081451d42899fd20a2c7794265856230a413241bf837e05d44df42858162415a13ccd3b18c605446c4420787720edc0598dd083a701740318c9a839709e48ea832103a611d409682b70aa6072c0888c1483970c842a991d52216072a0e9c16923aa0c840e98111040e11dc73f41d382d20c8414284a52076074a142d1d5064211dc63c8a8b147909e68ea8321051211d46ac827906420a1213cd1d508ea0c8438f82b70aa6442c13c4289864205a41448207894a40ec1034289a3aa0c8423b90d7056e072c142c1111cfd09e62668e7d104a1f2c08e883b169a22f45a8422b894a13ea0b4c34d06420dac13c832103b605a432f822b0a8a1e740a3416982d20c848ea8faf05c21e7a0b4c16911d9065670b83fb1c3d05a68ea847504f2076c2528321218e3ebc42b9109032a05a213cd1d508ee0d34190885d24621e7a138c0d50e6616ec0e24265881e13ea12dc8a904ab0cec463420b81ae1172103c63b0cfa169413c41d3a3aa074a101c013134d07fe10a8da7252507ae2d180ed0c1d0596000878104ee352a04ac51d02d623bc392809502c9074e3ec834d218e3ad20d2c29b1c89067e49481191181065625f83fc82db11e448684c282d30d3484d827882af015410a414d810601fc14841338182030c2fa401f8aea007a08bc3b31dd2103c43c40e9881e104434b409d81e6028c56f406193ba2052010c0bd0871007e04e801f026619ac3cc87470f361d8c06e8663022e0b540108061095241a42d383530fda0a240e4814d0c8e0ba40ab80e908ee1c12074c8e515fa4b7c0748b0b022a218a0abc8df162e2bdc8af82f901d105363bc876315622abc8af8201051a093c97787b90b624544556406181ba007c08b82d50cc619ac3cd87990e2a027401083390f461d743a083530fda4b4403092390392075c0a6815702d2191c1748dab02da138426f84ad12764aa442f888b1652) (ReplayFast.packedGroup 6 0x15fc6c18492813f094c148409791a62de2047c71f0f25022e08d8119145902260e382e2809301cc02440779da20af411781f9066101a612c834f066901962da80fe80c700bc00e8214808b2d14653403d8cae4ad474b403787520af460840358c860c22012c025195a287a001c0351c36000c01b8dd50d22387201ace21004a0f3c63d4025804a00dc1f94003806e375400180f907ad000e70b80371baa0e546ca83d70006118c70f8e1d1ffe05dc03980371baa402c01a83951a2a0fc4044400387ae00d46a28d9501ee019470c8e1706ee0fd403180371baa01f403b86d30e6e1aec37a83d508f615ec0018e1f08fe371c0228177030a345401e808b019e023c34c8e1104d2079c12892c11c1d011601b8dd5036a05d400c8efe8007385c0328e1906ee0fd46ca8045076201dc369873707aa142c2bd86f508f61b6437e86bb0a7a0f5c01b8dd5072a06ec034880b1c1e02840668e130006371c940817480070a8c2d8853d006e37540328e19006a351400181a9090240447e083470ca20c0468a867f0ed6011c04b809f04350336209868f13c102860bb80cd0142371a066c177006e375401a8d45010206145398d151c2200f4067808a8143000c0af40699c2e019470c837707ea36540228069076101de0328e191c2e3654022837707ea0ec401a8d4501ee000c1ca8219028242cc70f8dc71c2602044db80698a823882022c0351a8a03dc0328e1906ee0fd400183950e561cbc39b8f0b07aa08640a090b31c3e371c7098081136e0cb48ba4037806e058468a804500ba0f62022c045006e386c26d80db00ca38641fb81a700fa00d46a2800300d20604812406980d238540508c3f1c460a7c03b8e10814300dc0814077806e058468a80691c2a014c152817880d300dc0b08d151c360f2c1ec4037808a069c01a8d450006028401b80691a2a162c18e86bd095e1b5403b8ac31c2e365420181bd208d00de0328e19006e385401a8d45008a0fdc0668d1500d301a403b8e1680d30e545ef8068819b0dd42c5826d07a501a6774801d080601a481981fb013101a60348ff28143019470c80371c2a0dd402280351a8a371c23f86e30dd21cf412b4077806e03f470a4037806e365401a8d45008a033456186d50dde0484001818901420b4426c839500ee34544da842108460b5c20383908313011401b8d95019a00d46a280f700ca38641fb81a700fa000c7bb80d30501033623180cc806f019470c804507ee069c03e80351a8a000c7768c7b006e034c0c48dc7037a3e040408395052e39342038e2305560a941c48e12831331ec01a8d4500ca38643588044824300d46a2817702fe1b1468a40459c3a387c0228121020705840818a628243048470f4179a27a383a0b0c0351a8a05fc0444121872a316a022c395006a048481b840f07660e0c0b08d430089058681e916f08ed048620791c4820734541ca80471df9019603283dc81fb0efc7104065806a351407e8d151e0e0194044817f1baa402c53140659c3a3c1c03240fd80a60e5404c914b06f60e7444d860881f30e540db83ee81a3182c76f40cda0c2385a044ce1b01a200d46a2803d0006009463d9111223500960128e1b05da3852032c40100ca0fa46ea4077806a351407b817f007a000c56186d31e161b34044812080cb385c200839517be01940668c7b18ca10942118e1f00ee3454023809b075617aa066c0351a8a01b406980cd0d6a1bc407c817702fe3454362917681f310041ca84230006136427481d1034e387a066c0350eea3512032c1c9006a35146e380f902f2068403280fd0dda1b840b080cd22ed03f60e4806518f6034c01a8d451b8e06840bc840100060e543ca81d080cb371c2008035072a108c27780651a2a011c0cb8098819b11ec775407789b201dc17b8dd480ef01dc1fd8063006a35140018395034e03340bf902503a20a5c3778aeb0daa06f46ca846313e1019601a8d4509b2000c70e84f51baa3d3c340404f874a08fc5484045808a0de445a827f1c35011670e8e151c360f2c63d847522de081a01ace1d01fa00d470a845500c900d61ca80350f4e31ec0278d1509b2000c0228e1b09ea13a46ea8e1f034e075400186ef0d664162027c395009e41b207ece17072a1e9c1d08c7a809f013c1428e14809f040c68a818d1baa06246e381a1009e05dc01a80fd20c20654140ceed18f5065626c800317be034c0e886ef0de21acc0ca8e0520a6384470e8dad20e506564da8bdf050e0a041448e111c1e065437f40fd872a03f405d8c7a81fb03f470d4103806a0a1470a837d02060b641be8c7b050a385483083ac85b3461c81b8a6282070df40bb81831b8e0b640818d9485b30b6463d80cb0d72446a1c8ce23053e3842142c3950f4e0e4463d418f8826393201ac3950f4e31ec01a8e15031e0f2c70d418f806a1f141ca903322ed00d61ca80bb18f60eb401a806580ae40b201ace1d08aa385401a8e1b008b0e543d383cb18f500d61ca803520661f148bb4035872a40cc22a805714060a14210842315d6101c0328e210cea15742a080231659000e70e80451baa0e540018e1b09ea00d450181e4806b05dc0228dd50006386c27a83fd17be0ed40c1818f1b8e0f8c70a8dc507da34541fe8c7b006a032c0018e1b072a3be42148e1f08020f9a1dac0451baa000c70d84f51f0e)))) (q (q (q (ReplayFast.packedGroup 6 0x21341158079109601f407a8ecf21d611c4834833b0ff503d63a8874b067621cc42d80f5086a12bc7a640f590d641a43fd407980f201f4463882b086a12bc7dc80f50ea2207c3a583231e9a45bc42d422b904601f403c87310ea21d0c3e887cc844b0884447888110e201e48ea822b1086195495484ad044908ae44891d5108621c403c84b9044b17143ed422190c218e4110884b23861fca110c33b1045087e41e821d8672206a0fcc33b1079038e1a78c76800f0b8482d90bf24620d4407181f918fa001c8018615002607946c189350496093411385571b4e17fa0fcd23106a242fc07781e50dd622e4067871d08e20e6c2018e5f1cd60efc73f40e3a4620d441a790bf007228e418780e304c2107427a84f30c6a1c743c681f881c70b8430a830f24620d441a78c79027a0b9c071887f1dfa1c7400d85d5045d038e17080070072093407185fe8437005c39640b788da10fc15a8db48107020c04280b70172167210ccc6f04f1081633d845e83f70d54190831a83f304b418b87c11ab906ee1b48d8b06dd067e0cf89ae831f06ec0c741f58bf219145bb41ed93f2007c4f941e79ada30e48ca845a83b310e419941d58376360a045c8a70116250c08e892a83a30a5452d828c832b0cfc0ca41c78a4a0ce43c2410780560494083822082a3361462e81511a6d02c61a989970fda1a4c05881b103c906562b981951e35055e2bd815681b7042c06d41bd8a3608b20dbc62b183106c60f08932835302bc39f41a7901a084437c41a188ae2b020cdc2d5087a084412241958a0616ec3d887b30f6a1d8c3af8d3c831b46e41af4189a4720db40dd85e682f30eec13a851323d5058616d81ed01e5050662a83bf18ad04ce0998e75131904ce2b4856d132104865d28c070782300208dc8c1135e04744f540ff864e11d207cc1f5048d03de07b89c481eb3f0c96f40d390ee1d6c00940cb8cae38c2038c46d21d50176150801e80872c340f0896f149500f632a8474807316a464b811b01fe03e401e8039094a11b427c40398b5203e401c8a9102c200dc038863b01ea26ac0a0818900ba034c3318121023603fc29085f70086032c1d785790ee21ca41e38c2d18661e3c61140cb878e30942a18afa80e303e42d48039152200f40388037a3aa00da038c0cb11b603e40b085a90072050407f81210c76062401e805d01a60f1c96680710a8614fc099814f18b1032e06983af00e303e42d4803d0c7601c202ec0d30b5200e40a0816101f2048407f863b007a017445781890b82032c0bc41899e4605248e78659191105e62e088da81b70c2c0a440d381a603e42d48121007a2e2407f8dfb00ba35c466281550c7607ec12d403d8b5200f2069c5a901f2034c01ed00d08da00f2069c31701f200e454885a902c2046c07f80f500ba22bc79192cd01a613f427c91931e7e1074253862f037e089416e861081a716a45c480d300722a4431d823d0cd9034e09085a901f218ec33a9073058901760b0811b01fe010e1f184f9094e1294096403982c203e43378f23007247540a4403982c203e4337863b0c6618ac7e480531e7e144c54e850f043e14bc28a8121023603fc2d484d90072010c02e83c71866308c2318afb0a8614fc61280db186d017661583cf20e635aa021c4d90b5203d407f811b024203e428a850f02c214bc10f862b0a2619bc54e863b0c663f240198053008600e4331852100ba034c0bc818198be053c621417982aa1392069c4d901fe046c09080f90a1e0584297866f043e144c54e863b0c6618ac7e4805300720f1c02184d90a4216a407a80ff0236048407c86630a2a143c0b0852f0cde087c2898a9d0c7618cc3158fc90066014c01c805d01a6150c29f8133029e316406d8c6a8267313c61d80db857a475411740d381f219bc31d850f0b5201c60fd81c480bb236c02e807101970ebc4714071983a317c6218c7302fe068c725826904e6036c646405d8bee017403883c70196068c3ba86b50de20752065cd0502fe1dd43598db70dde2262038c05d23ae1ce403e83f708c606c46e98f8100e20a5c35786b70da21dcc0cd857905fa08741178dd680bb1d6406980cb1a26118c67e40398b82236c28f8d7f00ba380c6938dc30072383202ec7a900ba118c6908dfb1c1600e60bf803880bb341c6c68d9302fe2232021c0f90c5619c40b0866f0c7618cc7e4805300663c8c2898a9d0a1e087c07a89ab0242046c07f85f709b2344402181811aea3af46fe8eab1a4617046dd87a902f1010e0298d11028e37a47d2814914da0c3474a8311026638a40e28d73185a35846bb805d008506060c08189078e37cc6b4817f1a3906261e38df3082e36c20c0cd1118c233246168cbd183e31140d3814f02f3118c1f0416181f216a431d85330c563cfc83985a923e22e24090813881f3299c07c815f92b60cec52740f98022084400885a901ea057c08d80f9188d057e2d48a0102be048407a802301fe05841a1847511c10586500857c82bf3d54096414193ee14d2090c11b01fe16a45b785352086144c0268eed04560e7208dc5a90c763bcc63e40ff8b5218ec77a85a901fe434207ac2e10b52184446c8617083e03b407a810386a20db207fc4f109ce0c1207ec5410f2d03e60f880da81ef081456a40db84ce4b0475440cf8b5218ec17081d8819b16d419540a18372) (ReplayFast.packedGroup 6 0x1a4c0d692a925a200a431d809d02d2131c03381ef1c9a4adc0f18cae805b00b4014801106a6466a016c02900220104317809d03c2078c025867b0b4a14c4011802d0c5a406401e807d08bd00f601e87aa805b00bc01681be809701040ed81e10c5e0274025802d02ea3c7a025c0411eaa00a400882130c560e7429940418052010403f804b0c5e3c7c0528d6f0f7a196c3318caf20f2360c051847714fe187203fc0290082169431d867d0c5e3c7c0c38cae808300a4008809d0c5e1ef435090a2805300a403f835911460b54014807f03ae0d641b58189003e1c9c45182c1018602bc05a80410cc60b8411b8243084e06dc3348a9f0d261e840e085b10d4e45f48348473038e1b9481e8a36838f008c3018b2280ff01fc0e381b78c7e19a43cc87470c5e01040c4801f013a3c7c0ae8a0b003e1d3433181b725d60ce40f641c78082027459f41b7946a29d453492df118d01fe0c4804106a601fc011801f013a19ac3cc8747162616cc55541ada5561a5203fc029013a169c0d6807f06da0b2c2f183db0d2606dc34b41ad8052169c020809d03ba4b442f281038d261a5c93783db036d038e2078c9080ff020403f91570331010601481e1094e040c014835303c2129c3fc8fad01c6131402041898cba0c841ad4029813a00a40c481ad06a628340fd862f1e3e1ef4311800f04f60a0c1b6821d02ea00640168e8f076e244c0e341fb80ce265a0e3ceff027106b60c481a981e60b6c56f85ab03fe0d4c0d687ed043a028a0c4c189003e224a0c4c2b7004e005c10a800e805306a40c482bf038e00a41d981fa838f0adc0d4c01f1126062415f896106a624ec96881a9195506261a98189003e0274449865b0d260a6420982d5043a133a0c4c09d230a0d542a28f1303f504de2d39155216a1794541869281c726841b6409d893e0d4c04e80e3002604dc44586970572428c0074137813a038c24f8013031204dc0e3835325a20adc00f8727095a132442b836d03920932071c09d06a64b4415b801f038e038c0e3835325a20adc00f809d0bc6062442b85e52472224a0c4c4cb02e2217a09bc1c7093e0d4c01181370312177424292d1056e007c04e849112421fa496d85e483130d4c96882b7003e071c04e80e38d262da4449409d86a64b4424f809d004604dc030409d86a60b541b681c925a20adc00f849f038e1c9c04e86930d2e2da4129409d86a64b4404e85cd00c102761a982d506da087496882b70922071c24f818904ae430c44580e31e2202742f74257803e1c9c0e484ad03620932058c21d093e128494b8ab90d1202c20c4c1c706a64b4415b801f093e1c9c16a836d039224ec0c48253895a093621585de838f18ec0e391c3093e16942c18012838f0044108824d04a6164c35481c684a709340f58805067a175a126c011094218ec126902f15990936331849f08ed00de170803682f3330c6db81531bf100de01c85a90c2e1ddc01b85a90c2e1844203906123e205e201bc5a9112a0c9c1258037049909468ac80f3140608f2122c327000d03a607483ba82870f1c1df8cb880a316a48048050809f16a429a8039047e1ddc0274051828600e4122804b00a200e46e78c7d05c21a2c5018a8906d9050e2d4900906a600e434a82ff18f9014604092b68097012c59e928f186223c4028404b9862050c424804b0259050e59e928f0b9a2cf428888d910924a1c12887e308921004221896b0386050a128d1eb1dd64a1a122c0c1018a0d5c2ed926e808700e45268043123d08f60798a8915bd01d603a9024800b01d4002423580ea1df2054c075015108b603a8f5c8457284c474422588362932110d0811659087e33f91cd016d087683c87ec83ff176c166861082d30d4c0ff410f823a0bea065c62f0f7a1a8432d83530bde1a5c502926e80c30d4c03088d5021d02de05b8b8514fa221c19c8a0903d62df40b4801e816f241453e8b65016e2d342178873170236a432783af0e9211ac09d82a1159102de05b8b7b16ca241453e8887064e001c5c1841b03962b2409d833b130212a446584211b3d02de23680cb1e922d945c083af120a2b2409d80b68437086c139827717d1086e5e8826f17a507e66d1802d0ad60c4a0fbd2f92229073614590a2825304a487691d522de426c16a8073039a0e140fb823505190736073813c825347548b782d50575041e32a8b6904c5010634b804109f5040e1a881670206065c0cc913f066903d64cd89990b6a2672030c35300c2097c4458acf01260cd40e085e4815b097c21b409f8afe26f203ec09f025a1294178821b00aa20a403e8458813f27bc096407d825a084402a8129020a035c40c86c90606041a03ac2a100ea007c42a807503d6203c19c882280f70ba43524079a1be03f203ac07900ea01ec03c807500fa208c31c884b1fce027c3df91d30fad027e08e8f4506761ffa03ec07900ea43ac23687f7104d01ee42587ac80eb01d40fc880680eb01e403a80ad043e01ec44e838b0c4a008641c85a704be008203dc21f015a0cfc03c84a703c201f403d835306a20d341a788a1108e19346af889f0f5e16ac16d8629013e09840499187058e184a056c83d00f23eb416a821c80f3088411280790fce08941108079110620f442580f510da02b40e69069100d02b6110822500f2220c03e80ad10f903d608e8f4480f3)) (q (ReplayFast.packedGroup 6 0x1cc00c8033009a08ec0338145003e01dc2bb856f00c200145ec8bd5008e0f245eb4005805e00fc5f68bc3177a2f741c78004807f0a7403c803f175501e60f490e30dee1bcc1044077805e2ee45f78bdb17ca04245e44067805e0bf40888f8480c7230c4f6811d1361003e007804080c318ec31e8577004615d42b78b550b962d4a007c03b0cf218f41208049001d017e31e812c808300ec31d863d00822fd45fc83c907862fc47f68bf28083101c01d80eb084a18ec31c863d17f20e6c5f88b7f121a172c011403b8c7618f402f856b008215ac02f80a520c200ec0178c50807700ec02fc56b174500ee01d805f0ad6302a02fc3cb0c7218f4853847517fd00ee03f803b005e18e431d824701f615ac312863d0cee0e6c4ef84030aae1094072805f1e0e166202fc677005e0a5431d8639004611945ae804b805e086c5d78ba904d62eb2023c6390c7a1232020cc0507820e6c5ff403ba14e028c023805f00822e9405284030c4a188c119803b0ab60ee201dc03b0c7218f40fc8bc908f2136427a8bcf02a6095420b404180be100c02383cd00962e8c0fc86790c7618e431e88c908f213d4020911503ee04b40828c8f0849017e023863b0c7218f45ce8c0100962ffc0fc8bc5119211e40a984f51795012e31d86250c4618e407d82330ab5011e31c863d157900be8548047005e0acc031804b082240c402f8b9d013e03443c1405f805e012c208805f0c162ada02fc24317ea00bc0258243082240c402f80628097012c031802f0c76189431186390abe03ec3058087005e18ec31c806301f6182c02383c300c22e82025c0470095018e0238078805f011c017804b847208dc5cd402f80c618ec31c86770096090c0178b8901f62fe2017c063005e18ec31c806701f6138c16b8b2d0aea2852033c0770097011c31286770096019c2cc8ba5008e3c1c5cf863b0c7a0e6c04e4067808e008c5d240638c4a188c2ad806324a1012e023863b0c7218f402540638cee18947838599008e18ec31c863d04722e94011804b873624345ce40478c7618f41cd80a8805f18ec31286230c7a09a40178063047e41041188ea5076e028a017c269005e012c02380671dd200740588ff3172502c60338ee9003a418405883cd1fe62ee2058cff3176502a631c863d08ea02965ff83cd181d019e0238067136a028e090809d02462e7a04ec3bf078e2e72033cbb9176a0f1c5c9404784862ec40238ff280c3090c5fa404b84d200bc02580df00c218e431e84750c39018631c863d091629aa025c63b0c7a2edc025839b1765012e1e48bb8805f0184134863b0c7a019c03f802f0736027404f804b1739027e1e683c91741027631d863d04d20184033807f005e0e6c31c824317e20f2423a8c0a810f18ec31e8c03079242f2017c63b0c4a188c31c863d005e429c5fd83cd173e08e42af8b7e805f0ab48548ee91e0e1e0c756802f1dbe1b1c133407f8c7218f423a8c0e80cf019c1e383c1214e3002033c06700f32e9403bc24317f101ae31d863d181a0ef41cd8c0080cf18ec31e83bf0786019c1cd8bfc80cf0efc1d380870cf218ec31286230c7218f407890a7173a2f545ff823908de1e9c27a855f17c22efc0ce8bcb0a8605fc7c540618c7218f4030827308ea2f62030c6390c7a11d45f5404180c20f34020406182a22e740aa8bbe80bf0f245f8404b879e2ff2020cb9711662e62016c2251489005e00b87ec804b004c1314017802e07848e6802902bd005e8e6802d002e00941a992a903621a4a00bc017005a0d4c83c91cd1fae07947888d8301de0104793804b0d262cfc05882a1021a01dc07c404b86a63c9c316862f1e3e31f423b878d0772128461e806a80833c4400b802d239a010424884a115721d5c24d847703cd01061a980cb163d00b68e68029002e00b442f804b00261884020404ba0f20d4c01686971116028c15c893b239a005c0148f11025a1c7c2f78c7d02d900b61a992d1039647340148353002e00b4009862103621a4c3178f1f0083061444b8bcc805b3dec01488e908e60d4c96890790cfe3f5c0ea81e5013e04b438f80c9106e34c46a78d7900be06bc14e83470e421c3c05484190591009e924899e802f21bc00b402596d211dc5c64017802e00a40138363004a21140eb85e50d261a5c01684a3099204dc083402d802e0c9c014802703c20d8c012884503ae179401681030b4e4b4a016c029149d009e0128017064e0d8c422802703b6179434b84e7098a04dc0148262804f009483c81e4804b005c1b380ef12da07741938029108a01841314017802e212446291b9005223a400b82a10b4a4a6438686c90c762cb412582df0cfa3dec0128c8503ae076c23b81a114ed009603c8d6e802f00a48dc8b2d002e1b9c16a85a7029a426c1ab83590926039c54185e504ba08bc01290df01c5005e82d802d237200a41b280171c0e3dd4429877f01ee18bc0138ed10f79009e1248f0f1cad005e0168063046201040138017042901061b282cf005246e459680e9237200a473780fd0bc629cc49f8e811b4a118c580402da3720b4c07d4029805207ac016403d88ea152a016c029002200b41a992d125521a4c01e804100260d7465781dd031d01060148011007a00b41a9869325524b4431d809d03de3c7c95b81f305ea169433e84ab151a1b2201ec02d06a6) (ReplayFast.packedGroup 6 0x2c600689d88157003452740a9801a2c02052c00d166d028e0068b1a813f00344ad409d801a262a049c00d1335023e0068928811300345304087801a289203fc00d145101f60068b3a80f700345514079801a267203bc00d13f101d6006893c80db00344ba406b801a2522033c00d12d101960068b3280c7003456e8ae10b6a2b92030c43b00090036150800c809b22c4002403d892a0012014c54d0009008e1528074803f129c81d82d503c21fb4513832703c20c9400f8b2511d2008c16a8fad067e013425381f5007a031405981ab005200140308b37167615cc066406197222dc456e807b149500f6513832703c20c9400f8b25094e0b547d6804d007a1c640148089065a01847b18b3707ca15cc599891514a900f616a8fad0ff210e2011ca27094e078416a8fad064e00a401181d10126018c212803c80c7129c0f0832708ea1302030c16f09461a3443a861e80bf00ac1c3405d9cc2396c23f8dc880b7016c02e847f028101760a18cc280b732cc1df8cbc8047008c5104059803a40d409c4001800230a2028c00104c9013e00090c0809b00041c5404b80020bba021c0010c4d0106000854e807f0004833402980021eba011c001203500560008636802329bc08c8974801b003401480110402010c00f80150aee00fc5264015801a004400f8023002900fe26e82110a92043c19c88be804700a4100866b0f361c4c0118641007e043c19c8211139100fe108852c80472acc579914711d500560148011003e08445288043149a0054525804f1149005600f80150022084c335879b0e82003446386c9071a0e74225804b231e24b41fc8004802b28fc006c01f001a32c400a400d8022007c108801f002a23640088213041a20a4021800d06e200a42bb82e5134e106c9418c21095a0014365854d094205cc5114015801a0044021801f0052084400a802300820dc200ac4a50022007c1068213001a00fc03e8d430f86005201fc0010022007c252902e801b007c00685a50022013402892990732236401f4051803e1b24006403f951a049401f404d83d6007a006c01f03d6008c014800d009a292c528804f8cd61e8435380430d5a4b5c79882c1171600b2026c011004600a4100804f0c8e199c3cd8713017e04540268012809f00340118029067228740c8404d895207842f48a3101c2026c7f98348801b010c52681130086293400882010046007c01484dd0cce1e6c38984a9017e26b419c811503c222fc63f8a310bd241a408b800d1fe6037c29884528023004400f404b9caa016a023c0010cf9010e00f80390052010c011866b0f461d740d38a010b5231f4170841505ca13840e4820306da32041b74043803e144446c8043007216a4008804b00b240b40bd8d6f0d8e1744108804d02fa0e941d1919b1902011a026c5d10a2200e402782c50812124a025c6c9003d011e014801f1402269a021c01f03d6007c2d482e1007223f405580cf003e00e40288a010b52433463e84071f0e1bec4d385a91902466a020c20302020b9420d8064803f007c020804706722742020c047009a00a400f8b270002012c00f8641008216ac8e180050cd21e6476d874700862b2c48381fd16cd010600f80410aee2c8a020c01f1646012c00f8b1310a209a4020404b8002012c1c58023094e0784023801f0cc601747d987990e2a1ebc02f896f05620ba416a8fad12160cfc7a08b6a80bf00041c5801f1641017600f8029164d013619d801f12a5012e00f89530676011e00f8a468087000416d85ab1382470c002403b91721082002c03b21d60014021804703c211b45538a4315ce2bd446e82e90ca604ec6d48717060e0cfc971404780760a3c01d8005008612a446588b9154e2c1446e8af5084204ec0e783271b3d010e8ea803a807f08342548a0f002a2754224403b80762c3c02e8b0680772c3c00281eb007e00a45008a7900762c3452280b70aee106c7829282807f2c3c01f857700762c3c00281eb0672205c58689fd007e00a405b80418c823ecc3cc8edb096a1e8c3ae841b09761c6c5a584e10b7e12dc06c822c807f2c3c014800503d62804906403b961e00140f5802900762804879403b961e07ac5878023005202dc0028013143a010c4b78938802f0b5400b402f83ae44e2007c5b10b760882002c0050676290a002c91f000a25fc0cd8977001e21cc4bc400f843e02dc0ef906b032a25f2002c2a1123e03744bb80050e2225ea002c91f054203744bb81a712fa00a405b89450c8e1ff4134857b02ae16d401184670526199c0d983410f421a9c11a92d68003000401d863b0c4a188c31c856b000a303c07d855b04762fda002c001005e19dc3084001801e0014020803b005e19e431d86390c7a19dc120807300920a5438f805f011e2eec5de8277047600041b08b6d16b9003e0028041007600bc33c863b0c4a18e431e867701ce09047c18efd10fe01cc00d804d052a000408d871f00963e2415c82670b2a06d42cf80ed06322a2448680fb00d62fea000c677005e0a5433c863b0c720d845dd8bbd177e0004291827714310016020803b005e19e431e86770052003c0e48241000a00fc7c18073052a2ee45f78bdb06c209dc031403f8c7a00a401d806d0c7604441758b59121e2a4c56b811d02b61b7409840058b620104467803b001e09040738f831dfa))) (q (q (ReplayFast.packedGroup 6 0x7c0248f93218e165c02381cb12ca232c06785af0736215c0b5832d0af62a3c1f580b903a6000c6a98ddf1932366c2e78e651c6e158c0d189030045000e018812f222a158c00d8033070a000c01b8c8b008a31c460d82730ed900de1e08de1082e3672018cc2707823552008c07110e60c9c000812d001335740048d5304ea35541e383c3184e3bb46ab400987920efc6ab8ead1aa9001e0388873064e000401c8a3923aa04b445d8d5d0736081c6a983bf1aa900060008009017e0c9c00380090002004405f90eb09e247343998873038a0c9c13880d50ada00c419f909b100a40a41b482c10c061e1c3c487630ebe00dc3e785a5031900de2b685030aca0ce471e8393134900c60048001002202fc43981c501aa15b48e6873304e21924018808b064e078c34287b50d4e180c1608135042e04f2008c009000200441938873239a1ccc0e28649217e0dbc1b5827101aa0b0419f86850ada1e2a018c00900021f040e54011800202fc004c7f90396045451884a703c2002427d80e5003e026c00d8fe901be065c00091030022038443982ae802303fc26a4009822a000400480d9015604740594009803e28c419390eb0b2e13a4039809b22960162000c07100620454000800900e202ac021833921da038a004c071094a28c40f08073032e37a4070400180860c8400080db1bd240840a592d1015e030c0ec4001894a014427d841500e2045406c80091a8618b4318863500c200049618057014e00dc0088053048208ec29b855f001a3ca406840579a8618d425284fb0c5a0004318807101b228c400f80731fd2039421284070b82156429b80188013129402884fb00e2045406c8eed00121702008c011097200da029c17900a6312c0a78c6680a704541e0815502a1014602883211da9014608a807101b2015c27484a500a6350c316863500a2017c10c806702a20f2c161406782aa053c62083bd1885017e08a80531a8618d4252862d00a218c403880d900ae13a412080731462029c29b805f001a053c2b982f280bf14dc00685731bfe37c41de8dfa80a7045402f80731462014a02fc115206e01c406c805709d208642e083cf0786060202bc4a508c213fc27c8eed1e69010e0f08052806300e4006804300e2036402b811900e201d4038803f0061014e029805780e202aa029c07101b20464038809e806f01ec08c807880630ce4047402f9b3e053c6f1402b9cf211fc6e64015801221cc01b4009805e019c004839900ae014c0068573149a28c402f4009805600dc00489b5072e019c18b801501e203ac03b80310ed2032a03bc20d0fc10056017802b006e00241cb8067062e43bc21284050806101c488855d0f8e35bc01e822708ca00c407e80d91dda0cc401b8403080e157423287c700ce0afc4da84a5067e0cdc023815d020a14c422d80151352059403b8a1b00fd00ae0068573005e2934015802f00ce021c5264067884200be017804b8082032a01ec0e7007900be254802f003a049c09f804b01f203b4970404b805e00dc363813f00a6049c518847701a500be01b804b0452089c049862f00ce0dec36385c7136a099c25488b9005e09841984093806e4184033809306fe1562049c60720d1019e2c3839e8097418425480370aba181c0234037806e012c00c8421034e006403380ca806f024c01b82fd1dda02d201bc04b0842475401b40b5864e22ea01bc04b006e02d451a88b9124502d62b480b523aa091456c40b58bee024e0258420810f007c02fc33b0125012e03880d1003215b401c8a4d1eaa16b4015c339010d00660688569001900561b9845509ea03647768a13016a03440158019003a052432f801480570dcc18b84f508aa3bb406c8a13016a0344830802b01fa1134252839f00be0dfc0a4804b062a28ba07ec039063e16da05ac4f508aa3bb41b980d9142637a483084a50ada15a40068039016a065c1d780a71aa9005627a84551dda0dcc06c8a1320c2113401580150032051c0a481c30635005618b803102160054287839e805700ac0de814881f70f1473d40f9880222b2002c497000903de24c800481eb126c00240f382e20012077c3df000903b60b7800481d3128c00240e78942001205cc0c30171025e4048096819f007c13e40c583be00fa05cc0b9054d0256040809480cf019c5004089814a01f425987010fa6033c2d88b7900c901be19d809e80cf473405581a900b70ce4058403f8b5600fc00f915905b603cc56f91ff083a107c15c85d2807f010416d81a70b56036423c805b02ee011c062839b00ce00fc0c9818b00e6279a033c2db1c8e001c13486d71a3609041198cb71c4a01bc0d2405b808211e40d380bf025a130c006839301120cec033404193ca039c02086d722b203cc56f840701ca10e2020c0e7252e001c074832d049e00140d3800d22b20b6c2d5820103e209041078adf105216c43ef834b0652097c020806524b614143b085850ef61cd4294838d079a016a074c5ab02c1039e2e3915919a6039c2bf823c81cf334c0608250801b0034592400f801a003a008c00d00210096006802481c700340cf40e1801a08aa06ec00d01e9036600688e881a3003459640cf801a0a6a066c00d1799032e00682628193003454540c5801a243205fc00d0e3d029e00680a6816f00343ec40b5801a2dca059c00d15e1) (ReplayFast.packedGroup 5 0x19c4316845f024e42d48b78071000a0dac1b7904f21fa066419681290bfe2a3c00940058006005c254800b0ce218b422f91b921d601c47c1800480233a7476283cd199d001600282a90021005e0018071007500560018071084100462ff8f07030600cc008400b80060c9c001807123aa45bc2cb80bb1176108413a80150056002c7374015994a326c00a802a801b45bc0014007800e204c48440078972001a005c3cf1cd1001e25888f88007005c0008002800b0184073818303ba00a407a800d018d000e00d80ab000e000c005800516f216c4052833b0045001600d80ab000a000e00180410035002e001800b0002006402080248033005c000800b000e032c055800586760014052400b801603441db801d0b4a168c00c8001084203240108eb2803b002c1db801d01a2000423b842101923abc010c3af0151007600190690095002e00e851d000e002c065401d80060dec000800708ee082a007c061007900360608f4a800702ac0068021002e016c19d82d500b600d400180050b4e003403c825f001e0d14035864d0bee3fdc046801d04020cfc3394035800e029401f80ca802f00d400b800700e9005e00b805a806b005c05b4011889e060c008803c806701741e5812a8063004409583c51cda372c23f8e66805700ac1e383c3193d00ae07d8ca4800b001401f80dd004701e404e806d08360be200ec25f159e246c20683350b4e020c011802b01e6026400e88ac8057097c567891b081a169c04b832e8047097c19882f5066a246c05780911e5e03bc52f40218166047c04f401f840a14ea00dc0cb000f001c19c80aa801b0ce4003c0b1000b005c00f803f0036003401580650a0a008407480ed00fa44242fc8005067e008c00380f5095a10b431a8687066e093c6ad80ab05d2018a011c005004203b407487190036021421c840b00520332002c02b00ca008407480ed00fa4b44199863501ea001401183d1095a462c068402b804203a40274021807e029403e802b0042028c032801b001a141405485f7086a192c04487b10ef21e448898fca804317dc01585a704be432c04183350c660082015c0a3007e057403e802b00ca02942da8581015100ae150807d0962059c0ae85a704be00ac48d8acf07a216c424387530f6e1a0c01a80d1017a025a015c081012a0082011c0e900d21c6405680f5000a0e0486d840b0f8e058a00dc89b04220b5439d4011805639ca003c0ed01d203da000c00101560004001c003003e01ba001c00101560ce4058800180e221cc1938001000645fc3158009025a23442cb8105019d000e003807110e60c9c00084d9002205dc25381e10ff2)) (q (ReplayFast.packedGroup 3 0x15b49214009800621cc05a400780060c9c009836f0006004c8bf862d064e46e443991d5000a01c416f82e10016389c11f87a7003e013421082a9000e0024017802d023204cc4a88e8109b6379a003c2a908422afc0038e788017000c1708013064e46e48ea8071002e407c008804d14260aa42108abf0015004600182cf22fe18bc8ea8011140e0c9c439800501ae0bc4157815900aa11240e69256802f000c9718013800645fc317800500e2004c1b2907f0665004e001800500e215fc439832723aa06ec2494011800621cc19391d5000a01c416a90ed0142426a005c219000e0042002c003064e000c00b84a90016) (ReplayFast.packedGroup 2 0x1800521d60004238400580060c9c00190eb000e003413a845108aa001403880090446031400a903b1d1e43b484d8f11201647342aa81b91a32003c79780308013000c003800b1dda01c4210800323aa0022005c00b000a009a005c00310e60014038824506e20ce452282251cf6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28029 : (runProg 6 (evenMask 217) (s28029,get4 s28029 0) p28029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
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
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h38 h44 h64 h76 h84 h90 h93 h96 h100 h102 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28029 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4097,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,Z5287,Z864,Z864⟩,⟨(R u71 Z2007 71),(R Z6622 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7484 u44 44) u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4623,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z5398 u90 90),Z1108,Z1108⟩,⟨Z2313,Z6812,Z2313,Z2313⟩,⟨Z3231,(R (R Z7766 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z402 1),(R Z4878 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1353,(R (R (R Z5723 u38 38) u102 102) u107 107),Z1353,Z1353⟩,⟨Z2507,Z6905,Z2507,Z2507⟩,Z3517⟩,⟨⟨(R u30 Z664 30),Z5035,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1698 65),Z5831,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2738,(R Z7172 u116 116),Z2738,Z2738⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4269 u38 38) u90 90) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),Z5308,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6729 u116 116),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7595 u28 28) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z4731,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R Z5416 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2380 126),(R (R Z6844 u28 28) u44 44),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3326,(R Z7812 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z461,Z4931,Z461,Z461⟩,⟨(R u96 (R u84 Z1425 84) 96),(R (R Z5739 u38 38) u102 102),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2560,(R Z7020 u116 116),Z2560,Z2560⟩,Z3610⟩,⟨⟨(R u7 Z707 7),(R Z5198 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u100 100),Z6010,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2771 u125 125),(R (R Z7253 u28 28) u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4325 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1010 84),(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2126 121),Z6756,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),(R Z7685 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4782 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R Z5478 u107 107),Z1182,Z1182⟩,⟨Z2430,(R Z6865 u44 44),Z2430,Z2430⟩,⟨Z3382,(R Z7843 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z515,(R (R Z4955 u38 38) u102 102),Z515,Z515⟩,⟨Z1571,(R Z5758 u107 107),Z1571,Z1571⟩,⟨Z2620,Z7083,Z2620,Z2620⟩,Z3708⟩,⟨⟨(R u71 Z746 71),Z5218,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1822 36),(R Z6162 u116 116),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2836,(R (R Z7288 u44 44) u116 116),Z2836,Z2836⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4547 u38 38) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1060 93),(R Z5380 u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2188,Z6787,Z2188,Z2188⟩,⟨(R Z3069 u107 107),(R Z7745 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4853 u38 38) u76 76) u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5506,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6887,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3443⟩,⟨⟨Z621,Z5013,Z621,Z621⟩,⟨(R u96 Z1637 96),(R Z5790 u107 107),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2664 u116 116),Z7139,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3775⟩,⟨⟨(R u96 Z800 96),Z5270,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R Z1919 u102 102),Z6418,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2864,(R Z7446 u28 28),Z2864,Z2864⟩,(R Z4032 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4116,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),Z5291,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2016 71),Z6650,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2908,Z7547,Z2908,Z2908⟩⟩,⟨⟨Z268,Z4654,Z268,Z268⟩,⟨Z1118,(R Z5402 u90 90),Z1118,Z1118⟩,⟨(R (R Z2320 u46 46) u61 61),Z6818,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3254,(R Z7774 u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z424 65),(R Z4888 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R (R Z5727 u38 38) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2516 57),Z6925,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3545⟩,⟨⟨Z683,Z5039,Z683,Z683⟩,⟨(R u65 Z1704 65),Z5854,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7197,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4276 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z950 84),Z5312,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2081 u100 100),Z6740,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2953 121),Z7612,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4740 u38 38) u76 76) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R Z5457 u38 38) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2393 126),Z6848,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3337,(R Z7819 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4935,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u93 Z1484 93),(R (R Z5743 u38 38) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7043 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3642⟩,⟨⟨(R u7 Z716 7),(R Z5203 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1767 36),Z6046,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u126 Z2809 126),Z7265,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4514 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5368 u38 38) u90 90) u102 102),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6760 u44 44),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3029 57),(R Z7710 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z334,(R (R Z4792 u76 76) u90 90),Z334,Z334⟩,⟨(R (R Z1207 u20 20) u32 32),Z5487,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2441,Z6871,Z2441,Z2441⟩,⟨Z3388,(R (R Z7851 u44 44) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4964,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1578 u32 32),Z5765,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2633,(R Z7105 u116 116),Z2633,Z2633⟩,Z3718⟩,⟨⟨Z758,(R (R Z5258 u38 38) u102 102),Z758,Z758⟩,⟨(R u36 Z1830 36),(R Z6226 u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2850,(R Z7354 u28 28),Z2850,Z2850⟩,(R (R (R Z4005 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4552 u38 38) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R Z5384 u90 90) u107 107),Z1076,Z1076⟩,⟨(R Z2212 u44 44),(R Z6791 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7749 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4857 u38 38) u76 76) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),(R (R Z5710 u38 38) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2485,(R Z6891 u28 28),Z2485,Z2485⟩,Z3449⟩,⟨⟨Z629,Z5019,Z629,Z629⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5800 u107 107),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u36 Z2669 36),Z7152,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z3782⟩,⟨⟨(R u1 Z814 1),Z5274,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1923,Z6450,Z1923,Z1923⟩,⟨Z2869,Z7454,Z2869,Z2869⟩,(R Z4046 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4213,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z903 84),Z5296,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2022 71),Z6713,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7578 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z285,Z4671,Z285,Z285⟩,⟨(R Z1126 u94 94),(R Z5406 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2334,Z6826,Z2334,Z2334⟩,⟨(R (R Z3258 u125 125) u128 128),Z7798,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4895 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,(R (R Z5731 u38 38) u102 102),Z1375,Z1375⟩,⟨(R u121 Z2538 121),Z6940,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3550⟩,⟨⟨Z693,Z5044,Z693,Z693⟩,⟨Z1720,Z5871,Z1720,Z1720⟩,⟨Z2757,Z7204,Z2757,Z2757⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4289 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z997 84),(R Z5319 u90 90),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2089 57),(R Z6744 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),(R Z7621 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4749 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R (R Z5461 u38 38) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2404,Z6856,Z2404,Z2404⟩,⟨Z3352,Z7824,Z3352,Z3352⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4943 u90 90) u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5747 u38 38) u102 102),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2605,(R Z7049 u44 44),Z2605,Z2605⟩,Z3649⟩,⟨⟨(R u7 Z723 7),(R Z5207 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,(R Z6062 u28 28),Z1791,Z1791⟩,⟨Z2825,Z7272,Z2825,Z2825⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4529 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1030,(R (R (R Z5372 u38 38) u90 90) u102 102),Z1030,Z1030⟩,⟨Z2173,Z6767,Z2173,Z2173⟩,⟨(R u57 Z3033 57),Z7724,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4796 u76 76) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1215 84),Z5494,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2450 u107 107),(R Z6876 u116 116),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3422⟩,⟨⟨Z548,(R (R Z5005 u38 38) u102 102),Z548,Z548⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5773,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨Z2652,(R Z7128 u28 28),Z2652,Z2652⟩,Z3737⟩,⟨⟨Z780,(R (R Z5262 u38 38) u102 102),Z780,Z780⟩,⟨Z1871,Z6354,Z1871,Z1871⟩,⟨Z2855,Z7378,Z2855,Z2855⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4595 u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u30 Z1081 30),(R (R Z5389 u90 90) u107 107),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z6796 u28 28),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7753 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4865 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),(R (R Z5715 u38 38) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2493,Z6895,Z2493,Z2493⟩,Z3472⟩,⟨⟨(R u93 Z641 93),(R Z5023 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1659,(R Z5812 u107 107),Z1659,Z1659⟩,⟨Z2677,(R Z7156 u116 116),Z2677,Z2677⟩,Z3793⟩,⟨⟨(R u65 Z843 65),(R Z5278 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1986 7),(R Z6538 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2875,(R Z7466 u116 116),Z2875,Z2875⟩,(R (R Z4077 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4244,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z5301,Z928,Z928⟩,⟨(R u36 Z2036 36),Z6720,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z2939 57),(R Z7591 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4700,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1132 7),(R Z5412 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2345 u125 125),(R Z6840 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3319,(R Z7806 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z452,(R (R Z4926 u38 38) u102 102),Z452,Z452⟩,⟨Z1388,(R (R Z5735 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u121 Z2547 121),Z7009,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3575⟩,⟨⟨(R Z702 u94 94),Z5052,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1758,Z5970,Z1758,Z1758⟩,⟨(R Z2766 u125 125),Z7227,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4304 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1002 84),(R Z5324 u90 90),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u57 Z2102 57),Z6748,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7645 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4774 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5473 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2413,Z6860,Z2413,Z2413⟩,⟨Z3372,(R Z7830 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z500,(R Z4948 u90 90),Z500,Z500⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5751 u38 38) u102 102),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2611,Z7075,Z2611,Z2611⟩,Z3665⟩,⟨⟨(R u71 Z739 71),Z5214,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6094 u116 116),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2829,(R Z7276 u116 116),Z2829,Z2829⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4533 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1051 93),(R Z5376 u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2183,Z6780,Z2183,Z2183⟩,⟨(R u121 Z3048 121),(R Z7741 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4803 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1222 96),Z5500,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2454,(R Z6883 u116 116),Z2454,Z2454⟩,Z3428⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5009 u38 38) u102 102),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u96 Z1589 96),Z5778,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2660 u116 116),(R (R Z7133 u28 28) u44 44),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3759⟩,⟨⟨Z788,(R (R Z5266 u38 38) u102 102),Z788,Z788⟩,⟨Z1908,(R Z6386 u44 44),Z1908,Z1908⟩,⟨Z2859,(R Z7421 u116 116),Z2859,Z2859⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4610 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1090 30),(R Z5394 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6806,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u126 Z3205 126),(R Z7760 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4869 u76 76) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1305 30),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2503 u128 128),(R Z6899 u116 116),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3501⟩,⟨⟨Z653,Z5031,Z653,Z653⟩,⟨(R u65 Z1689 65),Z5821,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2688 u20 20),(R Z7163 u44 44),(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z3803⟩,⟨⟨(R u65 Z851 65),(R Z5283 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),(R (R Z6562 u28 28) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2884,Z7471,Z2884,Z2884⟩,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4099,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,Z5288,Z873,Z873⟩,⟨(R u71 Z2010 71),Z6634,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7486 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4643,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1109,(R Z5399 u90 90),Z1109,Z1109⟩,⟨(R (R Z2316 u46 46) u61 61),Z6813,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7767 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4879 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R (R (R Z5724 u38 38) u102 102) u107 107),Z1358,Z1358⟩,⟨(R u57 Z2509 57),Z6906,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3519⟩,⟨⟨Z679,Z5036,Z679,Z679⟩,⟨(R u65 Z1700 65),Z5836,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7192 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4271 u38 38) u90 90) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z942 u20 20),Z5309,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6731,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z2949 121),(R Z7596 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4734 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R Z5417 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2384 126),(R Z6845 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3327,(R (R Z7813 u44 44) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z462,Z4932,Z462,Z462⟩,⟨(R u96 Z1427 96),(R (R Z5740 u38 38) u102 102),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2576,(R Z7025 u116 116),Z2576,Z2576⟩,Z3611⟩,⟨⟨(R u7 Z710 7),(R (R Z5199 u90 90) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1763 u102 102),(R Z6014 u44 44),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u126 Z2800 126),(R Z7254 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4343,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1013 84),(R (R (R Z5365 u38 38) u90 90) u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2128 121),Z6757,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),(R Z7690 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4783 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1198,(R Z5479 u107 107),Z1198,Z1198⟩,⟨Z2431,Z6866,Z2431,Z2431⟩,⟨Z3384,(R (R Z7844 u44 44) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z519,Z4956,Z519,Z519⟩,⟨Z1572,(R Z5759 u107 107),Z1572,Z1572⟩,⟨Z2623,Z7084,Z2623,Z2623⟩,Z3710⟩,⟨⟨(R u71 Z748 71),Z5219,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1824 36),Z6190,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2839,(R Z7290 u116 116),Z2839,Z2839⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4548 u38 38) u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1064 93),(R Z5381 u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2207,Z6788,Z2207,Z2207⟩,⟨Z3071,(R (R Z7746 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4854 u38 38) u76 76) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1227 84),Z5507,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2481,Z6888,Z2481,Z2481⟩,Z3445⟩,⟨⟨(R Z623 u29 29),Z5015,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u96 Z1638 96),(R Z5794 u107 107),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2665,(R Z7141 u44 44),Z2665,Z2665⟩,Z3776⟩,⟨⟨(R u96 Z804 96),Z5271,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1920 u102 102),Z6422,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2865,(R Z7448 u28 28),Z2865,Z2865⟩,(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4192 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z891 84),Z5292,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2018 71),(R Z6674 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2914,(R Z7550 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R Z269 u38 38),Z4662,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1121,(R Z5403 u90 90),Z1121,Z1121⟩,⟨Z2323,(R Z6819 u28 28),Z2323,Z2323⟩,⟨Z3255,Z7777,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z427 65),(R Z4891 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,(R (R Z5728 u38 38) u102 102),Z1370,Z1370⟩,⟨(R u57 Z2518 57),Z6926,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3546⟩,⟨⟨Z687,Z5040,Z687,Z687⟩,⟨Z1706,Z5855,Z1706,Z1706⟩,⟨Z2749,(R Z7198 u44 44),Z2749,Z2749⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4279 u90 90) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5316 u38 38) u90 90) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6741,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u121 Z2955 121),Z7613,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4745 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R (R Z5458 u38 38) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2396 u102 102),Z6849,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3339,(R Z7821 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R Z488 u76 76),(R Z4937 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z5744 u38 38) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7045,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3644⟩,⟨⟨(R u7 Z719 7),(R Z5204 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1770 36),Z6050,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u126 Z2813 126),Z7267,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4519 u38 38) u102 102) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5369 u38 38) u90 90) u102 102),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6761,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3030 57),Z7713,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4793 u76 76) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 Z1210 96),Z5488,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2443,(R Z6872 u116 116),Z2443,Z2443⟩,⟨Z3390,(R Z7852 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4965,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1579 u29 29),Z5766,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2634,Z7107,Z2634,Z2634⟩,Z3719⟩,⟨⟨Z769,(R (R (R Z5259 u38 38) u102 102) u107 107),Z769,Z769⟩,⟨(R u36 Z1831 36),Z6318,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2852,(R Z7355 u28 28),Z2852,Z2852⟩,(R (R (R Z4006 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4555 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R (R Z5386 u90 90) u107 107),Z1077,Z1077⟩,⟨(R Z2213 u44 44),Z6792,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7750 u28 28) u44 44),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4858 u38 38) u76 76) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1250 57),(R (R Z5712 u38 38) u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2487,Z6892,Z2487,Z2487⟩,Z3469⟩,⟨⟨(R u93 Z631 93),Z5020,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5804 u107 107),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2671,Z7153,Z2671,Z2671⟩,Z3786⟩,⟨⟨(R u1 Z817 1),Z5275,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1977,(R Z6478 u44 44),Z1977,Z1977⟩,⟨Z2872,(R Z7459 u116 116),Z2872,Z2872⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4215,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z906 84),Z5297,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2023 71),Z6714,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2928 u128 128),(R Z7588 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z287,Z4684,Z287,Z287⟩,⟨(R Z1127 u94 94),(R Z5407 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2336,(R Z6827 u116 116),Z2336,Z2336⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7799 u44 44),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z436,(R Z4900 u76 76),Z436,Z436⟩,⟨Z1377,(R (R Z5732 u38 38) u102 102),Z1377,Z1377⟩,⟨(R u121 Z2541 121),Z6943,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3564⟩,⟨⟨Z696,Z5046,Z696,Z696⟩,⟨(R u36 Z1726 36),Z5954,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2758,(R Z7213 u116 116),Z2758,Z2758⟩,Z3837⟩⟩,⟨⟨⟨Z35,(R Z4291 u90 90),Z35,Z35⟩,⟨(R u84 Z998 84),(R Z5320 u90 90),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u57 Z2093 57),Z6745,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2962 121),Z7622,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4750 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R (R Z5463 u38 38) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2407,Z6857,Z2407,Z2407⟩,⟨Z3353,(R Z7825 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z493,(R Z4944 u90 90),Z493,Z493⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5748 u38 38) u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2607 u116 116),(R Z7051 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3651⟩,⟨⟨(R u7 Z725 7),(R (R Z5211 u38 38) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6070,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2826,Z7273,Z2826,Z2826⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4530 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1044 u29 29),(R (R Z5373 u90 90) u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2175,(R Z6769 u28 28),Z2175,Z2175⟩,⟨(R u57 Z3034 57),(R Z7727 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4797 u76 76) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1217 96),Z5496,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2451,(R Z6878 u44 44),Z2451,Z2451⟩,Z3424⟩,⟨⟨Z551,(R (R Z5006 u38 38) u102 102),Z551,Z551⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5774,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨Z2656,(R Z7129 u28 28),Z2656,Z2656⟩,Z3739⟩,⟨⟨(R Z782 u32 32),(R (R Z5263 u38 38) u102 102),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1893 u38 38),Z6358,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2856,Z7404,Z2856,Z2856⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4598 u107 107),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1082,(R Z5390 u90 90),Z1082,Z1082⟩,⟨(R (R Z2291 u76 76) u107 107),Z6799,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R Z3120 u128 128),(R Z7754 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z386,(R Z4866 u76 76),Z386,Z386⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5716 u38 38) u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2495,Z6896,Z2495,Z2495⟩,Z3489⟩,⟨⟨(R u93 Z644 93),(R Z5025 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1663 1),(R Z5814 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u36 Z2678 36),Z7160,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z3799⟩,⟨⟨(R u65 Z845 65),(R Z5279 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1987 7),(R Z6542 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2876,Z7468,Z2876,Z2876⟩,(R (R Z4079 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4247,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,Z5302,Z932,Z932⟩,⟨(R u36 Z2047 36),(R Z6721 u28 28),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z2945 57),(R Z7592 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4704,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1135 7),(R Z5413 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2346 u125 125),(R Z6841 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3321,(R Z7808 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z453,Z4927,Z453,Z453⟩,⟨Z1389,(R (R Z5736 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u121 Z2548 121),(R Z7012 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3579⟩,⟨⟨(R Z703 u94 94),Z5054,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5990 u28 28),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2767 u125 125),(R Z7249 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4305 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1004 84),(R Z5325 u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u121 Z2115 121),Z6751,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7665 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4778 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z5474 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2415,(R Z6861 u116 116),Z2415,Z2415⟩,⟨Z3373,(R Z7832 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z503,(R Z4949 u90 90),Z503,Z503⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5752 u38 38) u102 102),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2612 u116 116),Z7077,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3666⟩,⟨⟨(R u71 Z740 71),Z5215,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1817 u107 107),Z6114,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2830,(R Z7281 u116 116),Z2830,Z2830⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨Z88,(R (R Z4535 u38 38) u102 102),Z88,Z88⟩,⟨(R u93 Z1054 93),(R Z5377 u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2185,(R Z6783 u28 28),Z2185,Z2185⟩,⟨(R u121 Z3055 121),(R Z7742 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z4850 u38 38) u76 76) u102 102) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1223 96),Z5502,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2463,Z6884,Z2463,Z2463⟩,Z3437⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5010 u38 38) u102 102),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u93 Z1592 93),Z5780,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2661 u116 116),(R Z7134 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3760⟩,⟨⟨(R u96 Z794 96),(R (R Z5267 u38 38) u102 102),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1909,(R Z6394 u116 116),Z1909,Z1909⟩,⟨Z2860,Z7427,Z2860,Z2860⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5395 u90 90),Z1103,Z1103⟩,⟨Z2295,(R Z6808 u28 28),Z2295,Z2295⟩,⟨(R u126 Z3207 126),(R (R Z7761 u28 28) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4872 u76 76) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5720 u38 38) u102 102) u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2504 u128 128),Z6900,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3503⟩,⟨⟨Z654,Z5032,Z654,Z654⟩,⟨(R u65 Z1692 65),Z5822,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2719,(R Z7165 u116 116),Z2719,Z2719⟩,Z3805⟩,⟨⟨(R u65 Z854 65),(R Z5284 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1995 7),Z6602,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2885,(R Z7472 u116 116),Z2885,Z2885⟩,(R Z4087 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4112,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z5289,Z882,Z882⟩,⟨(R u71 Z2012 71),(R Z6638 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7491 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4644,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,(R Z5400 u90 90),Z1112,Z1112⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6816 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7768 u28 28) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4882 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R (R Z5725 u38 38) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2512 57),Z6910,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3521⟩,⟨⟨Z680,Z5037,Z680,Z680⟩,⟨(R u65 Z1701 65),Z5837,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7194,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4274 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,Z5310,Z943,Z943⟩,⟨(R (R Z2079 u100 100) u102 102),Z6735,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u121 Z2951 121),(R Z7608 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4735 u76 76) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R (R Z5454 u38 38) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2386 126),(R (R Z6846 u28 28) u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3333,(R Z7815 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z473,Z4933,Z473,Z473⟩,⟨(R u84 Z1429 84),(R (R Z5741 u38 38) u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7028,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3613⟩,⟨⟨(R u7 Z713 7),(R Z5200 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z6022 u116 116),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u126 Z2803 126),(R (R Z7255 u28 28) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4352,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z5366 u38 38) u90 90) u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2136,Z6758,Z2136,Z2136⟩,⟨(R u57 Z3021 57),Z7698,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4784 u76 76) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5480 u107 107),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2435,(R Z6867 u116 116),Z2435,Z2435⟩,⟨Z3385,(R Z7846 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z540 u76 76),Z4958,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5760 u107 107),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2629,(R Z7097 u28 28),Z2629,Z2629⟩,Z3713⟩,⟨⟨(R u71 Z749 71),Z5220,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1825 36),Z6202,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2840,Z7300,Z2840,Z2840⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4549 u38 38) u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1067 93),(R (R Z5382 u90 90) u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2209,(R Z6789 u44 44),Z2209,Z2209⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7747 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4855 u38 38) u76 76) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 Z1228 96),Z5508,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2482,Z6889,Z2482,Z2482⟩,Z3446⟩,⟨⟨(R Z625 u29 29),Z5016,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u96 Z1640 96),(R Z5795 u107 107),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2667,Z7145,Z2667,Z2667⟩,Z3778⟩,⟨⟨(R Z806 u76 76),Z5272,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1921 u102 102),(R Z6442 u116 116),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2866,(R (R Z7449 u28 28) u44 44),Z2866,Z2866⟩,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4196,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z894 84),Z5293,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2019 71),(R Z6682 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2920,(R Z7564 u116 116),Z2920,Z2920⟩⟩,⟨⟨(R Z270 u38 38),Z4666,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1123 u94 94),(R Z5404 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2325,Z6822,Z2325,Z2325⟩,⟨Z3256,(R Z7780 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z428 65),(R Z4892 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,(R (R Z5729 u38 38) u102 102),Z1372,Z1372⟩,⟨(R u57 Z2525 57),(R Z6936 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3547⟩,⟨⟨Z689,Z5042,Z689,Z689⟩,⟨Z1712,Z5860,Z1712,Z1712⟩,⟨Z2752,(R Z7200 u116 116),Z2752,Z2752⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4281 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,(R Z5317 u90 90),Z958,Z958⟩,⟨Z2083,Z6742,Z2083,Z2083⟩,⟨(R u121 Z2956 121),(R Z7614 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4746 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R (R Z5459 u38 38) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2401,(R Z6852 u44 44),Z2401,Z2401⟩,⟨Z3341,Z7822,Z3341,Z3341⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4941 u38 38) u90 90) u102 102),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u93 Z1487 93),(R (R Z5745 u38 38) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2592,Z7046,Z2592,Z2592⟩,Z3645⟩,⟨⟨(R u7 Z720 7),(R Z5205 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1771 36),Z6054,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u126 Z2816 126),(R Z7268 u44 44),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4523 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z5370 u38 38) u90 90) u102 102),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2164,(R Z6762 u116 116),Z2164,Z2164⟩,⟨(R u57 Z3031 57),(R Z7714 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4794 u76 76) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1212,Z5491,Z1212,Z1212⟩,⟨(R Z2448 u107 107),(R Z6874 u44 44),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3413⟩,⟨⟨(R Z545 u107 107),(R (R Z5002 u38 38) u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5767,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2635,(R Z7114 u44 44),Z2635,Z2635⟩,Z3722⟩,⟨⟨Z771,(R (R Z5260 u38 38) u102 102),Z771,Z771⟩,⟨(R u36 Z1834 36),Z6322,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2853,(R Z7357 u28 28),Z2853,Z2853⟩,(R (R (R Z4007 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨Z141,Z4583,Z141,Z141⟩,⟨(R u30 Z1078 30),(R (R Z5387 u90 90) u107 107),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2280,Z6794,Z2280,Z2280⟩,⟨Z3107,(R Z7751 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z368 71),(R Z4862 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5713 u38 38) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2489,Z6893,Z2489,Z2489⟩,Z3470⟩,⟨⟨Z632,(R Z5021 u107 107),Z632,Z632⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5806 u107 107),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u36 Z2672 36),(R Z7154 u44 44),(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3787⟩,⟨⟨(R u1 Z823 1),Z5276,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1981 7),Z6502,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2873,Z7461,Z2873,Z2873⟩,(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4220 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z915 u90 90),Z5298,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2030,Z6717,Z2030,Z2030⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7589 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z290,Z4688,Z290,Z290⟩,⟨(R Z1128 u94 94),(R Z5409 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2342 u125 125),Z6832,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7800,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z440,(R Z4901 u76 76),Z440,Z440⟩,⟨Z1381,(R (R Z5733 u38 38) u102 102),Z1381,Z1381⟩,⟨(R u121 Z2542 121),(R Z6961 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3572⟩,⟨⟨(R Z699 u94 94),Z5047,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1732,Z5958,Z1732,Z1732⟩,⟨Z2761,(R Z7217 u28 28),Z2761,Z2761⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4293 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z999 84),(R Z5321 u90 90),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2095 57),(R Z6746 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z7636,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4768 u76 76) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5470,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2409,Z6858,Z2409,Z2409⟩,⟨Z3355,(R Z7827 u44 44),Z3355,Z3355⟩⟩,⟨⟨Z496,(R Z4946 u90 90),Z496,Z496⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5749 u38 38) u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2608 u116 116),(R Z7072 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3661⟩,⟨⟨(R u71 Z733 71),Z5212,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1814 u100 100),Z6074,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2827,(R Z7274 u44 44),Z2827,Z2827⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4531 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,(R Z5374 u90 90),Z1046,Z1046⟩,⟨Z2177,Z6771,Z2177,Z2177⟩,⟨(R u121 Z3045 121),(R (R Z7728 u44 44) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4798 u76 76) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5497,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R Z2452 u107 107),(R (R Z6879 u44 44) u116 116),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3425⟩,⟨⟨Z557,(R (R Z5007 u38 38) u102 102),Z557,Z557⟩,⟨(R u96 Z1586 96),Z5776,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2657,(R Z7130 u28 28),Z2657,Z2657⟩,Z3756⟩,⟨⟨(R Z783 u32 32),(R (R Z5264 u38 38) u102 102),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1894 u38 38),Z6370,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2857,(R Z7413 u28 28),Z2857,Z2857⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4602 u107 107),Z194,Z194⟩,⟨(R u30 Z1087 30),(R Z5391 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6803,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z7755 u28 28) u44 44),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z387,(R Z4867 u76 76),Z387,Z387⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5717 u38 38) u102 102) u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2498,(R Z6897 u44 44),Z2498,Z2498⟩,Z3498⟩,⟨⟨Z647,(R Z5027 u107 107),Z647,Z647⟩,⟨(R u1 Z1666 1),(R Z5815 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u36 Z2680 36),(R Z7161 u116 116),(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z3800⟩,⟨⟨(R u65 Z847 65),(R Z5281 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),(R Z6550 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2877,Z7469,Z2877,Z2877⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4248,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z5304,Z935,Z935⟩,⟨Z2064,Z6724,Z2064,Z2064⟩,⟨(R u57 Z2946 57),(R (R Z7593 u28 28) u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4715,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1137 7),(R Z5414 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2347 u125 125),(R Z6842 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3323,Z7809,Z3323,Z3323⟩⟩,⟨⟨Z456,(R Z4928 u107 107),Z456,Z456⟩,⟨Z1392,(R (R Z5737 u38 38) u102 102),Z1392,Z1392⟩,⟨(R u121 Z2550 121),Z7016,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3606⟩,⟨⟨(R Z704 u94 94),Z5056,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5998,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2769 u125 125),(R Z7250 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4307 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1007 84),(R Z5326 u90 90),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 Z2117 121),Z6752,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7668,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4780 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5475 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2427,Z6863,Z2427,Z2427⟩,⟨Z3375,(R Z7840 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z509,(R Z4950 u90 90),Z509,Z509⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5753 u107 107),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2613,(R Z7078 u44 44),Z2613,Z2613⟩,Z3670⟩,⟨⟨(R u71 Z742 71),Z5216,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1819 36),Z6126,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2833,(R Z7283 u44 44),Z2833,Z2833⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4539 u38 38) u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,(R Z5378 u90 90),Z1056,Z1056⟩,⟨Z2186,Z6785,Z2186,Z2186⟩,⟨(R u121 Z3057 121),(R Z7743 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4851 u38 38) u76 76) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,Z5504,Z1224,Z1224⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6885,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3439⟩,⟨⟨Z599,(R (R Z5011 u38 38) u102 102),Z599,Z599⟩,⟨(R u93 Z1594 93),Z5783,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2662 u116 116),(R (R Z7135 u28 28) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3762⟩,⟨⟨(R u96 Z798 96),(R Z5268 u107 107),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1911,Z6406,Z1911,Z1911⟩,⟨Z2862,Z7437,Z2862,Z2862⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4615 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5396 u90 90),Z1105,Z1105⟩,⟨Z2306,Z6810,Z2306,Z2306⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z7763 u28 28) u44 44),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4875 u76 76) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R (R (R Z5721 u38 38) u102 102) u107 107),Z1341,Z1341⟩,⟨(R Z2505 u128 128),Z6902,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3505⟩,⟨⟨Z657,Z5033,Z657,Z657⟩,⟨(R u65 Z1694 65),Z5827,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2731,(R (R Z7168 u44 44) u116 116),Z2731,Z2731⟩,Z3806⟩,⟨⟨(R u65 Z856 65),Z5285,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1996 7),Z6610,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2888,(R Z7477 u116 116),Z2888,Z2888⟩,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4115,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,Z5290,Z884,Z884⟩,⟨(R u71 Z2013 71),(R Z6646 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2907,(R (R Z7529 u28 28) u116 116),Z2907,Z2907⟩⟩,⟨⟨Z247,Z4648,Z247,Z247⟩,⟨Z1114,(R Z5401 u90 90),Z1114,Z1114⟩,⟨(R (R Z2319 u46 46) u61 61),Z6817,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7769,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4883 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),(R (R Z5726 u38 38) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2515 57),(R Z6915 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3524⟩,⟨⟨Z682,Z5038,Z682,Z682⟩,⟨(R u65 Z1703 65),Z5852,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7195,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4275 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z947 84),Z5311,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z2080 u102 102),(R Z6738 u28 28),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z2952 121),(R Z7610 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4736 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R (R Z5456 u38 38) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2390 126),(R Z6847 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3335,(R Z7817 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z484,Z4934,Z484,Z484⟩,⟨(R u96 (R u84 Z1438 84) 96),(R (R Z5742 u38 38) u102 102),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7034 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3620⟩,⟨⟨(R u7 Z714 7),(R Z5202 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨(R u126 Z2807 126),(R Z7261 u44 44),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4363,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5367 u38 38) u90 90) u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6759,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3022 57),(R Z7708 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R (R Z4788 u38 38) u76 76) u90 90) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1205 u20 20),Z5482,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2437,Z6868,Z2437,Z2437⟩,⟨Z3386,(R (R Z7849 u44 44) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4960,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1577 u29 29) u32 32),Z5761,(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2632,(R Z7103 u44 44),Z2632,Z2632⟩,Z3716⟩,⟨⟨(R u71 Z751 71),Z5221,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1828 36),Z6206,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2848,(R Z7322 u28 28),Z2848,Z2848⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4551 u38 38) u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,(R (R Z5383 u90 90) u107 107),Z1072,Z1072⟩,⟨(R Z2210 u44 44),Z6790,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7748 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4856 u38 38) u76 76) u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,(R (R Z5709 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2484,Z6890,Z2484,Z2484⟩,Z3447⟩,⟨⟨(R u93 Z628 93),Z5018,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u96 Z1649 96),(R Z5796 u107 107),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2668,(R Z7148 u44 44),Z2668,Z2668⟩,Z3780⟩,⟨⟨Z811,Z5273,Z811,Z811⟩,⟨(R Z1922 u102 102),Z6446,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2868,(R (R Z7451 u28 28) u116 116),Z2868,Z2868⟩,(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4211 u38 38) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z902 84),Z5294,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2021 71),(R (R Z6694 u44 44) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7568 u28 28),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R Z272 u38 38),Z4667,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1124 u94 94),(R Z5405 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2330,Z6823,Z2330,Z2330⟩,⟨Z3257,(R (R Z7792 u44 44) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z430 65),(R Z4893 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,(R (R Z5730 u38 38) u102 102),Z1373,Z1373⟩,⟨(R u121 Z2535 121),Z6939,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3548⟩,⟨⟨Z691,Z5043,Z691,Z691⟩,⟨(R u36 Z1714 36),Z5866,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2755,Z7203,Z2755,Z2755⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4283 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,(R (R Z5318 u90 90) u107 107),Z969,Z969⟩,⟨(R u57 Z2086 57),Z6743,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2957 121),(R Z7616 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4748 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R Z5460 u38 38) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2402,(R Z6854 u116 116),Z2402,Z2402⟩,⟨Z3351,(R Z7823 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4942 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u93 Z1490 93),(R (R Z5746 u38 38) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2596,Z7048,Z2596,Z2596⟩,Z3647⟩,⟨⟨(R u7 Z722 7),(R Z5206 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1773 36),Z6058,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2821 u102 102),(R Z7270 u116 116),(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4527 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R (R (R Z5371 u38 38) u90 90) u102 102),Z1023,Z1023⟩,⟨Z2166,Z6763,Z2166,Z2166⟩,⟨(R u57 Z3032 57),(R Z7716 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4795 u76 76) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5493,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R Z2449 u107 107),Z6875,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3417⟩,⟨⟨Z547,(R (R Z5004 u38 38) u102 102),Z547,Z547⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5771,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2651,(R Z7124 u44 44),Z2651,Z2651⟩,Z3735⟩,⟨⟨(R Z779 u32 32),(R (R Z5261 u38 38) u102 102),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u36 Z1837 36),(R Z6342 u116 116),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2854,(R Z7373 u44 44),Z2854,Z2854⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4594 u107 107),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1079,(R (R Z5388 u90 90) u107 107),Z1079,Z1079⟩,⟨(R (R Z2289 u100 100) u107 107),Z6795,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7752 u28 28) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4863 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1276 121),(R (R Z5714 u38 38) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2491,Z6894,Z2491,Z2491⟩,Z3471⟩,⟨⟨(R u93 Z635 93),(R Z5022 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5808 u107 107),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u36 Z2674 36),Z7155,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3789⟩,⟨⟨(R u65 Z840 65),(R Z5277 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1984 7),(R Z6526 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2874,(R Z7464 u44 44),Z2874,Z2874⟩,(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4221,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z5299,Z917,Z917⟩,⟨(R u36 Z2035 36),Z6719,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7590 u28 28),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z294,Z4696,Z294,Z294⟩,⟨Z1129,(R Z5411 u90 90),Z1129,Z1129⟩,⟨(R Z2344 u125 125),(R Z6837 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7801 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z450,(R Z4921 u90 90),Z450,Z450⟩,⟨Z1384,(R (R Z5734 u38 38) u102 102),Z1384,Z1384⟩,⟨(R u121 Z2544 121),(R Z6994 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3574⟩,⟨⟨(R Z701 u94 94),Z5048,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1746,Z5962,Z1746,Z1746⟩,⟨Z2764,(R Z7223 u44 44),Z2764,Z2764⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4294 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1001 84),(R Z5323 u90 90),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u57 Z2100 57),Z6747,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7644 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4773 u38 38) u76 76) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),Z5471,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2411,(R Z6859 u44 44),Z2411,Z2411⟩,⟨Z3357,(R (R Z7828 u44 44) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z499,(R Z4947 u90 90),Z499,Z499⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5750 u38 38) u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2610 u116 116),Z7074,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3663⟩,⟨⟨(R u71 Z736 71),(R Z5213 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6082,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2828,Z7275,Z2828,Z2828⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4532 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1049 u29 29),(R Z5375 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2180,Z6772,Z2180,Z2180⟩,⟨(R u121 Z3046 121),(R (R Z7739 u28 28) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4802 u38 38) u76 76) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1221 84),Z5498,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2453 u107 107),(R Z6881 u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3427⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5008 u38 38) u102 102),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u96 Z1588 96),Z5777,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2658,(R Z7132 u28 28),Z2658,Z2658⟩,Z3757⟩,⟨⟨(R u96 Z787 96),(R (R Z5265 u38 38) u102 102),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1897,Z6382,Z1897,Z1897⟩,⟨Z2858,Z7416,Z2858,Z2858⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4604 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z5393 u90 90),Z1088,Z1088⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z6804 u116 116),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R u126 Z3204 126),(R (R Z7759 u28 28) u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4868 u76 76) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1293 30),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R Z2501 u128 128),Z6898,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3500⟩,⟨⟨Z652,Z5030,Z652,Z652⟩,⟨(R u1 Z1672 1),(R Z5816 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u36 Z2683 36),Z7162,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3801⟩,⟨⟨(R u65 Z849 65),(R Z5282 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),(R (R Z6554 u28 28) u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2878,(R Z7470 u44 44),Z2878,Z2878⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4255 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),Z5307,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2076,Z6725,Z2076,Z2076⟩,⟨(R u57 Z2947 57),(R Z7594 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4723,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z5415 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2377 126),(R Z6843 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3325,(R Z7810 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z459,Z4929,Z459,Z459⟩,⟨Z1393,(R (R Z5738 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u121 Z2551 121),Z7017,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3609⟩,⟨⟨Z705,(R (R (R Z5197 u38 38) u90 90) u102 102),Z705,Z705⟩,⟨(R (R Z1761 u100 100) u102 102),Z6002,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2770 u125 125),(R Z7252 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4308 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1008 84),(R (R (R Z5363 u38 38) u90 90) u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2119 121),(R Z6754 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,(R Z7671 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),(R Z4781 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5476 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2429,Z6864,Z2429,Z2429⟩,⟨Z3376,(R Z7842 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z514,(R Z4951 u90 90),Z514,Z514⟩,⟨Z1553,(R Z5754 u107 107),Z1553,Z1553⟩,⟨Z2619,(R Z7080 u116 116),Z2619,Z2619⟩,Z3707⟩,⟨⟨(R u71 Z745 71),Z5217,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1821 36),Z6138,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2834,(R Z7285 u116 116),Z2834,Z2834⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4543 u38 38) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1058 93),(R Z5379 u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2187,Z6786,Z2187,Z2187⟩,⟨(R u121 Z3059 121),(R (R Z7744 u28 28) u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4852 u38 38) u76 76) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5505,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6886,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3441⟩,⟨⟨(R Z620 u29 29),(R Z5012 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1595 93),Z5787,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2663 u116 116),(R Z7136 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3763⟩,⟨⟨Z799,Z5269,Z799,Z799⟩,⟨Z1914,(R Z6410 u28 28),Z1914,Z1914⟩,⟨Z2863,(R Z7445 u28 28),Z2863,Z2863⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4616 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,(R Z5397 u90 90),Z1106,Z1106⟩,⟨Z2310,Z6811,Z2310,Z2310⟩,⟨Z3211,(R (R (R Z7764 u28 28) u44 44) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z401 1),(R Z4876 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1352,(R (R (R Z5722 u38 38) u102 102) u107 107),Z1352,Z1352⟩,⟨(R Z2506 u128 128),Z6903,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3506⟩,⟨⟨Z663,Z5034,Z663,Z663⟩,⟨(R u65 Z1695 65),Z5829,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,(R Z7170 u116 116),Z2735,Z2735⟩,Z3823⟩,⟨⟨Z859,Z5286,Z859,Z859⟩,⟨(R u7 Z1997 7),(R Z6614 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2897,(R Z7481 u116 116),Z2897,Z2897⟩,Z4091⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28029 ok28029)
