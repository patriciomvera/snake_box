import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s17755 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 963869284357554228) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 135251876954262) (lf 66527500755045) (lf 8486457120597125791768)) (node (node (lf 14026940557) (lf 8412697198885266473044) (lf 14026940557) (lf 14026940557)) (lf 118761216049288) (lf 2023655) (lf 8412634117704157593628)) (node (node (lf 118757524684948) (lf 125352379547748) (lf 118757524684948) (lf 118757524684948)) (lf 8043744303020015894674) (lf 3359067) (lf 13691076684)) (node (lf 1026915284114751620) (lf 6510338127) (lf 810742494416699403) (lf 918828890037256236))) (node (node (node (lf 10000343173) (lf 98964100431924) (lf 10000343173) (lf 10000343173)) (lf 102816283967642) (lf 7584194605) (lf 1026904285978066968)) (node (node (lf 46732801122323) (lf 116556286525524) (lf 46732801122323) (lf 46732801122323)) (lf 119860593516738) (lf 3195139) (lf 8412697168098940895260)) (node (node (lf 1286173) (lf 8781650055176219508748) (lf 1286173) (lf 1286173)) (lf 103367511432038939215052822) (lf 3359079) (lf 14362214486)) (node (lf 95669055742114) (lf 12986944727638820388896) (lf 8043483061248158040088) (lf 981879283881033772))) (node (node (node (lf 1188959098322862084) (lf 954875277631717452) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 14161633475) (lf 62129856946281) (lf 6641602571436743295004)) (node (node (lf 117108257235077) (lf 117655261233238) (lf 117108257235077) (lf 117108257235077)) (lf 14027448523) (lf 3178785) (lf 102266124582956)) (node (node (lf 10671579287) (lf 1044953867785797664) (lf 10671579287) (lf 10671579287)) (lf 66526963769369) (lf 3375481) (lf 15301804132)) (node (lf 16040452267) (lf 57731139264581) (lf 6641602569237720039448) (lf 7527109350565335220276))) (node (node (node (lf 1302673) (lf 1026932872340865100) (lf 1302673) (lf 1302673)) (lf 14295801989) (lf 1859795) (lf 810733701276532764)) (node (node (lf 14429659287) (lf 119854821359706) (lf 14429659287) (lf 14429659287)) (lf 1728595) (lf 3309887) (lf 12080463924)) (node (node (lf 15235080355) (lf 972888576092618814) (lf 15235080355) (lf 15235080355)) (lf 122060489179290) (lf 3383707) (lf 810742498443296812)) (node (lf 4094074931) (lf 127558718357668) (lf 8486313005409049673752) (lf 918833287546896436)))) (node (node (node (node (lf 1335443) (lf 981883681927544884) (lf 1335443) (lf 1335443)) (lf 20938391576) (lf 15638249700) (lf 8043744270026546003992)) (node (node (lf 1543675923) (lf 1035944469373648980) (lf 1543675923) (lf 1543675923)) (lf 1044953874766004360) (lf 8121032793) (lf 7896161312436369653788)) (node (node (lf 1269787) (lf 8053981290) (lf 1269787) (lf 1269787)) (lf 102762974726248130400632900) (lf 3490139) (lf 119860995244116)) (node (lf 1324083581831888902) (lf 122610245099679) (lf 98963160465419) (lf 8412670155297269645356))) (node (node (node (lf 13221601413) (lf 918836586618650682) (lf 13221601413) (lf 13221601413)) (lf 4094074925) (lf 1957999) (lf 83570937692184)) (node (node (lf 46732801187861) (lf 981902374027870294) (lf 46732801187861) (lf 46732801187861)) (lf 44535388872717) (lf 3211529) (lf 85769021292572)) (node (node (lf 85837127663781805736280084) (lf 8191327227616722354196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1108004270019068054) (lf 3457387) (lf 126458467762266)) (node (lf 11611234469) (lf 6778806339) (lf 94568200896536) (lf 1035922479141093420))) (node (node (node (lf 221195) (lf 963882477557563468) (lf 221195) (lf 221195)) (lf 55531042086981) (lf 13577312605488510992464) (lf 8043555121041219354652)) (node (node (lf 117110136348821) (lf 1035947767908532314) (lf 117110136348821) (lf 117110136348821)) (lf 16040714443) (lf 3195179) (lf 125355869110316)) (node (node (lf 53328528777241) (lf 8191237164420267802660) (lf 53328528777241) (lf 53328528777241)) (lf 14564368537) (lf 3473785) (lf 917610)) (node (lf 11678351504) (lf 107598678076773038304280644) (lf 7895981166252251250712) (lf 837768493180338228))) (node (node (node (lf 1433735) (lf 1035940071998275660) (lf 1433735) (lf 1433735)) (lf 125907840311429) (lf 991349) (lf 810733702350274588)) (node (node (lf 1253401) (lf 125351842578528) (lf 1253401) (lf 1253401)) (lf 5704933395) (lf 3293509) (lf 116560715481146)) (node (node (lf 1351717) (lf 8781623064364780814404) (lf 1351717) (lf 1351717)) (lf 6241869901) (lf 3506559) (lf 837764095133827116)) (node (lf 3557072917) (lf 128108608643239) (lf 7527109335172172431384) (lf 954862083492184116)))) (node (node (node (node (lf 872488965) (lf 1035926877187604532) (lf 872488965) (lf 872488965)) (lf 34638710399019) (lf 13355938164705535279146) (lf 963853891194765336)) (node (node (lf 12013707411) (lf 8486529211176512684116) (lf 12013707411) (lf 12013707411)) (lf 113813212455107) (lf 892989) (lf 8486457122796149047324)) (node (node (lf 102814874558611) (lf 7969732104954111623176) (lf 102814874558611) (lf 102814874558611)) (lf 118761551708356) (lf 3490145) (lf 14227947604)) (node (lf 1035923583015338118) (lf 122609909481630) (lf 125351842578443) (lf 8043744281021662281772))) (node (node (node (lf 73735) (lf 954865383100809274) (lf 73735) (lf 73735)) (lf 4228341791) (lf 7584211023) (lf 112160655638556)) (node (node (lf 117108257235091) (lf 117655261151318) (lf 117108257235091) (lf 117108257235091)) (lf 112713499443340) (lf 3260685) (lf 1026906484464451612)) (node (node (lf 10537353356) (lf 8781415875692177211418) (lf 10537353356) (lf 10537353356)) (lf 66526426882133) (lf 3441009) (lf 15301640288)) (node (lf 95119165653132) (lf 6913024035) (lf 117657945423896) (lf 1026915280154820652))) (node (node (node (lf 95118293049477) (lf 981896876067078220) (lf 95118293049477) (lf 95118293049477)) (lf 14295802051) (lf 974931) (lf 774704904928591900)) (node (node (lf 7822230220957885309074) (lf 8486529214475047567450) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 53331750412365) (lf 3473717) (lf 102266661453876)) (node (node (lf 2617548835) (lf 8781695104366632828964) (lf 2617548835) (lf 2617548835)) (lf 12765570287955625000986) (lf 3375485) (lf 7527082324569524437036)) (node (lf 12148170915) (lf 128108474425541) (lf 774702705905336344) (lf 837768494254080052))) (node (node (node (lf 1695919) (lf 112158240014412) (lf 1695919) (lf 1695919)) (lf 15638077637) (lf 2023543) (lf 837755299040804892)) (node (node (lf 2214797321) (lf 126451891093600) (lf 2214797321) (lf 2214797321)) (lf 14698586323) (lf 3178833) (lf 12483117114)) (node (node (lf 125905692565667) (lf 8191291228506517274698) (lf 125905692565667) (lf 125905692565667)) (lf 6510321693) (lf 14630838362) (lf 837764096744439852)) (node (lf 12148162724) (lf 1108016365787996386) (lf 7822338305145354944536) (lf 954862084565925940)))) (node (node (node (node (lf 4630618117) (lf 1035926877456089140) (lf 4630618117) (lf 4630618117)) (lf 11584825526706189451290) (lf 7315742797) (lf 1035911484024815640)) (node (node (lf 12013756563) (lf 1035944470044786772) (lf 12013756563) (lf 12013756563)) (lf 981897982156300482) (lf 210014640652382) (lf 963856088607408156)) (node (node (lf 837756402579759250) (lf 8781650052977196253192) (lf 837756402579759250) (lf 837756402579759250)) (lf 118761551593620) (lf 3424613) (lf 14362083414)) (node (lf 96218878664867) (lf 53332287299617) (lf 6641530511643681980440) (lf 963864886311043116))) (node (node (node (lf 1122439) (lf 981886981401952314) (lf 1122439) (lf 1122439)) (lf 5033730115) (lf 7449927759) (lf 125354795368476)) (node (node (lf 86321931657349) (lf 1026938370301657174) (lf 86321931657349) (lf 86321931657349)) (lf 7449747535) (lf 3277079) (lf 85769424027676)) (node (node (lf 4228128799) (lf 999889283538255904) (lf 4228128799) (lf 4228128799)) (lf 66526426882073) (lf 3359091) (lf 983136)) (node (lf 1433771) (lf 15504007363) (lf 126454038577176) (lf 1035922480349102124))) (node (node (node (lf 774704907479523460) (lf 1035940071327137868) (lf 774704907479523460) (lf 774704907479523460)) (lf 14295867589) (lf 13651122103079349665842) (lf 7527082315773431414812)) (node (node (lf 1237015) (lf 1035947768177016922) (lf 1237015) (lf 1237015)) (lf 12396716465226540220432) (lf 3359035) (lf 119858847760436)) (node (node (lf 12013838499) (lf 8560262121186212380714) (lf 12013838499) (lf 12013838499)) (lf 122610245001371) (lf 3473789) (lf 810742497369554988)) (node (lf 1466515) (lf 127558718603460) (lf 7822230218754297856024) (lf 8043699249423435006004))) (node (node (node (lf 5435957257) (lf 963886875604074580) (lf 5435957257) (lf 5435957257)) (lf 15638143185) (lf 974951) (lf 837755300114546716)) (node (node (lf 119307280507017) (lf 1035953266137808996) (lf 119307280507017) (lf 119307280507017)) (lf 14430134467) (lf 3490133) (lf 117661435084876)) (node (node (lf 125905692565637) (lf 8781650092559614853200) (lf 125905692565637) (lf 125905692565637)) (lf 1826911) (lf 917515) (lf 918828888426643500)) (node (lf 16577257623) (lf 1108016365787996326) (lf 918817894920978456) (lf 8412679166894570913844))))) (node (node (node (node (node (lf 1204357) (lf 981883681256456244) (lf 1204357) (lf 1204357)) (lf 16510140566) (lf 66528037642343) (lf 954846691000483864)) (node (node (lf 1187977) (lf 981901274113589332) (lf 1187977) (lf 1187977)) (lf 127557309071496) (lf 2023639) (lf 918820093004709916)) (node (node (lf 972861642219094152) (lf 126451354255462) (lf 972861642219094152) (lf 972861642219094152)) (lf 1744981) (lf 3391835) (lf 13691125836)) (node (lf 1026919682161262724) (lf 6376087639) (lf 981883680853491723) (lf 7896161321232462676012))) (node (node (node (lf 11074084997) (lf 98964100481076) (lf 11074084997) (lf 11074084997)) (lf 4094124085) (lf 7315693645) (lf 1035911484293300248)) (node (node (lf 29139004497941) (lf 8412697199984778100822) (lf 29139004497941) (lf 29139004497941)) (lf 1679437) (lf 3293443) (lf 981870488727535644)) (node (node (lf 33537319477275) (lf 972858889278324756) (lf 33537319477275) (lf 33537319477275)) (lf 122609976631447) (lf 3359083) (lf 14362280022)) (node (lf 102266259726498) (lf 1859683) (lf 702645111196188696) (lf 981879284283686956))) (node (node (node (lf 10268778629) (lf 954875278302806092) (lf 10268778629) (lf 10268778629)) (lf 15235375299) (lf 62129856946257) (lf 6862963500321660567580)) (node (node (lf 117110136316053) (lf 117655798104150) (lf 117110136316053) (lf 117110136316053)) (lf 14966989007) (lf 3277089) (lf 116559775957036)) (node (node (lf 14966579355) (lf 1071975465952673824) (lf 14966579355) (lf 14966579355)) (lf 14564384981) (lf 3408249) (lf 15435907174)) (node (lf 16040452263) (lf 55531981545509) (lf 6862963498122637312024) (lf 7822257255745224917044))) (node (node (node (lf 1433745) (lf 1026932872743518284) (lf 1433745) (lf 1433745)) (lf 15369543813) (lf 1859763) (lf 8412526031313100505116)) (node (node (lf 14429642899) (lf 119854821408858) (lf 14429642899) (lf 14429642899)) (lf 5839167571) (lf 3547567) (lf 12080513076)) (node (node (lf 12013887651) (lf 1044953867785797694) (lf 12013887651) (lf 12013887651)) (lf 120410617757850) (lf 3408255) (lf 810742498980167724)) (node (lf 3557187605) (lf 61029942616135) (lf 810731502924365848) (lf 918833288083767348)))) (node (node (node (node (lf 1597587) (lf 981883682330198068) (lf 1597587) (lf 1597587)) (lf 171531867422744) (lf 61030076604459) (lf 963853889584152600)) (node (node (lf 1812111379) (lf 116555346870356) (lf 1812111379) (lf 1812111379)) (lf 1663051) (lf 13872496543863466164312) (lf 8043735265026314502172)) (node (node (lf 50031738724379) (lf 1071975466422616152) (lf 50031738724379) (lf 50031738724379)) (lf 102762974726248130400632852) (lf 3318163) (lf 14227865684)) (node (lf 11745419427) (lf 122610177982670) (lf 98963563118599) (lf 954857686116761644))) (node (node (node (lf 11074183301) (lf 7896161328929044070458) (lf 11074183301) (lf 11074183301)) (lf 4094074909) (lf 62129856929895) (lf 94568469331996)) (node (node (lf 46732801122309) (lf 981902374564741206) (lf 46732801122309) (lf 46732801122309)) (lf 114912724082885) (lf 3227913) (lf 85769423945756)) (node (node (lf 85837127663780156267462668) (lf 8781623037976501747732) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1108007568553951382) (lf 3285391) (lf 14630600794)) (node (lf 11611234445) (lf 6778806307) (lf 98966247473176) (lf 94565114314796))) (node (node (node (lf 352267) (lf 963882477960216652) (lf 352267) (lf 352267)) (lf 11953940565911115702338) (lf 1657386792662171752) (lf 774704904257503260)) (node (node (lf 117110136283269) (lf 119853881753690) (lf 117110136283269) (lf 117110136283269)) (lf 16040845519) (lf 3522861) (lf 11543593004)) (node (node (lf 53328528777233) (lf 8560262117887677497380) (lf 53328528777233) (lf 53328528777233)) (lf 119311374647448) (lf 3506553) (lf 983146)) (node (lf 3959857203) (lf 107598678076773038304280612) (lf 8043555118842196099096) (lf 8412553066105004310580))) (node (node (node (lf 1695879) (lf 1035940072535146572) (lf 1695879) (lf 1695879)) (lf 125908377182341) (lf 958565) (lf 810733702887145500)) (node (node (lf 1677910037) (lf 125352379449440) (lf 1677910037) (lf 1677910037)) (lf 6107619411) (lf 3227975) (lf 12483035194)) (node (node (lf 55528894341157) (lf 8560289157077627813956) (lf 55528894341157) (lf 55528894341157)) (lf 6241869853) (lf 810731504870522904) (lf 8486340038001930223660)) (node (lf 33538661720085) (lf 131407277777063) (lf 7896044216647034552344) (lf 8412670159695316156468)))) (node (node (node (node (lf 2483101701) (lf 98964100350004) (lf 2483101701) (lf 2483101701)) (lf 34638710399003) (lf 13355929156955920744490) (lf 981868288093667352)) (node (node (lf 14161191059) (lf 1026937270790029396) (lf 14161191059) (lf 14161191059)) (lf 120410416455883) (lf 761917) (lf 954848890023739420)) (node (node (lf 120407060603027) (lf 8781587002582412951560) (lf 120407060603027) (lf 120407060603027)) (lf 118761551708308) (lf 3514795) (lf 14227996756)) (node (lf 1400875) (lf 53332690051153) (lf 125352379449351) (lf 963864884700430380))) (node (node (node (lf 188423) (lf 954865383637680186) (lf 188423) (lf 188423)) (lf 1432179320012783646) (lf 7584210991) (lf 116558702215196)) (node (node (lf 99516339626131) (lf 117655798022230) (lf 99516339626131) (lf 99516339626131)) (lf 114362968211596) (lf 3162383) (lf 1026906485001322524)) (node (node (lf 86321998758028) (lf 8560262112390119358490) (lf 86321998758028) (lf 86321998758028)) (lf 48934106603545) (lf 3457393) (lf 15435874400)) (node (lf 4228243499) (lf 15504023779) (lf 119856968712216) (lf 1026915280557473836))) (node (node (node (lf 112710479093893) (lf 981896876469731404) (lf 112710479093893) (lf 112710479093893)) (lf 15369543875) (lf 811091) (lf 774704905331245084)) (node (node (lf 7822230218758660702340) (lf 1026940568922259546) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 62128917192781) (lf 3522869) (lf 112162266251316)) (node (node (lf 2886000675) (lf 8781623047872106397734) (lf 2886000675) (lf 2886000675)) (lf 12765570287955624935450) (lf 3391869) (lf 7822230229749414133804)) (node (lf 12148170899) (lf 128108474425509) (lf 774702706844860440) (lf 837768494790950964))) (node (node (node (lf 927837191354318982) (lf 8043744303011894837332) (lf 927837191354318982) (lf 927837191354318982)) (lf 15638143173) (lf 991351) (lf 8412553052910864777244)) (node (node (lf 5972959257) (lf 7517061216) (lf 5972959257) (lf 5972959257)) (lf 14295916739) (lf 3375445) (lf 12483166266)) (node (node (lf 125906229436579) (lf 8191327257303536304202) (lf 125906229436579) (lf 125906229436579)) (lf 6241820749) (lf 15301640199) (lf 7822338316140471222316)) (node (lf 12148162708) (lf 9076870068535266394278) (lf 8043699234030272217112) (lf 954862085102796852)))) (node (node (node (node (lf 4630683653) (lf 1035926877858742324) (lf 4630683653) (lf 4630683653)) (lf 12550815914) (lf 7315742765) (lf 83569998037016)) (node (node (lf 7748434236364146507923) (lf 1035944470581657684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 113263389532354) (lf 210014640652350) (lf 963856089278496796)) (node (node (lf 981871590655615122) (lf 7969732107153134878732) (lf 981871590655615122) (lf 981871590655615122)) (lf 52232775721031) (lf 3457381) (lf 125358687682646)) (node (lf 102816082665643) (lf 12986944728738600517712) (lf 6862891440528599253016) (lf 981879283209945132))) (node (node (node (lf 1237127) (lf 102262635233338) (lf 1237127) (lf 1237127)) (lf 13624713411) (lf 16040902862) (lf 10469851164)) (node (node (lf 99516339658901) (lf 1026938370838528086) (lf 99516339658901) (lf 99516339658901)) (lf 7449731147) (lf 3391773) (lf 85769960898588)) (node (node (lf 6375612447) (lf 972888576092618784) (lf 6375612447) (lf 6375612447)) (lf 66526963769429) (lf 3391859) (lf 126459138850916)) (node (lf 1433767) (lf 15504007331) (lf 10201415704) (lf 94565517049900))) (node (node (node (lf 918820095555379332) (lf 112157300359244) (lf 918820095555379332) (lf 918820095555379332)) (lf 15369609413) (lf 2023651) (lf 7822230220953321111580)) (node (node (lf 10256524826167014998022) (lf 1035947768579670106) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 14027448525) (lf 3473723) (lf 12080382004)) (node (node (lf 15235063971) (lf 8781623050071129653290) (lf 15235063971) (lf 15235063971)) (lf 120410684874907) (lf 3506557) (lf 8412526040109193527340)) (node (lf 12550824099) (lf 127558718603428) (lf 7896017195049270280216) (lf 918833286473154612))) (node (node (node (lf 5436088337) (lf 963886876006727764) (lf 5436088337) (lf 5436088337)) (lf 15638077577) (lf 974935) (lf 837755300651417628)) (node (node (lf 119307280490633) (lf 1035953266674679908) (lf 119307280490633) (lf 119307280490633)) (lf 14430134419) (lf 3359063) (lf 119860458373196)) (node (node (lf 125906229436549) (lf 8781650096957661364312) (lf 125906229436549) (lf 125906229436549)) (lf 53332690034775) (lf 983047) (lf 8412634126500250615852)) (node (lf 11946737814) (lf 1108016365720846502) (lf 7896161310237346398232) (lf 8486466143189543338036))))) (node (node (node (node (node (lf 1335429) (lf 8412697181293080428596) (lf 1335429) (lf 1335429)) (lf 135251876954262) (lf 66528037642341) (lf 954846691403137048)) (node (node (lf 14026940553) (lf 981901275053113428) (lf 14026940553) (lf 14026940553)) (lf 127557845942408) (lf 8121147497) (lf 918820093407363100)) (node (node (lf 118757524684936) (lf 126451891126374) (lf 118757524684936) (lf 118757524684936)) (lf 48933972254741) (lf 3440987) (lf 13691191372)) (node (lf 1026919682631049348) (lf 6376087631) (lf 98962489376779) (lf 8043735273822407524396))) (node (node (node (lf 10000375941) (lf 8486421110491804434490) (lf 10000375941) (lf 10000375941)) (lf 4094124077) (lf 7315693613) (lf 1035911485232824344)) (node (node (lf 46731190542357) (lf 8486484176279750525014) (lf 46731190542357) (lf 46731190542357)) (lf 44535388921925) (lf 3482023) (lf 1026906483659112476)) (node (node (lf 33537051025421) (lf 1071938082556870676) (lf 33537051025421) (lf 33537051025421)) (lf 1108007568621101266) (lf 3391851) (lf 14630518874)) (node (lf 1417261) (lf 6913040483) (lf 702645112269930520) (lf 981879284820557868))) (node (node (node (lf 684626317392527492) (lf 954875278705459276) (lf 684626317392527492) (lf 684626317392527492)) (lf 1017928978064244931) (lf 62129856913489) (lf 7527046286976412385308)) (node (node (lf 99516339626117) (lf 117655798153302) (lf 99516339626117) (lf 99516339626117)) (lf 16040730831) (lf 3309861) (lf 117659287601196)) (node (node (lf 14966579351) (lf 1044957166320730144) (lf 14966579351) (lf 14966579351)) (lf 119311441764505) (lf 3424633) (lf 15435956326)) (node (lf 1433773) (lf 59930430971973) (lf 7527046284777389129752) (lf 7896044232040197341236))) (node (node (node (lf 1695889) (lf 1026932873280389196) (lf 1695889) (lf 1695889)) (lf 125908377247941) (lf 1728691) (lf 8486313007608072929308)) (node (node (lf 14429708439) (lf 1035953265466703968) (lf 14429708439) (lf 14429708439)) (lf 6107603027) (lf 3178821) (lf 12080578612)) (node (node (lf 15235113123) (lf 1071975465952673854) (lf 15235113123) (lf 15235113123)) (lf 6510321755) (lf 3441023) (lf 7527109346167288709164)) (node (lf 4094074917) (lf 108203214782563847118798918) (lf 810731503327019032) (lf 7896161325630509187124)))) (node (node (node (node (lf 1597603) (lf 981883682867068980) (lf 1597603) (lf 1597603)) (lf 20938948632) (lf 13355938164705535475786) (lf 8412679151501408124952)) (node (node (lf 10134659219) (lf 116555749523540) (lf 10134659219) (lf 10134659219)) (lf 58829979623499) (lf 958557) (lf 954848889352650780)) (node (node (lf 102815008792731) (lf 1071978764957499486) (lf 102815008792731) (lf 102815008792731)) (lf 102762974726246480931749908) (lf 3408225) (lf 125358553464916)) (node (lf 15503515811) (lf 122610177982622) (lf 98963563118603) (lf 954857686519414828))) (node (node (node (lf 13221666949) (lf 954865382027067450) (lf 13221666949) (lf 13221666949)) (lf 4094009373) (lf 7584211051) (lf 98966515908636)) (node (node (lf 86321931657363) (lf 1026938369496318038) (lf 86321931657363) (lf 86321931657363)) (lf 114362968260804) (lf 3293449) (lf 85769960816668)) (node (node (lf 86322065875085) (lf 8781650059574266019860) (lf 86322065875085) (lf 86322065875085)) (lf 1777753) (lf 3375473) (lf 14630649946)) (node (lf 95119232770189) (lf 7181492323) (lf 112160387203096) (lf 94565516967980))) (node (node (node (lf 614411) (lf 963882478497087564) (lf 614411) (lf 614411)) (lf 11953940561512599404548) (lf 1657386792527921232) (lf 8412490002516081475612)) (node (node (lf 6641530511650192507012) (lf 119854284406874) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1071978771065200842) (lf 3391797) (lf 11543642156)) (node (node (lf 10625473221738958618640) (lf 8781623046772594769956) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1794139) (lf 3187075) (lf 983152)) (node (lf 1482931) (lf 107598678076771388835266596) (lf 774702705234247704) (lf 8486340042399976734772))) (node (node (node (lf 1433759) (lf 112157703094348) (lf 1433759) (lf 1433759)) (lf 8412670172895966150788) (lf 958549) (lf 7527109337371195686940)) (node (node (lf 2214797335) (lf 126450951569504) (lf 2214797335) (lf 2214797335)) (lf 5839151123) (lf 3260743) (lf 125356808634426)) (node (node (lf 10773348923200854310916) (lf 8781650085962545086532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 6510321749) (lf 83569326358535) (lf 837764095804915756)) (node (lf 93091568025196665124454420) (lf 135805324288167) (lf 837753100017549336) (lf 8486457135990288580660)))) (node (node (node (node (lf 4630585349) (lf 8486529193584326639668) (lf 4630585349) (lf 4630585349)) (lf 33539064422427) (lf 7584194667) (lf 981868289704280088)) (node (node (lf 10403111059) (lf 1026937271326900308) (lf 10403111059) (lf 10403111059)) (lf 120410282221763) (lf 1711431637323710524) (lf 954848890426392604)) (node (node (lf 120409073885339) (lf 8191327221019652587528) (lf 120409073885339) (lf 120409073885339)) (lf 972894631594852500) (lf 3375461) (lf 14228062292)) (node (lf 58827831877675) (lf 53332690018385) (lf 125352379449355) (lf 8412679162496524402732))) (node (node (node (lf 319495) (lf 963872581281824826) (lf 319495) (lf 319495)) (lf 1597507) (lf 7449960551) (lf 119857237147676)) (node (node (lf 117108525670547) (lf 8486529212276024311894) (lf 117108525670547) (lf 117108525670547)) (lf 1695823) (lf 3244303) (lf 1035913683316555804)) (node (node (lf 10537304204) (lf 8560289133987883630618) (lf 10537304204) (lf 10537304204)) (lf 66526963769431) (lf 3482023) (lf 868448)) (node (lf 4228243495) (lf 15369789635) (lf 10201333784) (lf 1026915281094344748))) (node (node (node (lf 112711552835717) (lf 981896877006602316) (lf 112711552835717) (lf 112711552835717)) (lf 117111747289283) (lf 811059) (lf 774704905868115996)) (node (node (lf 7822230220957683957892) (lf 1026940569324912730) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 53331750395921) (lf 3178809) (lf 116560312827956)) (node (node (lf 11208532131) (lf 8781650069469870669862) (lf 11208532131) (lf 11208532131)) (lf 12765561280206010400794) (lf 3416479) (lf 7896017206044386557996)) (node (lf 1532083) (lf 125909316706469) (lf 6862999526919656341528) (lf 7822338320538517733428))) (node (node (node (lf 1140957193) (lf 963886874932985940) (lf 1140957193) (lf 1140957193)) (lf 14564237449) (lf 8121147495) (lf 8486340029205837201436)) (node (node (lf 84122774184073) (lf 8053932128) (lf 84122774184073) (lf 84122774184073)) (lf 14295916691) (lf 3391829) (lf 12483231802)) (node (node (lf 99517413499013) (lf 8781623067663315697738) (lf 99517413499013) (lf 99517413499013)) (lf 6241820701) (lf 15301640203) (lf 7896125292435443646508)) (node (lf 99517749035156) (lf 1071984270166999206) (lf 918817893310365720) (lf 8043744285419708792884)))) (node (node (node (node (lf 4630814725) (lf 1035926878395613236) (lf 4630814725) (lf 4630814725)) (lf 12550815898) (lf 7584194661) (lf 83570400690200)) (node (node (lf 1220629) (lf 116555749605460) (lf 1220629) (lf 1220629)) (lf 119860593524939) (lf 210014640521278) (lf 963856090218020892)) (node (node (lf 981886983818403986) (lf 8191093036038052151308) (lf 981886983818403986) (lf 981886983818403986)) (lf 103367511432038939215151174) (lf 3506533) (lf 126458199326806)) (node (lf 102815948431523) (lf 12986944728738600517664) (lf 7822122132363240767512) (lf 8412697176895033917484))) (node (node (node (lf 1368199) (lf 102262635364410) (lf 1368199) (lf 1368199)) (lf 14161584323) (lf 16040902830) (lf 10469900316)) (node (node (lf 117108525703317) (lf 1035945569153761366) (lf 117108525703317) (lf 117108525703317)) (lf 7449731143) (lf 3490077) (lf 85769960947740)) (node (node (lf 4228112411) (lf 999910174259494944) (lf 4228112411) (lf 4228112411)) (lf 53332287332377) (lf 3506547) (lf 15301689444)) (node (lf 1958063) (lf 1876069) (lf 10201464856) (lf 94566053920812))) (node (node (node (lf 918828891648401540) (lf 112157703012428) (lf 918828891648401540) (lf 918828891648401540)) (lf 13758931077) (lf 2023635) (lf 7896017197248293535772)) (node (node (lf 10268893331) (lf 1035947769116541018) (lf 10268893331) (lf 10268893331)) (lf 14027432081) (lf 3522875) (lf 125356405981236)) (node (node (lf 11476983971) (lf 8781650071668893925418) (lf 11476983971) (lf 11476983971)) (lf 122060489244874) (lf 3539325) (lf 8486313016404165951532)) (node (lf 12550824083) (lf 1044961022799544484) (lf 8043591147639215128600) (lf 8412634130898297126964))) (node (node (node (lf 9731940489) (lf 963886876543598676) (lf 9731940489) (lf 9731940489)) (lf 15638143113) (lf 7986798679) (lf 7822338307344378200092)) (node (node (lf 84122707067016) (lf 125351842627684) (lf 84122707067016) (lf 84122707067016)) (lf 14698569923) (lf 3424599) (lf 13690994764)) (node (node (lf 810742502000967812) (lf 8781695132953935151192) (lf 810742502000967812) (lf 810742502000967812)) (lf 6510338139) (lf 983051) (lf 918828889097732140)) (node (lf 16510238886) (lf 1908841) (lf 8043735262827291246616) (lf 963869283418030132))))) (node (node (node (node (node (lf 1597573) (lf 8486484157588052852788) (lf 1597573) (lf 1597573)) (lf 8120606745) (lf 15638257893) (lf 954846691940007960)) (node (node (lf 1712273) (lf 1026937269984690260) (lf 1712273) (lf 1712273)) (lf 127557846040712) (lf 8121147481) (lf 918820093944234012)) (node (node (lf 118757524668552) (lf 126451891175526) (lf 118757524668552) (lf 118757524668552)) (lf 51132995510293) (lf 3473755) (lf 117661971955796)) (node (lf 1368103) (lf 122610245099727) (lf 1026919677798285323) (lf 954857685445673004))) (node (node (node (lf 11074117765) (lf 918836585679126586) (lf 11074117765) (lf 11074117765)) (lf 4094124061) (lf 7315497005) (lf 83570937643032)) (node (node (lf 46732801155093) (lf 981902373625217110) (lf 46732801155093) (lf 46732801155093)) (lf 59928820162629) (lf 3178761) (lf 1035913683048071196)) (node (node (lf 33537319477269) (lf 8191264177221939052564) (lf 33537319477269) (lf 33537319477269)) (lf 9076798002144061571222) (lf 3441003) (lf 125358956118106)) (node (lf 11068532865973856059428) (lf 7181475939) (lf 702645112806801432) (lf 1026915279752134700))) (node (node (node (lf 106507) (lf 954875279242330188) (lf 106507) (lf 106507)) (lf 1613893) (lf 62129722695761) (lf 7822194192156302082076)) (node (node (lf 117108525670533) (lf 1026940568519573594) (lf 117108525670533) (lf 117108525670533)) (lf 14966972619) (lf 3309863) (lf 11543511084)) (node (node (lf 53328528793625) (lf 999889283538468900) (lf 53328528793625) (lf 53328528793625)) (lf 14564384921) (lf 3449251) (lf 15436021862)) (node (lf 1417361) (lf 57731139018789) (lf 7822194189957278826520) (lf 8043618184630142189620))) (node (node (node (lf 1302663) (lf 1035940071595622476) (lf 1302663) (lf 1302663)) (lf 117111747289221) (lf 135255098540210) (lf 810733701947621404)) (node (node (lf 7895918115861830975622) (lf 125351439925344) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 5704933443) (lf 3195205) (lf 112162668904506)) (node (node (lf 8338730055520019054755) (lf 8191327254005001420868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6241869909) (lf 3473791) (lf 7822257251347178405932)) (node (lf 4094074901) (lf 108203214782563847118798886) (lf 810731503863889944) (lf 8043735278220454035508)))) (node (node (node (node (lf 873787397950718084) (lf 1026919677798645812) (lf 873787397950718084) (lf 873787397950718084)) (lf 34638710399027) (lf 13355938164705535475754) (lf 963853890657894424)) (node (node (lf 10403094675) (lf 116556286394452) (lf 10403094675) (lf 10403094675)) (lf 99739700883462732043010058) (lf 893021) (lf 8412670146501176623132)) (node (node (lf 120407194837147) (lf 8781316786604770230280) (lf 120407194837147) (lf 120407194837147)) (lf 102762974726248130400518164) (lf 3440993) (lf 126458065109076)) (node (lf 15503581351) (lf 122610177917086) (lf 125351842578439) (lf 954857687056285740))) (node (node (node (lf 13221798021) (lf 954865382698156090) (lf 13221798021) (lf 13221798021)) (lf 4228341807) (lf 7584211047) (lf 102265050841116)) (node (node (lf 99516071190675) (lf 117654858498134) (lf 99516071190675) (lf 99516071190675)) (lf 114362968260748) (lf 3244301) (lf 1026906484061798428)) (node (node (lf 10537353364) (lf 999883785980084250) (lf 10537353364) (lf 10537353364)) (lf 53332287348821) (lf 3408241) (lf 14630715482)) (node (lf 11611185293) (lf 6913024067) (lf 116558433779736) (lf 94566053838892))) (node (node (node (lf 80999653353768227677749252) (lf 981896875395989580) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 13758931139) (lf 974947) (lf 8486276978811053899804)) (node (node (lf 7822122132367603810436) (lf 119854821277786) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1712209) (lf 3424565) (lf 11543707692)) (node (node (lf 10625756950164884619280) (lf 8560289139485441769508) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 12765570287955625001034) (lf 3219847) (lf 6862999537914772619308)) (node (lf 12550840499) (lf 107598678076773038304034852) (lf 8412490000317058220056) (lf 837768493851426868))) (node (node (node (lf 1695903) (lf 112158239965260) (lf 1695903) (lf 1695903)) (lf 12027736546106338197510) (lf 958517) (lf 7822257242551085383708)) (node (node (lf 2214797333) (lf 126451354222688) (lf 2214797333) (lf 2214797333)) (lf 14430150867) (lf 3195211) (lf 126456320278586)) (node (node (lf 99517413499043) (lf 8781695121958818873412) (lf 99517413499043) (lf 99517413499043)) (lf 6510321741) (lf 83569326358539) (lf 837764096207568940)) (node (lf 99517816152213) (lf 131407143526567) (lf 837753101628162072) (lf 954862084163272756)))) (node (node (node (node (lf 2483134469) (lf 1026919679140855860) (lf 2483134469) (lf 2483134469)) (lf 11584834534455804051482) (lf 7315742821) (lf 1026904284635856920)) (node (node (lf 14161207443) (lf 1035944469642133588) (lf 14161207443) (lf 14161207443)) (lf 120410416439491) (lf 7449862207) (lf 954848890963263516)) (node (node (lf 120409073868947) (lf 8781623031379431981064) (lf 120409073868947) (lf 120409073868947)) (lf 117112082825364) (lf 3391845) (lf 119861129461846)) (node (lf 90068884478223274941366282) (lf 53332689952801) (lf 6346382606463792283672) (lf 963864885371519020))) (node (node (node (lf 581639) (lf 963872582892437562) (lf 581639) (lf 581639)) (lf 4765294659) (lf 7449960495) (lf 10469769244)) (node (node (lf 117110136283283) (lf 1026938369899003990) (lf 117110136283283) (lf 117110136283283)) (lf 5436465227) (lf 3260687) (lf 1035913684256079900)) (node (node (lf 1302559) (lf 8781650062872800903194) (lf 1302559) (lf 1302559)) (lf 53332287348761) (lf 3506545) (lf 917600)) (node (lf 7449600047) (lf 15369789603) (lf 125354526933016) (lf 1035922479812231212))) (node (node (node (lf 112711552966797) (lf 1026932871938179148) (lf 112711552966797) (lf 112711552966797)) (lf 125908377182403) (lf 679987) (lf 6862999529118679597084)) (node (node (lf 7822230220957885309060) (lf 1026940569861783642) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 62128917192721) (lf 3211577) (lf 117659824472116)) (node (node (lf 11476967587) (lf 8191327239711350259754) (lf 11476967587) (lf 11476967587)) (lf 12765570287405265141786) (lf 3441021) (lf 8043591158634331406380)) (node (lf 1466531) (lf 128108474179749) (lf 7527082313574408159256) (lf 7896125296833490157620))) (node (node (node (lf 2214731789) (lf 8412679184486756958292) (lf 2214731789) (lf 2214731789)) (lf 15637979273) (lf 8121147479) (lf 837755299711893532)) (node (node (lf 119307280507029) (lf 8053981280) (lf 119307280507029) (lf 119307280507029)) (lf 14698602707) (lf 3424597) (lf 116561923440716)) (node (node (lf 125906229502117) (lf 8781623070961850581072) (lf 125906229502117) (lf 125906229502117)) (lf 6241755165) (lf 917511) (lf 8043699245025388494892)) (node (lf 12148048020) (lf 1108013067185963174) (lf 918817893981454360) (lf 963869282746941492)))) (node (node (node (node (lf 9463472261) (lf 98963563561012) (lf 9463472261) (lf 9463472261)) (lf 12550750362) (lf 7584194637) (lf 83570937561112)) (node (node (lf 29139004465171) (lf 116556286476372) (lf 29139004465171) (lf 29139004465171)) (lf 119860459299010) (lf 3162371) (lf 981870487116922908)) (node (node (lf 981886983952621714) (lf 8560262104693537964044) (lf 981886983952621714) (lf 981886983952621714)) (lf 103367511432038939215151126) (lf 3539301) (lf 14362165334)) (node (lf 102816082649251) (lf 12986944728738600452128) (lf 7895909108658213191704) (lf 8486484153190006341676))) (node (node (node (lf 9739988966106397196292) (lf 8043735291414593568844) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15235326147) (lf 16040706222) (lf 10469965852)) (node (node (lf 99516071190661) (lf 1035945570093285462) (lf 99516071190661) (lf 99516071190661)) (lf 7449862223) (lf 3522845) (lf 98967589650476)) (node (node (lf 6375858207) (lf 999917870841004064) (lf 6375858207) (lf 6375858207)) (lf 66526426865689) (lf 3252619) (lf 15301738596)) (node (lf 11745452199) (lf 59930430972003) (lf 10201530392) (lf 94566053969964))) (node (node (node (lf 81605370723245044590002182) (lf 112158239883340) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 15369674949) (lf 2023603) (lf 8043591149838238384156)) (node (node (lf 10671562903) (lf 119854284488794) (lf 10671562903) (lf 10671562903)) (lf 114912791199888) (lf 3162431) (lf 126455917625396)) (node (node (lf 12013854883) (lf 972885277557686334) (lf 12013854883) (lf 12013854883)) (lf 122060489244826) (lf 3359103) (lf 810742498040643628)) (node (lf 1482805) (lf 125909249589412) (lf 810731502253277208) (lf 918833287144243252))) (node (node (node (lf 1187981) (lf 981901273442500692) (lf 1187981) (lf 1187981)) (lf 127557846040772) (lf 16577781975) (lf 918820092333621276)) (node (node (lf 972861642219094152) (lf 125352379498596) (lf 972861642219094152) (lf 972861642219094152)) (lf 14698569875) (lf 3490135) (lf 125358016593996)) (node (node (lf 1026919682631049378) (lf 8781695136252470034526) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 6510338135) (lf 810742494416699399) (lf 918828889500385324)) (node (lf 16510238870) (lf 62129454243941) (lf 954846690329395224) (lf 963869283820683316))))))
set_option maxRecDepth 524288 in
private def p17755 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1342533c47f065129961d383ca94c70cf4530c2e50615297e17183330615136e29e84a50891086620d81950432103c29184da8a6714cc29e4a5d8a46103a4d4c9a9081d296e1be835093d727ac29c493d94320c222adc4690ab506fe0df815d032124ee0dd839882cb0384177832882c7058c0b28466873305540c84397873225cc1cb893a87330e541cc893c94b301fc0d5805c893711e424d4a578016291c4c280ce94ab107451a455f8abe1502529c3a7051d29462258a4f894a15224efc9df06a1293601580d2949714442ab4a49805e003a523c3b907c71204233426f857a0f8c1374a45881e064c10d4a438a1215a42838523085a1034520c44f093128fe0ea821a947b1b8c37284050db928ee152839a9473124c519837f09e628de4c38498937f124c19789be946b0e941e54a3385c60cbc1854a3187ce142c28a4a2d85c628b2517c5110ad128b6197849d061613dc2b240bb817607ca515c0c303e528a617b835e81af023c08c40d181ae000c06844bb89761432513c25906312896178816093ef148c4fb4a2385e20c42510c3c90a32149a50fc53d094a113250ec08100b9286e23183de943313e42ab4a1786fa28561b2839c94270bc41894a1184b20c5a507c4f5070a0f24229830893ef10544fb4a0d85e20c5a505c057026928260e781f2940f099418b4a0589060caa501c48303fd2806177831493ff097c18c49fd85de0c4a4fdc26507bd27e624180e103fd27de2168410897b12f42ab49f58a1a0e6a4f9c11506bd27c612f831093df0df41a949ed8a0a27ae27b830a93d3031c18b49e7876e0ed400749a98a4215422b0c2cf07350d561b383548abb15440e584d90431156e25c848a8ab3072c10c455582ae06822a9c0c903ed153e24585450a4d0d5617283548a9b000c0be454780ca018c21f40998132073c08c453b82fe06040e881f28a6b07340f844cf899e07b2295c27d020105360f98182809f053402744c386860bbc0b0415982b205f2258c41d0a25053625884c3029908fe11f823d08cd14a62ab851107350e360738203890607f20fdc1fb08be080a03ac0bf0719011e0238074879b00ac4d4404180620102147c46b0799062601a8188832f012c0cb426f806e09ba027c047009d036e01980da809b013414741ed88de07b2187c46d061d0c36236830c861711b4185430988da0c221e7c46b079d0f2623583c8879711ac1e540458076011227ec54709f914662a385188a2715542a944bb8aaa12ea271c54d0a75127e2a6849e89bb138c26e44d389c6134a265c4e3099512fe27184be8a23144c28845098a26142227fc51309fd13e628984f8897b144c25e45238a6a14a228dc5350a3512862b084a08a431584291450b8ac21482262c50b0989130e29584c28003153c00044e78a9e139a24ac55d0929155e2ad84948aa7154c24a45518aa2125229ec559092914e62ab849488b314f422c44a18a721162000c4a10001127e24f8000832300f40c840e78076039a29fc01f007214fa270c50b09c126b61bf8790898f008c4d6404580420112251c0010946131a4f2c00b04d9026e06e809a904f05540c04825810e0b0c039404581ea0112277c54f09dd13c64138435104912ce01e81bb00e50b6616e807280bf017c259854d09e20b620e0c1c1034514ee259805e894f017c259854d094e0102260c5550a76116201fc031007d053e02f84c1029d12be0ab817c895700ac0aa817c80eb00c403a804f007e12ac25749e386ca0bac1bd835093c305740df81a28947142c25144b9892a150c2aa855280cf018403384b893bf158c281c5550a0515162a3854489eb155427a449d88f60dfc24e455f8ac2157c4e249dd8f4a0e0c3cc49db858a01ca4ecc2cb071d14fe03e8044895714fc25544d98ac213624c8c459092a264429c49d7893a12544c8855e89d7261c28a44c98a9e132225ac05f04de12d429f84ea8973008402244b780be12dc25c80da93ab00e402249d1829a017c260c9d1098114962b181858aaa14920bfc17f000a06124e9c095023d27462a684b28a67112c252c4a50a6526264c4848a939f001c006817c939b0b3c15649cb890603840eb81fe82c30964188415f82be058423349c986e205241ce49c781c20802094c10b02512716239849c899b155426649c3817626f60e681f2873f12541cf89bd0aa527064cf800e937f0e7423682e30a1e13dc18549bd8aaa14324ddc0bd025d26861778345017a0c4a267c4951342133a27bc54709ed14062b0850089f7158427d49b9843a087c0ed81a0936f151c26749b5837e06824d9c4990892157c2b0852c93630e6c4d7c5450a8e143a0acc15902ae08824d6c039010601124d5c08d019926a606680090305137e2a684de89db13b425cc52b0971269e0e781f080d701ac00749a588d60f3c4d1c4950a3226862a38556933f05640ad8466933b0234067438d815e05bc007438b871a01bc1c5499b85860e3a4ccc2f905f611940f8899782f605cc007499586d20a3420c834f1327125428089918ac215424c7c419051a104228bc543070b155428b435788ca11740a081fe85770e141ab82bb093126361b4828d06a9262e1b28350931315044c3c5610abd21ee43d888d066222c243dc335067621ea4c2c2f305ea003a4c1c41b0e9126061b2837b05d60d3a245c4690915) (ReplayFast.packedGroup 6 0x28da3bec41f08421df25ccc37d15f523f627e85048f6323f4210841d0f6123f647e84250f752e5e22e84651715228e1be88a2972b05ac3634b9397260da41b2885e9727233c1b78854972326dc5c7c45503d92e36114865497172d0c10d4b8989020eec2334b8791ae0d944754b85804a01fc02c4b8387060df44594b818d46233c1b586ac8d470d941b886a296ff1f6c1b4880294430e9c59d840114412df65be866106d6200a5bec36506e2197a5bdc22b045219325bcc1d515152dde1c188ac851f14e44db851903da2dcc1474b7588fe119a5b9c247013a0c5a5b8cb710d0e0dbc3564b7186ee0dc442f4857967623c2340c85706de0dc4340485790ae0ddc3524b6f96de1f6c1bb866096df0dbc1b8865896db0bc4017802b062d26464c881a096d71e141b287868d171a2c1b2836b0d191a2e43f83710d1526c64d88a6896d32cec2928b5c94e31094289451d94e214725b3c2e311551a7e1ba869e95cf029c1854991876e2b9a1e0c3c113212d961b3836d11951a7e1b3836d0d3d2d8e2b18b5c96c315a45ae4b5f8aae264427c81e306152d7621a847909312d6e172893c96b309245074b5782122a425a8c22916a12d5603d89d096a70d9c1b68802909f0d9c1b9836d109d2d460b58584969f0dfc24c4b4d822a0d7c232821c9697118c10e4b498902080249ec46d12792d1e5a18a3e968b10d440e4b43887a2b125a0c3fd04fd2a3e1208a8e967f14f42918b3a967b0cc419d88ac8ef7105c3bd4b3b875a10d42064b39883610643a84b3789022b12430c861084a108c3be48618f62109c430477b883610643bd467f82fa0f7a33ec67f166e19f41b7868c966f0dc41bb88408cff0dcc1b683750cfd2cd634b8377108d2a362008a8c9667020402d4b31880229aa597ca7d07b1286650c830e965b07545234b2b86fe292a594c3310d311636239847911f5162619888ae8b0b0e9c20b858393460f2a155c5830b1216144f7858c85430aac160831105e60bc41504b2788fe0fea2a7c54f14fd2c96517839a96470a8416082b2813702c404d49af873a26bc24548a386fe228a590c26713d12c7e234846b102d27d628189f4963b10d44684b1b800e060a58ccb0f161a1ca258bc2f9001d2c064118b0110252b66290852c8ccf2b643334b1588fe0c92589c4f90a392be63f38af90fdd2c0e581850496230bec0074b0f88062a32586c25b14e92c2e245830907fa091c1ec4b0983fe2c1e0a0809502352c16202844a85930b2421f4b0389ee079c1854993932623824f6caef05ca0cec4f64b0193de203257fc1090439264e4c98aee95fb14bc2244afb88f210bc24c4af98fe227bc3f44af7913a10bc44b4af586fe0c7a579c22b0c6d23be216843511dd2266216843511312bc61be837f10e52b462168ad095df0b941a74aed85f6119a575c4351311281617d80e314091566111855895d3081c2dd4ac9885a2b22573c15707bd2b9627c854b14d12b8e06c831e95c300bc1594adf82f20f7a56ec46908da1fca56dc3b3080e0f6a24dc42f093519c6111822b0ce1081622d82048a9f11cc201854e95b3088c115867695af19a411387d095ab10544804ad38a86122a13ac10104ea03f22fdc3350bf52b4621a881a8abb088c2ae4acf9212107447f47cb8f96089c33147cf86760cbc40046678f9e089c3334a938a8a29a2518c3ff14610f9623c83e48433089410c4a3988f628e20b2c34502c904a6113812894c70db45494a4386ce298a4f7c42d14850ade1b289ee809b0adc026435982860d62529c41714a529fe20a8a7e94ab0ffc52a4a3386da28ca556c3e915592b36232822095970b4c1cd4ac9880a2622563c46f044614f2562c1d503f92b0e0538a5e95830d0c1884abf8012000c0c14abd883a0f2255dc46504012ae60e7821c956f00ac06a486390c62adc20f841d10c12ade43188fd084621b2431c4150832105c4314ab58f16108444e486b845608b43b141b589020ecc1f840479136092443540118022011a0c4c151036a0622559c15703012ac6178835e82530dac0944aaf88ce08fc4dac3bb001d26262398989093108e61b6833b0ab5013611c82a5009910f60ae89b486b30b1c1ac838e887710ec038843c94630e9452a842f14612ab622d846102be2aae0dd819086670ccc19b8339111d2aa621183c8954f0d9c1728308809f01dc0274aa58602119a551c48304092a861ec8a9f88c20c5a1f2c42f07c90cae01d846108b60caa0b2c48302c92a7608a8a9095370d9c5304a07874e105c1e543f988c2116c19443f587f2116c1fa44e785de281a254c47309310f3e02b82b2807f05ac21283ce802b005401f824d09ce12a254cc0a7061d2a5e1718308943705dc50d81f0952b0ecc1fb4a93814e28ca548c1d504390a6611d829893a304e44e84a8f8486119a1b0c10905160d82546c47509152a2e1778a898906119a543c3a70791290e20a837d1486114c2288a85881a149424c4a4386fa1054521834e95070f2c229830a945b0db45164a75876629d2540c48306490d3e1b2837d069d29fe21583ad081929f61298263001d279600189e494f7088c2994a7989e629de27d831e94eb101c1ec4a7385a614a2525ca4b0739116622c8a7189f20c22537c30b09f21162515ca2b01861194536c349062529ae289854314d311cc24544d18a36)) (q (ReplayFast.packedGroup 6 0x17e419e849f0ac612642388b8a8b17073c05d88710c520a34577850509ee162c521481993de22823f1c6f715821c4a3efca4f14d11f5617c846685830b0414e479188fe2664233478585ca0db40e7833b0ef2141452d810915711de627b87788f030a2c12382ac886f2d745b48563051613d421b82ac893f0b9424f47798b160c2a3bbc50106a11d7e062817b03e9162e04e81f28a6f0f8c52d452d86fe2bea250c5110a6d10de1238aa687c714245b0435586e621721a7c52f0a5a06144c38499089e291216aca9d00d10b4628985630931080e163829a80d3080c03486d885572e945278b0e80d3080c15580690fc50aae0348203174e1b6c41f812106aa0f8c250828d05560a3419d82e506fa2bbc4f689ef069e1424281858b05a20b542b4850d138a12a41ce843701de2742250c33b05ca1f841be842d0952158c24fc4f50a0622ba209c09d093d0f8e5d387d5051a2be21aac75f0fde1f7c5ea82e5067611cc40f82d3073626cc286850f103213d42a283b3161508860538a42840701a4101872f176e088411487af0f022eec3de4221974e20fc1aa83e304420cb4172846f08262edc3b94413974e20fc5db85510a42155c284885f156a0a344ca810910ae0de442c8b8284432edc23785570a1223d419e832f0c4e230c52d810903aa120c110843d138d0f8e1aa8ba7107e11bc5db855709f20b94185809d0aa2148428483e3109e104a24fc109025d104e42f8bad11ed0f8e5ad85570a2223d4437899306fa28ea1aacba708de2edc591888e84072e9c034883f04061c941aa8ba704521e1451f843d07c60b8c209879087c711cc114833b03ce2b140fd830b09060364279879109f62bd21aac72506aa2e9c41f81d506761ddc23785510a42127c25082e108a60b8c1f18a3f032610f42078ac5086a120c45244a18eee0cec237855709f224f4185824708de1ddc2a8847314d6078c1fe84a107460f62272c1570341127e23785390a8a155c27c8473147e2d0c21e88a7158a0b8c22d8b0a86ab2e9c3844203974e01a441f820306aa27d43bc424d893e139412649f595220424428477986aa2e9c41f8778931b0ecc1ee48af86160274427c12f0212296a3bcc77d08de1dce2ab850916ae296a1aac773109e08a43bc828d06a921665a5840708fe0fdc192843d15990d565488a3f0212064c1aa850713ee1eb2427cba7107e11bc25785510a42155c284877305ca07545488a3f021210f44c688df10b20ecc203878d89020fda3b9cba7107e11bc25787ab0452155c28482e503aa2a4451f8109087a0d440fe8383090622ba101c773109e2e9c581883f04060a3423782b713de08a43c6420383aa11bc3c582290aae142410e821b021210f44f1820310f11dce4278ba708de20fc3b98229160615444c3884308e60df424c842d1089213e5d3870a907f213c41f434f86fa27d41a74b23913e2f344234b039606109c20c878a9607210c20d87728ebf2ce45e4875e956b217c5a688cf131a23d2551c0e115452146172833b1606296a420c2e5131920fe420836f06ca20fa420c84106d221fa1f1c3b307c51dde428841908361dda52dc2e514b512be257841908361de2257c85b084e1eaa0acc3b7076a2f0a099cab5082a106c3c6406980d22d2c12d83df02b2014c015813280d304540348269800e014c1348b2280d301a4086825b07be0cae257817d03b6086a086c111021a04541db83b500d60cac5e14bd986da0d9c4674bd786ca1c2a5a6c8cf05ca223a034c069022a2d344dc839104b60b0c14982ac93230b1c1c8406984b601a20eec1dd043519fe1b2888480d319fc591805300d228fa33fc00d000e0ed433f419f9522043407381fa80d32644034819f17852f561be880897a70cb418c80bd0bbe204c40083370bcd2f461d6842b081d2f3e06481f28feb0dfc1be87f486570e3c1954bcd851a0ada2efc5db0bbe0ce43fb45db86820cd42ed4b01837201fc0e447e3904220343f1828d16012f2e21689889793109c3ef47d986de0d943ec4bc783ba08725e2c5d3066e1e6230ac615066e22aa5e1c1dd001e2f06088821c977f1e944f1879883bb076c0ee800e977b0edc0b345f386de0d942f94b2396460ac20d0c1b9034129ce1b78a72977711bc14682b713de08a43df4ac1851a27ba3bfc2ef15811df63be8419083610543bf4bb988fe21b246fc3ad086a29123d1cbb911be106c3d14bb9882a10843d04aaf955e106c20a87be976f2edc20c841b0f012ede3de842710dd2c961bf8335164a12a25dac0bd06920c624d9c473085e100c4d94bb3952228fc084843d13c62b14241848111792ec605e8134975f10bc4d948518f42109c4284bad885a0a344c7840d0326114c10f810913192eae5a583d8974f097c5d34ba9882a106c3d64ba7947e06e44c84ba5885e100c22449b980da26e2209c48315890ade1b285510a0214f429182b7069e042422984130326087a5d1c37f066a26224cfc99f02f92e860e1843e968728fc2418b42955f242421087bc91070db41b2888290db003c0ed8aae8f7705ac4d2451b89022d1a1f2c37f13910c6e47987ab11ce05ac20282070c3628fc21e81fb158a038424088af11da0e9452a85150a36261c285854915f60f9418d8b0e8efb1df443684270f752e7e0a48a4a973b08ec14f4b9b8aa228de23c842f06fe) (ReplayFast.packedGroup 6 0x1ed40e78817045211bc20d811511ae2e1c1be85130a7a158c291821b1202064c21687b0839f073c0f5402983aa00a20f0c0bd14d9069e19d86d480530adc0d3802911ea01a418d402996860e9c0d3811500d21e1451f8193087a2b14238848100521e4c3cd87a9070610d442b8498805301a40f087850a0e0adc0d38a3f087a2f04562848108ba064c265819f017a0c5c09a802914b1132e0b583a711de103c293851914ca081c20284ca8a0f2d0c0d38115119e0adc3d7816b00d21e1451f843d158a2e0c24088f111ee0ffc51a84eb16b9132e24f861c88170ee44da439785d6155c28487b283c30adc0d380690a0e0c6c0f08507034e2d0c1cb41e1953a141c15b81a708e60e9c20b846b0e160784392836705ca2d7a0f0c1df092607840f387e705ca29ba1cbc70b06621c621a9cb89001d0ade05d81a70db50a7e4ec83f0851f0e0c3f241eb979e141a0d3c28f0a2e0d941cb81a7066a0d0419d81eb06fa0a7c3cb85d113421e2a14fc46b084a05ac11485390aae1464284821d02120d442298489079507ae14781a7072e145c1b282b716860df420b8341066a0d941a6846b0ad20e2c2e48bb5017a127c12389bb04a21dd414f8109051a2f341a981eb124d0ade2358602834f0e5c28b828f034e1b2c1b2846b084a08a45358557080214245d941a7872e145c1478b4306fa2b241b281a70d8a0bac3f28a8d168e12043db41a786fa11cc20b836508d605ac1148513092a0adc2b184cb0932102c0d34397851e02ec3cf833506820cec1cb87fd0bc626843f743978a2e0df414780bb0f3e0cd41a0833b0e5610941968bc1072e15ac4d086d48ad717642b582ef13fa130c18880c70bae091c128828d14422ee42f04397866a0cb41a687bd0bb62f4c1c580bd093e094413081350fae0a7c50e828d072e25c23cfc0bb0f3e1b82403c2e50fcb150c28187b395fe0d423cfc517051e02ec1be8ac9168e120440d8ad10fc91e0e17580d905b5017e03d805e8e571d543a989a10b81180e2448b508a2f2d0c14780bb00d21e0c30187850db2145c1968773017a2e5c1894517947e10f456284810e561e8446c816b074a1004546851707951cae2398809103e05ac3958aeb0f3d1e0e14780bb08d62a743c18807147e10f456284811042220c3d987a111b2109459848218f0611cc439872b10421e7a439c41702d6207c404c401080a236a403c7830fea202451f843d158a12044038821886a1f9620089888f7b0cd43e787e48f070cd419d88728ad30cd419d878287c729dc2a0428f968622bc1b2834d0a0e218405d846b147e2a4421e8109158a1174240837d07c615a42848bbf131605ac114845308ae0a3a2b4c5690aae08a43de8b5d0f710f8e1be8821100220741f189e2915f2d0c28388610c06238445583a706fe28fc0c9843d158a120446e843510ae2d72454c49f1725180e178860290b3105c40f4773866a0d04304435394a60a3428a850106a5146e1a189fc8a0f01a4283889508da23fc3da841b11d60db454e88d701761dcc40b450783aa141c3d780bb102608a447a88610e2a11ac54e8bd90aa2148446f851b11e1141e430871510b207543de836d022a1e94548810914b6141c29188df0a361ee208ac1150439216638a836d017621842358a9d10b22084470877384521dca42cc861074e28fc0c9843d10b22a440848a3f03260db44068a5b0a0e148c2078b37168921660b5846b06da08a424a84cb034d02ee0e780bb17822162440c2f9148d218621284170f79216651f843d168e120c0cf48578a4a103a427c425082e1e2a40fc48b0a2e299240cc33f0662182a27ec4fd063d201617582db85b60d423f3c80304521e6a3f1c6fd06d21c92029c05302691e7640282290f391ece40482290f411ec6520840e8f2311444c547858f62105420d84170f651dee1be837f11511d7e1b68b6a8e570df44d6472986fa0dfc3044717874e103a301c11513e60d8c4dc89908b17268c543458586da0d94440457186da0d943f345058a7a0e9c52e449f84b22ed216dc8fd063d0b6616d82d8886f003418042d58ef62182134c46b0b09034e0978131004a034a034c2d500d2045455c415985f2265a086c4a1073501a61348b0d02b2043403481cf174e02ec21b88cb10fe23343d188c90c26127c201833f152510de39a8ba717521c2c1b382e5086d12be14589cc886f073c05d8437093f149c46f873284d3056439281590e6a05645d3870b021a05642578ba7107e01a40e782e501761cdc13484378ef20d3e19f85b484d314142938bad0df905660ac8b0d021a01a40e78ba7017609a4395837d0f0a227444b8603080610bc1a0898884d32c3413487090f46073c19d872d1632150c0c288df0e5109a6586825b04d10aae17c824484d30df43c281330e2627bc14582ad059e26cc3874159821a01a45d381590e561e143884159974e20fc08680690efa09a4396842d0e12056416986fa82b30cec1558b25039e1d7c2b887170e5205643c84269974e043403487850fc504363a5872f0e722e9c24f826900d21c540e780bb155e2c3412d8ba706fa10dc4f7842d05160d3c15682b1059e14fc22483fd17560f64086856186960a1221bc37d06ca241c3148b5d067a15a421b85110ac1127e5d3849f108e0a3440c449f80d2162c1be81cf01760d944f7842d051a))) (q (q (ReplayFast.packedGroup 6 0xbf44cb48d3868e0ca22b5c3fb07ee10a42b540038012000c0c048cd85a61122282c4170a0922ce58e88d290eb037c0ea81fe83eb0f7423181f49033099c18b4809932a14d234ac1cd03e2280c0ba80e3001d040e0158023020519a600780af0945197e0e68aa28c3f002c00380cc8c33186405280a70cd1186634a80a30fe1184605280a70cbd0cce1998611067e0d0443a46018c321802308c33311660ccc19e887c8bf71dec46645f58bea187c303832f0c2117e60ea88088beb17d440c85fe8beb0cec2fd45f18be217d419d85f89493117423281fe93e310545e849db88ba27c2147c2eb051d19fe19884b2898b08943e444b385c609241b98308855b05d406581f484d709ac1ba8371111d02065ec867f111d016615682b101020162256c72b0931087e231845b03f905b60fd8ac5043e120c3d94151890207fa020c151002601040b684c50959057e0af81908347020c2594087810e06f44ed407982c6068a018c0790061291601c808300e5290611f8a48808301e4020487b90f61d3251dc59d0b460cec2d34a3183e226f4514c02b019d28863bb8a0284df08dc1374a1d805a035250ac1bf127606c24fbc36d06e218ca05dc10b017527d612d83e087430b4c1d049f385c60cc4185468f84be1dfa0a1c00b05fa0d8c0a1835c84d71a5c1b686ac83bb0dc41b6868e822f045c0ce81dc822f003c08b8bc680ff09ac56f405b836201fc02d49ed883a2c124f1c61f05a617e24efcb950e61007e00f81068b17105c2c5460191120d04300461986760cfc30c49cd8d2e029c33549c786760cfc30e49678856259c53f49c59446184a4dcca0f15a526d613283108f0b1e14007409b85e2075408b809a9367120c070832880bb0df4254401f803e01724d6c02d0621103e216840e8f230a54122460b88ba182a280c37d130e14043c8849893470da43a0874d07fe1d1a1b4c3690e7e100c39d4369880210143a242c78046267a14cc2c705310b6e175836905b5050e0a181189343008c1ec8182933705144cd47b3812a1eca4ccc17f104e26560e6802b03e510c6556893b07bd0afe15f82b907350136224804d09950e0621883810931264e070810486f70dec50a499183a2003c05781f293170b8c198897595ca0c2a4b9c1cd13f125c6235855b089e160a18ac0c306920c524b4c0c91379067e216819f140d259e152844892c326141884187830e07f2275c49b09d629524afc2270a25111628685630736111424c450588d6141201dc03b178e02540074927894e1d2447ec41f0e01129e20a84190e0500c601884a6873f0b4c1cf42ed86de144a044c08905da0c7a01ec03d007607ea47bc36f1595239e08589e291c30df440348db8692236a46fc4f5152d237654f83de91b7097c51148d984be29d2251c9bd030506260a884a30311234623c8a308e2f015c15844cb882e132a34fc4170e2d1a2e34f868a9197105c54348c988de2c7a25bc00d14ad00ce01984b6915f11ac53848ad88d6144a455c1c7038a01ca2ebc4030bad21be4558909083e21ba455c415083221c22afc55f14d122160d881c5034516be2d782070da921fe1668b27071521ce036806f087d215e07183f890a3038c10047858eee1e1203ec0dd0401017603e805c8fb31f645bf484781c6280a410c46308b607fa28bc4730a2d207e09c804e90370bc417a811e902b0edc0b883da901f04d4098808f149920260ec811e8e572e0c39588ce8407080c00747d589061f523c4c17b0f1105f60be815515451ff60e68a468fdf2f143d747e78fce223c1b788468fcf0db41b9885e8f771eec4af4497892e25ca1c8c7770f6d0b0e1618390892f25d424b89608f7b0de451447bb92ce125c4b447b785ee2a223d9c14101cd1536004854c847708ec00747698452088c3b447b188e6156a3cec46503e505663ce878502b11ea62378adc8a2f11ec28b479f93220d8a3cec1cd15110e3614a82ac85370e340fd420385fe044c14d820306c50a6e1ae835f0536044c035406980d22d9c442410f821e0d7a3c4c99703a21e223cbc4810eee119a3c4c0b303e51e162418aec83a702cc00741d183a2074c007477783ae1dda07fc0dd01fd1dde0ec800e8eeb04b4083472b86fe22aa301caf10c051ca606e81fa85f7120c17d81d908cd185e02b82ae8c1b03840fd460b88ca07f22aec46f0ab9180e43a838310fd178e39486130706182a2f0c10f06c5176e048809308cd175e20f855a8ad70ff44c4453784521eea28bc479117d141e0b586ce89970e9c206439789020fca15bc42d14a229a20cfc38515f904563bb8550817711ec1c182eb13be1262034c2e505d621f2014c1d5056e00a4034811511d602ec407819f1342081c30b419f856e2f0451f843d033d0ade014811500d20adc4438367153a231a18dc617067222b215bc1d50052045403482b7168622b215bc029022a01a454e88c711d6239c3d3841b08d20e0c1cb82290176203a08ac06900521cf40ea8b43147e10f408a8bc1033f2b1422e81e1033d073e19a831a822b00a403481cf022a16120e7cb43039e00a403482b7153a02ec51f843d0f0a228c5488ac50902042423484cb0a0e145c28983970a8622e458788b48a2f08a442887888a0f1fac29b881489971e74468851316c50c6e1a0860c856f2cf40f5c33510ed073e0ea802900d2) (ReplayFast.packedGroup 6 0x1cfc31c844700b9055e015848103aa2a4451f81ff011e055c583840b14ad111e0ea83690902111c4d38a0900562a4451f81ff011e055c5838ae585fe0d4a223c48509120dc40ea84690fea28f42db822b13f21c6c1bf8441888a1104289405d8e7e0da431c8ae50e621cf423486ed044e0dc42a8898712be12142448af9039a2024223842d088a017438d83790e4e1edc502840a95f31bb457884470e352bc63fa85b702ca0082223c371090a1224234844695df144c222444786fe11144af8441888e11045924aed83ba0dd43524ae5882a1cf2571ca2116e92b4e04780ce955311644984aa1885a0b2a546c225115d26e621689b894fb1454290869e94df0bac3c2453b9032003a11bca6f079d00be017853a807b00f411b4a57807a2b8a17fc03d05fd09fe01e827e94a300f457249c1807a2702520c03d1519179e01e85e688bf00f422f4103807a040a311c03d0c450e2601e8388932b00f44ca4669807a19a234ac03d0d29288601e8a50881700f42054a11807a295a1a9c03d06a5279e01e8a40810f00f40434997807a288208bc03d022d1e5e01e8796930b00f44f34961807a2582455c03d1155080e01e8202847700f411d4391807a0e423c4c03d0f11056601e815883a300f40e84777807a1dda16cc03d05b121b601e886c904b00f453e44b7807a12da3adc03d104901d601e80748a3b00f44cb4073807a01ca007c03d001d116601e8984878b1ecc0ff43c1849210021dfc3c1077e0f1422c445186e609243ad844f08a2147455449ef93222b4a4efc057036126e6252841d089510de004843689431284165423d833a015c4d0823d04820ac24d0c03d178524c612a831083a700f406281d2872f06341cb47f58e82081c36e479d85c627aa3c3c37f11ed1e16113811486a30db41be83508eb7108c4dc45f586ea17d21e0c3c11279198e064879d062d0ec620a842b08910ebe1d783b08beb0cc454b456985e2284225acb7b0eb608b433143f98ca608ac3b043f1844a089c32a43ed84ca2a82152c2a508910cce1db815507b50af62b4879306621e1a153c9df0db5012e3fa82a7100501260258049126108de241832907f2119413f4037846e00da13fc7d50f0907be19985f481f723ac48088ff13de235a01cc15500722aaa01bc037057a12d201cc0fb07da131c011803907e103ee07d81ef07da09fc1628ba081f705540f783ed1342131c07d89bc8947120457543ed82aa2aac25181550046101c0c183ed15d707340ff4ae388ce0bfe17f8ae295cb11fc17c8b1095c70bf400744a382aa008c20384c701ea128a56fc33b0e2526860118183076626823fec2410ff92b2e51f811e83df131c0aa8aab0072008c0f782530eee120456f81fe87df0cc419d871883df00e4011827707e20fbc24081550306128c0f78aca87e312040aa81b507e2060c1dc838895bf0554011803901ea2b7a0a6c15502992b7e25180dd14f9019e07a808d00ce039a56ec56315f523ce11382230cd50dde1b783770c6d1ed6474837f11711aae47788f28d0b1aac342837110b9103620381b4854f0e0c3fb42a5854e0a9420646438446190a193c2f7064d179659a837506e61a1a275c7b50f7e13ac3dc45a58c32169405485e48ecf08b43b34ad785e20bfc0674acd849e0e32565c46703e6024c520486190c21ed420d88fe936b26d423089fa95930d245134abb869228922c5c46b0b150296052854281230b4c2264021868e03840808021012227e255cc33b15352ad644e841910892736005800701a9008607081011326008406a45e7902a2cba052c4f51535028e2f389cd014a028c3f945e78c0e169c05485e68d570dbc1bb86aa955b10bc1654a9f86da1982549c843082a211222fc46303b22cba03cc45f08ca01e23e2cad7044608ac33c41c18456089c3e2416388c6117c232816313c207041f946718ce2198433882270f912a3605880c1001d2646211899088ff11fc4694a8988f62d3a0a1c2950285103e20a840e8107020c02249d383562c020a0c14113a5175e23a85d688b311b422c46158ee61852543c1d71711270601589c0819b0334068802d144529fe22e8aba8c47031c05a840a84f709ec13b83ce88030e9420083310c4526e61b78249067626e2538c0bd13ff0d244ff43a186de0e82537c2cf08990ec61d283b1049929b60c8893b076e0f6a311c623152d29ae1708ae31491298617881e0919b06fc10d42cb883e23320e1c3b3152a0fc40e182ca82cf06340b349eb88da27aa1d1c3a30791104e128831087c70f8c245411586d6042c08a435185ca2984209835093230dcc5ac490588fe0bbc192462396260f2215bc415056d13461e584d103d910d63118907086a2422311c42d085e241225dc42f0c450e264c880bf137904ee09d81390abd043e1c4810e83db072c11181ec86f70dc45cf4129825212ec1bd4a65824e0e720acc1cd02b1273e0ea89f882fb0cec361410381c2273c081877702f90e561ca8afa899f10940b58385099a2e3c1e5445788de0db419e80a708ae11bc1b680a7099d115e22b89ea94bb087c1f94559832a1562165c2cb087d296e11682270ee128662368a1894b3001400480ce94af0314059840a94a710b434f49f1832a27c2528c093162d0d4e0e687fd06a512f611384bd0251280e047811a804b0094599499585fe)) (q (ReplayFast.packedGroup 6 0xff41a4828485bf01741fe81b50076097c1ee846106220c5c34783490409018603680610391081622d846303fe0234073806d1009070e2dc84030b7900ee102884700ba00ec0b981c305be0cce41281fb011a26f216fc3fd0ac20a6e0e684830402038c28e42058076017442389ad04a60e220b6c3fd1459036e41584030aed01be23984030e661c7452e84408077036c42381c300ba0ff4037816d007620540bc8253141100ee0ea805d07fa05b440a817907b20ccc01d820482db15340ea816d053601b42aa406f836a260c06d884700ba26b4123826304a6096c1ea8777094e0b7c2418847038601741fe806f10a2179a16fc5af05be2974201882b8dc6081c2de42df91be11a42ab893d09f20b8c4d384030e3901be2a681fd0536120c030806f05be20aa52ec6df04461bba4c1c9830e9129661fe8179145b1fd41ec40db908e070c02e83fd135a098c129825b07aa1ddc55180db06562054504c03b03f5036e0da80e900ba0ff406d87290bcd036e239877d090a281420187330e1e036c38e4a058e6e1c4c06d872093d3018c14149ad838601741fe821f07b1269e39b86e30b7a1c4c53187209307100c3a14847838601741fe821f07b5070e0da893b03850cce00580071059070e4c1805d07fa070c141833304c6094c3bb83fd104a211c41549839306239602e83fd07c1070e0da805d0386096c0318191076e0554472498380ba098c3fa88e587fa0f6c02e41c3836a01741fe81c3036a24ea46fc89108061ccc1b6870e91231cdc1b6871287e7260c36641c393ea0f741db819100c7018c03882de836b01741fe8481076622440da825f07ba070c1f9805d112206d41fe825f05050a1e10386d28387097c1fe88e506920a220dac05d07fa237c13189a7038606d44ea41c380ba22440e189a706960ff414349a780ba0ff42408a95031a120402e83b311be098c129800f0bb6151e06e827487e7008c4ea80390a8e0fca46fc05d11be23961fe83b307ba120439648df87fa224414141c3876612041fe8a95031a0c7441281c314090c7618e83dc836b151c0da489180ba12041fe81b5152a0b140c7843e905b0ff4412898507b112a6254836d06de1bda254c4a90e1520ae1a582869043038c0ff434f86760d3a402c3b70322087a3fac82101ba26123bcc82b066a20b207fc0ad01fd1cb601c8a948e4f2ca4346451d8a3a0ed40ac438982e60e22307c419051a2cfa301c039050912261a48a130912288a2dbc33b0e1d16c60068007030116163d981fa8af322d44728a33112115de36f82070b7115962c2873089db2ddc463410f85ee043a242c4850452088c36044e3839a14d44cc81fc896f178c103804a89530db41b986fc890b1b4411286be87df0184032838e878b0d0419a85b0863f1fd42db431d80720a0a137c8df0ac5036e1b6837f08d215442ab89d71496261c27d84f902722a244f982e3152e022418e831f01b613b413743bf87de0efa0f5c1eb110d0efe38383350e150da606f81fa864b180c25442db800e12da133c0cb0e4d09560ab831306220954520415785e611645208267063104a61dd8128829711843118312825311841dc8a41062504764d6831281630dd454f405d934602c4241805d080a11a439b86ff0b7a0d0408e871305de130c1a183690d0a1c0c192863d08460de410389c9147a143429a89bd12be055c379411d80ba101405886ff0b7a0c0c08e8207147a073429a89bd1462296400586950005047602e840501621bfc2de8207147a12144de40d983aa0f14548408f811e0472058c9a30902017420282db024202c430787370e4216f40a48207147a073429a8809137a02740ab86f302521cb40ff8ad7011a12dc4e040b185b60174202872100ba101439b80d90e260d24090848108d20dfc0588a1302961bcc118c1d516122a42058c3fd018202c42058447018202c41a484590826003a0a5c3491592284c381872d084629ba06cc33508ee0dc402e84050af215dc0748121090211a417180d9147a073429a89bd0ef202740ab82090a1e15941bf8a2d15121bcc26a839d036e08c415f814b09c50366171837101520c2c27984fb077e1bcc0ea81ff01b22bd216dc48100ba101439b863d0e420b6c2de88050e26081c4b48a3c900b0cd423b836d05c6081c51e81cd137a1de404e850f06fe0c2c1ce84f301da29da16dc33508ee01742028469138628f41bf88050e2602f4530849f069204bc080872d0e06042406c82da900b0db417183bf0de607545488a9d03fe04243c1872c877f088c0e583be8c3b11943bb826113d1183e30788b106721872307c341066a183a393c0b7001d06f60c781bc8913094452041bd890206f452e407d83b201f202ec05d0e6112160e683fd018a28445718447831a1e3202ec05d0e7d0da624083fd053f0bbc1a1877f0a36299c58a826104a2188c0728391053d017602e8447039a270c1b485b7068226f44b4809d142211cc386836d09121c6c3db872706fa121455c448986da0dfc52f848589ea1112223c447147a081c2db444780ba12141b486ed147a111c111848908e6110438d86ff81c2292423f448986de0db437f849f0e1911061bf84690881121602e81d515222a7408483690e4e12041b28489090a1fd40ff85b701b203841be88050e35111e19d83350e1a059438d405d8e62) (ReplayFast.packedGroup 6 0x11a4299469988421074364462b8c560dc436344238e6218e43a7871a88031c4439e87010e861c7c12484230801167e37986eb0de21bbc21586e68673167c1a0833887831c4c39083c10e890ab615681f102de07422f5c341066a17aa19cc3390d3116262c4888a8cb7230c47a832f113d172632d8341066a172232dc5cd06721e4a1e2c3c50e320ce42da463586ca18d2304c36506de1bea2fec3bf0e721c8c19787148beb18242fe85f50b41128632d869a874312841d0475f90ba214c4c0884a8e9f0dc430245e18e9e1d7a1b1cacf082e2b52096c2ff052a0d8c1ae85e1025a0b0c15744bd86d612f23b7c8bb112a28cc475459b8b3621c23b5c8bf11360cbc4784767866e2722265c23f1549032e0658aa904cd12ce245854309ea0e1442c8a35117a219c2598896843b161410e4187830e2342257c47708ea22d21d8c3b1095e153a224c449059e132a198c77906620cec41a475f91d210843d3475d84a2099a314c627085a18a23a7c425083a1eb2355c0cb12c11a163a4836d0d5623bc342474991322bda393c7270e922402141c2c505051d2620e842310e1101620284508b3b0db42ce4727883e107443246df91e20dfc45f458388d6160a360c8f506fe230a10dc1a104351ac60a1800e895b145c2564685885e23b2323c99b0501180e21a897a8537116414d435f8f3e0d7a1fbc23f0c060fda2cdc24911410fc611682250b3507de0fb816f02ea110218dc3f114b619ea166c6470ab501ce166807283931a1418d855a80cb01c403281c88b77105c20a873e86ab0d542dd420587660812323c65110b214721aac5b50b5a16f456085b283a307441aa414f8d8a262c361407780ee053a08ac2270229033e0058007019d17ee32385388b87089c2e144e5886a10ec4be4463835213921c1c77b07050ee623183b907760d521c1c8b1070617ea086c10d089907ce0f881f300562672265c385030a232c3c084ca8d4f1ac408588d48d4b18dc1b587248d43291c20587968ceb052c5bc460588ee0cd42ad454d8cea0db41ba86a886e718141b9836d10b50c361e484530619026604c854c804b0094144469b918e0dac35241db83b629020bbc177143607c4129826303a1076e0ed819d04351a4e41283de8d1b0dc41ba85fe8cc70dac309459f8b460cd42cf45538e7a10743a44257859e0322017c02f0cc6095c33b404d885a0132063c0c7016a2612064c3cf0476185a017c553019200bc331461988ea08e2302c84306de222a136c26d0d5d16962d286190c0910ae21582ca88a30cec22844cf8452133a195c22506550e5e1dd8396809b107402646698cd2060a0c4c03503111a260e68a30837706ec536419f883a067a33bc78903ed19be393833b066a1a22323c647044e1d9a323c66f044a191a328c651045a089433b46518eda089c32846798d2627cc34d426d80461a0c4f78692805b08fc016826c8ceb222c1b886928cb70d941b886a08caf2d94441888a894f1fc41118830862b0c5425346538446081c2e1403b805200ea327c49311c1190622c81e0807700ec3e882250ec10c6e18d8679044a194a18dc227045a1dba0e7c1cf06350bae1dc824f05fa1e4208ac2eb070604522dcc34312090f761ee8641044a195a08bc2b300aa045a0d3c1a70db516de2db836d06ea1a9a2dbc88906e21a422b0c0a913e510fe20a88fc8833212c20c88c0811b041c0468104858b0b1421f441384c200ac18c431386920c4c1a48413148113b645184ec8ab30cec19a887883d72cf40f545558aaa193c113876a8aab08b41128674871308ac114862a86c30d841c4454d81ae07ca28ec3150dd9129e317822d0d8107de0f881f7018a0742220c1d103a607ca1bbc3770dfa0dc4318441183e207cc0018a2888070cfc34643f9906a0ce42f643dd845a089c3a743d58692288a0eec1dd15da221a199c33313ee1c2a1c4c62b04561afa1b0c229045a18b21aac26703e50cce1ba836d0c6d0cae11682290cad0c5611382250c550b7e3af8b6b06ce1e6a163c60315290a6e2ed80ce812f025c0ff42039526107c55a4027804e00ac09a40b18162196c1b887e883eb118c0ff40f581ea240c20c886883871edc1db8202836b06542ac8361082105b63ae8225045a1f34014866481eb105420f886681b708a4111822b0ed600a43274095812a22341b78844812b0db41aa4085938e22341a0860480bb1f84370828d101500ee114822307f200a43b7402380ba008c12f808503ea05ec0b98459062a131c01d40858076036c01c802300ba147401c825f069229644ed82c713fe01be07a8a7e80470f74037805d0076008c01c8173053602544ea834b010a0ccc5a0409580de26f41ee803b007203d40fd406f836a0e240378207038501be0da83fd00ba00ec1ee802302da094c3bb89f907aa096c07480391306129c0378a91065607ec04a85e680df11cc1c482df11be01bc3798223140905b601d83dd004605b402e43dd8a6a036e0da88e500ba098c1fe80db0fea0f6a1c4c6df08061b8a01dc1b500ba0ff401d832d05be097c14242df85be100c2db873285bf2b7c39b41f587fa0f740fa83b5076e099a01dc2df00ba0ff40da803b04be0e2434783ed0882147602e825f0d1e147430583168a3b06d402e83fd040a0f62220c3fd02aa27a40c843ed87b208141f6438984be)))) (q (q (q (ReplayFast.packedGroup 6 0x129422442c98ae226ba157c131055e0a4c0a0408790e6021c1648616857709cc13c83ce80a702e4029422f8f921f0c1a887c6842f003458d413f8446144a095c7f70fd219fc3ed40778aae142424a84dd097e144c2b1810b0f0a12f410b82bb025604fc1178076883311cc534855b0a9226e43e24405807e0c1c26744038806089c417440388d61534258889c87eb1a941b8863487db0fb41b2836b0c950fb63cd83710c9108b61f68765045a19b21f6c225044e19121eec17f01e902960528a68833f0bc4543848881eb00ec07a8535033e1b741158638833f03d401d8535063e218c01184230e62008c239823902ca1c3207ac0f50a6a067c369822b0c61067e011853501ea0f741f6822b03ca18f4169819f0c750fb629a83dd0c5a1b8c11386d1147e064c3708a5315b22a821eecaf30db50e8e3198227080903d61fa853506ee008c07a84190df903d61ee853506ee0fd407a802308a20fb410384690f6214e428986050a3214bc1d1840308362a840b2871e8837059439043a3865a008c22884810b5e0e8c1aa43ed80461ec4302834107da16aa07ac3f506ee008c23487370a26154429785210e6a0e9c07a858a88331b4c10387b10b5a0cec19a86f702ca1be21f6c3ed0da90fd601d886287bb00ec1b9c86306ee008c1ee837300461814234851308e61ec411c83f5072a1c740b2870e872b158c297839517490fd6011872102ca18621b9c7b106820dca1eec3770e660f7439b43ed82ca1b5a1eec42f0a650f6e0b5897082bf057c3e543c190c60f021d1ca131446033412383a30bb50eee3b484c4867f09944b041678776059a179c2f312610c8e13283ec836b106c0da430986ce201a163c41f14e50a9620382c6842b09dc396420383ae117a0fcc87f07ea1184311814b04e60c5a0e1c65912be1f020b6c22b044618ba0afc22b044619ca097c71f13161c42089c7350e02114438840f5885a0a9206dc349003d031e3d385cf0c9a0cdc3ca40658dba08a4364403b95b600ec032825f0ef5025623080c7062d00ee0328113007614d401184690952025430081ef010a10bc2d7843f0c860cfc19d844b01b617c42f686130c36085429740958952044c29a802314d2150c2a484f5094a190c123809501ea11cc2ad8203061e2a5c0f386e1056e1ffa04ac095004614d401d864304a6098c1238a690a8613d425481c5090616bc18482e10eee057c0fe411380761a0a039c32300e5025601d80650a6a008c3be80290952025424285bc81b7098c1298777038502563be846914d2036c25c403b87b60efc01d80650c8605b41ed84730046122c2a1854909ea12940118065012a11cc29a824704c6094c3bb80f50ab6080c1878309013a0b8409a812f04ea06ac0a080dd01be044c3bc8bbd03f2119a101c7490896129a07ac491040603d454b84190bae1054424416d947e2a440ce81bf022205b410f83dd0bcd00ee032853500460f6c23983bf0efa025401d855a880700841df406580ca097c1f2864287bb0f741ef406595b6019434984030cfa14d401180850d0612ec2de82270ddd1a4e03283bf07b718344e58aaa80cb2b6c0328535004629a42a484a5124e1ca41ed874f0d07075451f81bf158a120c10e43db8dc208ac35c86a90d6a2ab434141a187be09dc1ed406595b6019433e853500461a4c0d081c5100a1e2a349ca3f037e087c3c5406595b619f429a802308d20194239848b0a86249c3c4851283431df43b64065947e06fc1b4821f03f60374032819d0d2501960dc80650342291400280d5020d1e4657486e08bef0f7c555821e8b7b16bc19f837386e616f225dc203067e16f420a841f0bed0dce299837309751e2e1ef827307b51e26333874f856e1f121b9c42d0a65007e05e801f176100ee014803b056e11cc37082290e9d025604a82b706e5036e3ef80da8f0307545a3843d08b62a2a21ec1d5147e10f410e476d86561ec2321c3df07c20f76218821e86570f74195822b0c851ca633e87b082cf075c0b340db8052036c01d4145828a2ac21a7c34f0b5d1846394882485ff28fc54881bf160e07ea089c263104a0bfc089835e8beb16bc534854309ea2a9c18786110be91c2624287b085db121417686d288571b6c36a8485047105b613182531341036e0b6822304521da406d876d08561d920b6c6e1098a1c24215816c8ef70f7c06388dc8ef30edc4c2805111091d3e3c587ab0eda088c11c473d84be0f92384c751044a1f02262c4c50eb11c0e01187b08cbb09dc1398107011a28720e0c1c10cb9198638186608b33166411582290b2d16662e0822d0b311c0e116822b0eb10f96203898c83871edc1da81c2866f0cdc1f241d3816607340b781d313ce1ff438b46fb831a07f2379c067050916ee363836d0d850f8e23b83e28aa716ec2a9453f85b20aca012c53f004917262e487ee8de327942654345868a2802376c3c50b7e1c8c19b8738851b219446b828d11fd02fe05780bf001d1ba653e8a068d8b1b144f986c28dcf20ec419832f106d101637986e90dda1bac20286e68ddf008c2cf86e90dde1bac298833b0a8a2c3a10ac503030a144c10a88408c1318243f143c18e7e0f043814215842a263a201ca3b0682100a319c6390c6e18cc22886308c331d1439b86190e251a6e38482390e4917ae511875d14250fe62f583f88a67) (ReplayFast.packedGroup 6 0xef4043808d098603d2046c023079a27f41968082810f005c0494083856e1e42028c481053d0116415834f011900b600b8023105615dc23a802d069e122c2a484a5085e27b2016c0170aee0e944158023085e27b42978531070a151455e8a69048e1dfc1e24017808a1bfc0438083008a01441df80270242120407481a5004600b44ef80571416005c07b81ff03aa058a00bc9411296247c00b881f12c500b61de802700a2120409581d5147e07fc4e98135005a03dc3794051976201440d581670c81021e02286ff077a011404180c1004e06f41df811700a6060c0438396822f1144060c1af1761020e02286ff008a030408b808301e9045e0608045035a0e8a060c045004e0d2408b80f515920bcc0608a4102360e5c0b381990589045e0228027077a0d2408b404580f2011401183bd077e055409484730916150c1c281c502ba1d141d2817513be015c0df83690a7e091c2a983c882eb0ef425483c082bb008c2398045077e122c2a484a5083a1134167815d13be015c5058053046e185c09881bf015a08ec1b4819d11560a4c08f415d877a12a41df8023056e1002094c045077e008c19984730916150c27a812902af18f437187210ac21c4a094c02308e60efc2458549094a10744f6842f08e60efc245854b0a22150c2a2812882ab01141df8023077a05a4239848b10b2150c1c28553029728d43a1404582ca009c0a5804501ea05365d88bb5017a07845308275137606ac17a80df159501160e383491592058412c8285008a29220a5c027077a05a4239814b035206bc51f8bb106e619c40b684b9066a07020a5c34904b20954142815500dd04a627a846b0b6e14e425884ba823709642538289031a01ba08bc129042e104c223866880df0c44037831880fb01f4007405d868617ac17781cd03e200ac3ae8a8107de00f44ea8646804f0ef4204805d004e045c035c53502de05d44de8a2100d6033c0598352819f14d40b789bd019e1a52035c48106860bbc2dc80b70bd60ca41f780e5133627541c7828104a201aa08bc05d022e0d3c4158023011b29a40468548822f045c1de8409004e130c07a877f04a209841a182ef02961e5a08bc05d004e0ef4011816908e6045c1a788590f21045e10b84090902130c1a182ef0b720ca4072851b079a00ac311877f0c3a060c3db8271053206341c789d903f1009e013853500ba024e01183c514d21524415808d93721e4202ac3cf0f21009e02e83bd0812120401381cd02ea05bc4de8055011a07f41f4846705c2074c059809d00462b940f78a690a9614442a184f5107e0c2c224408d839a12040f986891692024c1f4846680ab009c02e83bd081205bc4de8969039a0b6c133402782d201741de84090902008c55f8473078a29a42a1838509ea009c2d78a4d1322015406c8a0b097d01562d783bd10c612a437e82390796114c18581e70da5009e1de84090902017410b802700aa0f34015861d0df6060a02ac259078a289c2b4831704f212dc23084650ad60acc02a814c804f0ef42048481042e023430e81fd031a009c0c1408d82d201741de84090902008c1e2886308e621641bb897101b2199a02ec05d00f30d1c0708a491365017608d8535077a046c02e807908121204041805713be0aec13d81b900a6041404680df0a7e0b6445582af047a093c43640838902020c0ea8875147e2a440cd819d03fe0b6406e8b07159a003c12e811681070ccc1df8023077a154c20c87b080f31024240834915920bcc12c816108ca055c0ed816702ba06645a4807900ce134202ec11b01ea080409583bd023603d44e18409040212a401183bf10c604840748481034a28fc54881d5153a2b140c9811103fe0e2c1f583e913a61bc423381350602090404180f7002229a43d887bb092e150c0f283c300ba061420786e08023246c008891082570ef407a89c30952008c1df886308d60d6c2628a690f62150c2a0847305d613d44c38991141e04ac3e087d707861274171820f098113160f287b086b70ef425483bf10c625c4239835b10b2079c370435b877a218c1df8a690a860e141e5845309ea0c2c175c3bf14d2152c288844884030d24262411b877a1024100835b00eb26f4057809d1456270c0b48481004601d4175868b0236100c21bc417083a23044c5889c88071a2c198847314d221642a1838509ea0f2c33c84530616100a1adc201077a10242408abf042e13740d680571416014c09889c1030610dc1ad861704e20ac20d6c3bd157e05a42408023156e12fc51f81d5158a21d40cd81ad029a0b6457044bf86660efc1de8553097d137610b840909020d2456481611482119437d44d185b20a02100c201077e11460b4802308e6044e42c811286630cc4337822704d211421d1c16900460e8c231c463147d0e8e1de88630cfa0efc1d18970898b2ec45da82770eea26ea08dca9110ea046a100c3bd081228ac10b83490902104c0c187770df501e603680df00f2080225fc97108331064333414385e2050c5438a410a7502c605882070d1a16742d144b183ca12c225dc8110ff61fb4332837f14ca28ca25cc02310b21b82258c4f5070a28d41e588ad08a608ac0f3830b0d21129e22c8312892b0e9c268445f96a615c43f444518ab21622224c70b0e261c1c3c386f6883714e45c88582879f29a421685430a92)) (q (ReplayFast.packedGroup 6 0x16c45598a3f0302056c0138487137a0274235802f005a00fc1a080f3078a18dc37584bd07221c9201fc32d004611ac03a8583134a00fc2298455048e168c2b6856f0bda01dc4e2407587e2170c2cb403f865a008c2358583134a114c1238a230efe0ce43b983f90bc61e12016c025002e00bc00f8027078a130c1bb4027804a14d41de8017133205a40e6802308e629a442c8543070a28d40fe84810e85009600b801f004a10940604025804a007c1a78025003e005c011802701620232013c0270db60094013802d08be007c00b8023007e29a43d885430a9613d42888075044a026c0ea86d90c9e16ba03ac75300ea1d5a04dc7c30f8e01d652180ef142d00fe01185d90bba00fc53482e506fa01d201fc5c10baa08943d8402d953a009c0128017004611cc2154027804a007c00b8023040e00b401f80270b8e172c3d881e7014900fe16f816b08e6216432b402d804a007c00b8023153a00b401386530f6100b61038017005a171c1b685cc805b081c011802d0bfe29a42a18385080900b61b685ae804b007c00b802d007e00942ef83bd09860f72012c03f005a009400f8017040e166404d80c1065a008c0b58045017a091c04e8a010789026e06686630c6d00fe0168025003e005c011803f16fa023202ac6610f6100fe103859900aa00fc1f687b080ab18dc309836b0f6100fe013836506e21682016c025003e005c016832d01361724177831100aa091c00f80170046081c2e585cd06ca1e0401f409b805a0cb4012801f002e008c07a8207045205ac2d985b5078a0d9404d89fc81eb0cb401185df05de0c4412384c30fb21e04370858b044a0eec1a085d4819b0d942f984c30c2900b6012801f002e008c0608029005a1b6436d83650e1100b610382290f6216cc1b285b4804b0bc400f8025065a284c08e83c5005a187c0668857072100b600b801f018200941968a13013a288c1238023153a289401640c18d7e081c2d4402d805a16ac1a086da80ab17041a08758807f081c329858b0ba100b6103816b007e011428f84d303da17b41b785e8804b0bc400f8017004629a42a180250f020cac3d8862b005a1b6c1b8862c804b008c00f8a690a860bc400b8a9d00aa03040128708818300b40604055803e008c02a882a818311ac04cc2ed0db5009601282070eb20dbc3a840258b9a0dbc2e2401f802e0ef400f85351332197c4de809d1456008c04c8025082e109415e884f014a1e82012c01f002e0ef429a89990cbe28ac04c8809156628fc4e1868b02d2008c19881690046009204cc01f1386005c1de853513320da44048ab3147e026432f860b06bd00961de847310b21534166401f803e005c035401f803e00941998017004603d41df89cf0656069c06081e904d22694182871081eb007c0128333002e008c0464025802e01ac1de801702ca007c0bf80f5004a0cb412a8ac902c20964524860b01be019c0c584d08137027405e4025802e007c011802507ea02361b087b0804b008c5348543003e005c1de817f01ea0bc40128389005a18ac3d84025804629a42a18185011a28fc04d8193004a1b84568869e811b008c19587b115762dba00fc017003e01ae212841d0d99007e00b802300d60cb4243801f077e03844e78101013a023404980c1034d036e070847f14a2063453f40c1877a121405e82a702d605f205ec46b0835024e249869b06ca0d9c385408d865a03844c98483021e0c9c1c381a30c19021617b88d2803f02f4513801e80d7005c011808d08e629a42a1838509ea140c04980c10f62021403587570ea60d443ac406b8046005c5348543070a13d423980c10f6202142818225045e273c03540858452021436140c185be117c2498385007e133c34d830717ad024e0118017153a1c2454e802308e6023400b842b004629a42a1838508e6005c2dd816b007e133c42c83070e21023600b8087893e036a042c1e503ce2a0a03ac1d50fc901ae1c5802314d2150c28184f508e603a40138a8d0412012c26a89890abe137c0db8233026e04ec09e82c9125e08bc40187e90bf20c22022c4250a6d00b61c284cf16e600fa013c42504520f6a012c2f1028600945968a87148100961788143103207543504017802e00b429a816f137a00ac0e68027004a011403580b30882032402b824f05ba0ac44ea8243050a1f541a5406b802e00b402280cf005a011400b81cd03e6009c29a8169137a02740118151069607bc21d847312fa2164342812e808b009400b802d0a6a05bc0b489bd0056073401183bd12d2074426182db0aa60112012c017004e00b429a816f02d226f401581cd00460ef403a8473004a02cc2208863010e120c03581130c02061c042408782d2008c0f7834b0966020e240840b07ed00960118017005a01d423980270a6a05a44de802b077a1a2456989e510c6033c33e83bd03de0d2c42c826d0ab600944998125123d01d600b802d0a6a05bc0b489bd0056073401183bd12d2074402e82db10c6011623983c510b2122c2a18385029500b600b89bd015e030c4e1853502de05a4015809d12e606a451f804500ea1ac449d8369005901164e18023077a19f4431833108062b9423984b2805b0274011868b086e02740118a031522100a00bc017004601140418087004e01440164083802e02341a7882b0046020a046c0171056) (ReplayFast.packedGroup 6 0x44b481ef069614d40b48809002e0ef40628ab3090228fc204804f12b2089410884ea813725a40f7834b137a202429a80810fce026c0b7812d03ed026e062848100bb10242724037937a25a404e853502d2160c134845313d6227a00cc001039a0ef400c89a3090200dc0f98aea806f0ef44d18481137a20240e680b703fa063422c83528033000400b83bd003201741b1803680bb00044de880900322b4c54881cd077a104400b80cf00a307bc02782270d5a169c34b80510d39013e0f7883b0bde20cc0288836806f0ef40e68411137a09ac04e853502d222b42c1850d08a6033c13581ef13d6181c4478697066e21f200cc001137a202429a8017016e00640b7805d01620114026803716e21ac45c04045802e18fc11386f4806f14d40b789bd00ba05a413488ad0a1a03ca013c5bf0e7218fc19b87228033000429a81691012073400b83bd104e2acc4308a3f063602d44568583134a14341d282470efe07f4240862511e21adc19b88be8003011400c800107fa00dc1de802703aa273c5488a3f153a04444e989a3176204d424080b903fe102c07b806709960a12013c001006e0ef401380370032005c00086f50446013c23587390e461d3409285fd08f60dfc20e8aee809f078404f89ba803300dc00b83bd0032273c51f8091009e06741b184890179013e00c8001077a2d1c24089a28033000401b83bd0032009e37f89a28033005c0008037077a0d8c4d18019033e02f200cc46b0c7e1bd4391874b0e5e105c08a4001802e1b9400080270242069401b80e9002e0ef40a6809b03aa273c5488a3f153a04441c5819d06c6020439581a9035604d405c89a1003207943a680c90e7100664a3894f127224742048139009e120400c823f129103262358a1f059e0b4c06487048137005c02680370002009c0a68017024a00dc0008027029a005c3a6801708d61c5437a8223027e026c2978247049208dc382409f86ae206a013c017009a009c00b8037013e273c04880bd84d618fc07687150bfa1c8c054879c813f005c01380370c7e005c135846b00ee14e427b87390e2a02a451980210e45009e00b8037009a027c01340b58e720dc431f404d883a1d32013c017009a009c11580770d7a28fc0c980eb0d75009e2358269115a02f42c189a50a5e02742298247141a1aec013809185fe12041184027868a283439580b5068a283439585570a12045c0488ac9004d045e41d8785119d0136074801708d607943a6820d0c7e14f426b852309de013437a8a3f0326294c3a5404d88d6155c284853d0a46144c2978117069a1d2c026858a822f1ce4397816511ce1c8a000c001008b005c3724001808a00dc00b811b02420004249806b0452045c0ea89cf15222a743d7878f09021e6408481ff0f4a2774197847b0f05000600b8507077a21840748001024b1ce41b68714800302f42c189a500360ea41d5820d0af615f438a84d70142000208dc045002e0494135811a824b21ac5c6411b8a0e0ef443080bd0c7e02a438a4045802e011437240e791522e02022c0170a0e0ef40bf8045168e1204204843b086a2542022c037010e005c035803701d2011205ac83d0d7a1e14471409f97022aec5b840458a0e0ef4430820d0af615f439c86cf0c7e135c1b88045017a160c00d809f07520eac0004037802e00dc372405186da0b8c23d837f01cd00de00b874d0b7e1ce401b8715067a049201bc0170e721d3420e85bf016a11ac1de8037023604ac1fe89a300a216e426181288257005c39c874d083a11ac261870506de0b4c50f411b802e08ac0f282230c7e046c37a86750e8d04a631f8b7106f21c140a4839e806f1bb401b40b5865a005c05a87150dca16fc3a68739024b0db409286f5147e064c3a583a7085a141420780ed0a4e1cbc27b8220824b10741b680a704462b1c50c8457078e26e43a540b5865a0d0c01b40a585ae274201bc01708d61b942df874d0e461ce420e803706fe11ec052863f01621bd411182c70e0a096402b82b105161d2c1d3842d150902c60ea80d9147e12040df821c814b08ac1bd4037802e1b3c114816b0e721d3420e87230afa16fc23583bd06fe0b1c3828259006e0d941b8872f0c7e0bc405885690f022a1c04e86f50e96268c24a403788f60dfc114841d08d6029445785291656275c05a82d1088a0b5c0a381b7006e0112076c22b044618fc54e86f481d710b437440e781ce03bc0768a791465039e171839d137e143c07584fc80db07f41cc81ff00da039a062c1cd0a6a26f4062882703f900c60d98030823b03940fd411b89220ffc51a842f070a14bc22541179522042400b822903ca1ebc32a87bf0f722a7452a842f0f4a140428a4113968e120c21e410f83b22142080c607111e052434b40f58e5624a2079c8f50c4e230c36087670d75033621d8602816b155c52584ff01da0c82012c7b3028a0092058ca0d05e22c8405a812d001d0296235841d1735026e23589a50a7207a428c84f70619023611481e70f721ebc3cc87bf085e28e203bc8f30fa608ac33d40758fe6088c419406b80d61d8c11287d280d708a41118770807f09bc544402d90261f3c3f94027909a217c414868711ce2152012c2f106bd007e0ea828e802f005c0358025077a005c00f8027005a07bc017c48309c500b600b801f004a202429a8169077a))) (q (q (ReplayFast.packedGroup 6 0x10c00e805500b201961a3806f020600ea02cc02301820d3c415842114d21ec4114809e80ab000439f870d06760192021c68f018900ce534854b0a22150427d89870e1a161c3fc847317460dfc4c582e3093a0afc4d889af01120f8c0db807b027600ca014c70d0e3615d42b9847317460dfc4c5855f136226bc05481b705722d5200fc029003a010c0358737003e01541df80cf0e662c34254405591b629c41fa401f803a01ac39b8059077e008c04c87590fee29a421087b100aa0eec00f88028133026436384210f61016600e806b008600a423488db00b229c43be8091010f1c643758725022a18da035c06b06de0db41b280430052007404383bf11221bdc0678b0d0e1d021e00e88db017901ae027801d00d60efc01480e90046021c04c8a690136027e11286d101421b540ea80aa813729a42a089870eaa1d4c2bf85810ec211dc5d1837f093a262c1c08433136226bc09380a4813308a40f3814e810f0efc381406b803a010c014802311b60164538806b01221df419580858c0a1c84088871c808700a4000873f0e62010c1b6811b010e1c32021c001003a1b24210802900860efc032c00100460192021c0010046021c25a84228053007441583c5004629a42a089870a92129423980ed0182000418f8421005208e42ad85af04be010c53a857680872e941c98afa8053030421083c5004629a42a089870a8603b4000831f08d208a4014857709022c3406c8098805314b436b401d803a1ce4014800106da1d043478714803b1ce4372802908de00745db809f01d2026c2a88987068e038424189930086036c04280b4813f1b3c11480bb0e2a00745db802901021d342df833d08ae029c50c8169048e0f943a381130e96027c37a40bb80521a3c04040b58e9a1d1c5cc872e803b2abc014808100de1b3c11484c30e2a11bc2a8850b130e155c27c8b0d0e9a16fc3a3857d067a115c5738a9908f210bc24d8169003a114c17382e9031227d41fe83e680df096c24180e1068e07d408183de80b30d24538825f136a2b2420984ab00b201bc1508280811b144c2b184ac810300043a04067869607bc06880a314660404491402980ce00a439c848d09260dc41b6808d016a09ac04087e7153a2c3407a40b591b6039a046c0010d66021c44a40678e722abc000874100ce2c34014806b0f521d3439186e50d9e17f4382837f04520b1a035c48104be0d24152873c80cf0004014874100d61b94046806680d7097c1ea8a71012201ac05a882310022074406866b0fa610bc05d40b584be0f54538809101e500a65578739025204940008741155e1ce4094802909022c3439e80c9172500a6000874104be1ce455781290e460dbc1b2874d016a1d1c37287050e5e00a404a852d13f615a437a856302d2027426681ec825304a409587a90aae13e439185bf0dca2b0c38a412b825200043a088d900cd04a621e806a80cf1d34391874700ce1b9208dc68109422aec0ee411188d2044208bc48b0a9212941d841118f62144c1ca405f895e044421084270f6a16442c788b911f20cd42af8989135e26c40db84390276017a088c4af08d2156c289860511720e5445a409f875a11e42178229084211bc0e589f1032a08642938523135204244db8567013e1ef424c40f5886a03d41b688a10f1e21f444d8833113e2a2429289f081eb10d455785130a7a158c291851705a22a2436f86c1118a1e644f8883681e72abc237855109b214f429185130ac610d428b8a89093212b43cc88c3106e0de40da40ed8db6081c2da40eb8146034407a405580aa1ec454e83ba81930bc406440cf804629a45278023091e10bc2254019852a0062064cb6d133d03160008165063d02f630483f50db2127c10385b28157193c36c40a1890a2a741b040658d3201943d8409f86de0d9404086a310aa139c1328095013a0f7c5bc816903da20e204dc06b0452273c2e9408d845202343c7406986fe01a2041c0a10156078c54b83af098101a61cd8a2f15f5019e2378b9a80bb22e421688b6809f0fcc21084150d950136236846f0fd5011603381fa806f07342338809053626f200cc2fd071a0b0c1ae4017890207f2000c001137a202429a801708d60ef400c89c3145602bc4b9804d006e0ff431f89a30902102c022816f15ca08c4397872b00d21e1437a4045901214d41de88270f1900de00b800103be0064074820b09ae13244de80af1386202429a80370902102c027816f15ca08c40228a2b0e560e2c0d28481138609ac29a8169137a11ac2c18269089e0eac16889d7085206dc1fd84a3032e278432d80f712ad013e240804e806f000400c89c3002e28ac13589bd013a14d40b4803708c6011201bc46b0b0614e422983a509ee226c3b5830a803300044de8809039a005c1de8019009a00dc1fe89a31422011c3c6818d04fd011e4de8a11090225a429a81cd069603141fb81f6806f00044de8019101214d40e68037008e284402e816f04fd017601b8001077a00ba023c483000226f405989690a6a05a40e68017077a102402e816f03ee10ec21a89e7151e25bc38b859b030e011a02ec001009f0ef42714037800226f400c80b312d2202429a81cd002e0ef41a581ef013600dc027816f03ee01742408ae5010607f41c5872b07d600e44bd89150c5203c449f405d92d207bc1a5805c809f) (ReplayFast.packedGroup 6 0x120c00e800b068e07d4006809b07be05e401e400d868e09dc4c94005800e007400580050013205400483e107b205e400d400984c6094c0428824800b007404480070016001420380090efe009c0bc83d3001a003c17b839105f60aac145804b08760044540835901a500461fe832d04fa09e4008874d0e0a0b4c1d080211225003e002800700121dfc241800f023a020c562811f01a5004641585770a9e1e42007c01d000a002c0038009080e009c00683d302f2026c0c88071053a0bec155800e801b1dfc02b880e8013002c203801d000e120c1e8826304b6094c13881c70eee0e440068b9d0876119c00481bf033204740398a7e801300140058007080e003400483d104c6094c1c8825f147e034c0a08996801b2aac0418824800f00740058005001a001c1d98a75080e00542f34007801a002c00e8011000d00560568546800f20540dd8611000d0046002801d0016004413b809b004e2aac0d780450269004e3a4832480230ff400e8005001a002c53887a9002a03fc08381050172037c3fa88ab056a004c013801104b620941df887b005a1f9c00f877515221b9c21a886f14f5007e3f38131036204240c9819d10de1574373401382e20f5c0d481af1276003c51f81310c16091414b81408023002c00280e9003a0484000802704b609c401d80110eea274c21d843512ca245c4a1895b129a25dc0248013027200c2008c1a5142a004421d843512a6245c0208976802b09cc0138431035e07ec07b8134801b0074005800d09020ecc20385e7040601aa006c01d0016001400a800d003d008607885be802b0074002800b002a007e0f787a901020224058801f00ae06bc01d80270e461f9c21a886f048e0dfc168803f00e9007e0988a150b09005600e800b000a097c3bd8431035e07ec3d98130801b097c04a83d88017002c0008079063d002e0068005003a0004005804d063e1c34398836d0e3601ec23d837f002a1cfc00f8023147a111439384f50a26079c3b7401f80021c6c386836d003e0dfc20f82d30219007e386836d063e03a443280290fb9005650580ad013a014c1b6847b06fe28cc27984f509f61434535839b150e095a006c0050002002c4d18731012e003448082a300c900364d18097117623ec480837f00de2b72005c01d0002053418f400787b20ed403e4005803a00cc0028015006600141d98007003a2b6c53a817904a6007a002c07f001619f4003801d00661ea40108005001200341db8171102a075c06a83910076016c0d083fd012201dc4378435037e10ec02184db1546278c05180348043001c03f80210066001c00e80990106209401384c7003a00cc0058007013204740418825004e05e4007801b05560be4416805515020a04031875a80ab10ec0258089001601fc1968055000e0474005801d06aa0a5c455405581a200d407780548097012c21a40558b4a028c1d08286809720ac2178576806b243c07889248017001c019801d04b62c3404d809f00360f7c00f82f905560a4414a81af006a00f40058a80806b096c586809b013e006c1ec82790565007e3bb827e80370ed4043400b81ca0e3a003c01d0066001c005801582e22b6a005c07f0066001c19983b3090200742038adb14ea080c2f3821502f2091c52b80550bb6037407e4007803a00cc0508253076a0f7c0d4801f003a00cc050800d006a02641b4800b147e046403f89cd04a60ed41ec80a707be001c416823506661ea407480010c1606bc1af843b0716012c122828b0582006c23983bf0916150c2a584f50a22055c05286fd002a26c407c808b12f5029620f88f70ce2144a00ac4730916150c281838b0dfa1d7c4d882d7011625b400a89188117110c278813f0385006e1c58435003625b44bc82a9124100d600e80330142094c1da83df07b201fc4e6801f014e037c0e281af0a7d006e1c5843b086a1cac024896d125a24dc4ae89550036022c01a81530499028603f801f0066007405280a080fb0f641f0845b02f201f2053c52b01f9029640a865d0135028604c81fb01ba003c412809f82f2009a04cc1c50321019e39580cc804f026c2fb401f80fe07bc044801f004e008c415857714d210bc2a48ba3094a0b2c37c402781121c8c03384f50a1a009a02ac1ef06960e2c07580230be9007e019808100fe07bc12d801f00460154415407f80661a3c03f408789061ddc410800e810b038c4cb407f803a0264019825f013601fc189404b87ea1cac025838308d205b421f8085010d026e1db817107bd01fe230807f08b1026601988d9003a00cc12f809907b2118410283168133097c21881fb043e182c03f89ab062d02260768738810311cc23d8722806700cc0008af0806700040408023063e1cc439f80e90e360cd404480970236067c0148032812f1cfc38d8ba3085e1cea044c0010e620dfc01183f50122057c3028ba3066a110c4d840838906043a03dc1eb065e2252037c4f508fa232440b85950b2622543b7836d065e0b8c041406b812e119a034c2d300d101962c6886511761c9c47d82d306fe2eba00fc1ef01a20d2c051801e80b323ac45d86b30c42240447d8337145e14b202ac577022e1e42021c90711c621c43078908803f10d421d892a803b007c02c801d06da015200ec043003a00042d780650e19016600e80010e6201940764055803e)) (q (ReplayFast.packedGroup 5 0x144de809d0002002400281cd0006005c0c68481077200da001c0050006270c29a81cd137a02cc0368007004611c422d845d013a00ac4b481ef001619dc0bb817300320034254877d09161524252854309ea156c2cf82250d8900360598825091615044c38543030a13d404e812d048a0a2c0098a9b0f46024c54d89f3114a2cec453400b800e001400189c30a6a07344de80b300da11c4011896903de122c2a184f5013a00043868409069610ec4be868513e60172003c003000a270c4b481ef000a000c4e18969137a14d401580070cee05cc00589690fce0052005c12d069607bc1c58066800f26f404e89690002001a001c00f000a006c23980230022002c006800302e602740bb867d003e17f400e401f839a086a00ec77d0f62122c2a484a50a86061427a854508d2007c0e48555045a19444b3830e801f006c01180110016001400181770186006423986ed06ee003a00dc011000a000c0bb8bb7003a1794005800d02e6073421d843500c2006c4ca821b0636008200dc0910636006a010c5e5176e10ec21a801b01ae0d7a00dc38b0e56006a00ec00b000a0034001817304be007419686aa803b00445b8801480330734466821c802b1c143a687470e4601a439c401180160014006800302e605dc12d8011002a007405f802300c2006404885fd0d1611cc007401f826617ea00ec17b02ee2b4c2398023152207bc199800e802b0044001825b00160014006817302ee005405f826b00c200641c5872b01220c6c21d8aaf086a006e486808c802b05ec569817715220d2c0f78051087610d448580f50e710046001825b00160014006817b02e605dc061833f064609e45c282b2801f122c2a28469062a013c29c400d8a6a0012005c9bd000900263a080230e3618e43a0870d06ea262a001c005000628ac4de809d0002046c4d18007095e07ac24585430a8213d44c3857909ea00244f9871a8013221c43b852d1125001e47588fb0ede22ec4808a3709e5000e00289bd013a000400189a303ba0164386898b0e35000e00080050a6a20244de80030162073415680090d02268c204800d0016218c003400b80b2073c005400d8a6a05bc012809903f5002e1c5808f09da24d42af89450246084c3394009846a05bc3ae80b706060a8c06586b1065a0e2c047843b1346102402c84ed12d625fc49a855f049622cc09e81b709d2138411986a702162f2c35740038a6a20240e680010822000c559806d147e117428e80090d020b5400340098a3a058419689a300b229a42a58511018e0024247805f0bc100264d18422800f268c02c81cf0f61001600e800b000e0024003800501c2) (ReplayFast.packedGroup 3 0xc0008005000e0ecc0ac8534800f001c00280030002073429a888102de1a52003c005005e0002001c001090600140e68535127607f2000c0051012000c4de8007015e102c29a8481000205cc2038825152a10340c782c5063900060008005137a02740038a2b13860022003c003000a07344de8017031a14d401c818f000e02cc0058407104a0a0c206400b8006120400281cd137a005c0c68809000e284452b896903de14d404e80011332011c2b283fd03a6119c170800b12ea1c32005c28d01f5001e0018005039a26f400b818d0902001c1028036800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17755 : (runProg 6 (evenMask 217) (s17755,get4 s17755 0) p17755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h69 h80 h84 h91 h94 h95 h96 h99 h100 h110 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u88 := (R u96 (R (R (R (R Z1653 u80 80) u92 92) u94 94) u95 95) 96)
  have u128 := (R u96 (R (R (R (R Z1655 u80 80) u92 92) u94 94) u95 95) 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u24 := (R u88 Z1182 88)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s17755 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5388 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R u91 Z1391 91) u92 92),Z2668,Z4863⟩,⟨⟨(R u71 Z364 71),Z5762,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u100 (R Z1866 u99 99) 100),(R u121 (R u91 Z3059 91) 121),Z5006⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R Z5860 u120 120) u124 124),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,Z2131,Z3733,(R (R (R Z5144 u20 20) u84 84) u117 117)⟩,⟨(R Z913 u84 84),(R u63 Z2409 63),Z4191,(R Z5266 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5413 u117 117) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1498 u94 94) u125 125),(R u62 Z2787 62),(R Z4892 u124 124)⟩,⟨⟨Z450,(R (R Z5786 u120 120) u124 124),Z450,Z450⟩,(R (R Z1923 u69 69) u117 117),Z3319,Z5030⟩,⟨⟨Z652,Z7035,Z652,Z652⟩,Z2214,Z3784,(R (R (R Z5162 u20 20) u84 84) u120 120)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z2480 u64 64),Z4743,(R Z5288 u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5710 u112 112),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u65 Z1703 65),Z2879,Z4921⟩,⟨⟨Z481,(R (R Z5811 u117 117) u120 120),Z481,Z481⟩,(R u71 Z2007 71),Z3469,(R (R Z5059 u20 20) u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z7484 u80 80),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2261,Z3858,(R (R (R Z5181 u20 20) u84 84) u124 124)⟩,⟨(R u71 Z1171 71),Z2563,Z4768,Z5329⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5739 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u100 Z1753 100),(R u121 Z2961 121),(R Z4945 u112 112)⟩,⟨⟨(R u91 Z529 91),(R (R Z5833 u117 117) u124 124),(R u91 Z529 91),(R u91 Z529 91)⟩,Z2083,Z3611,(R (R (R Z5084 u20 20) u84 84) u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z7783 u95 95),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z2345 u110 110) u125 125),Z3881,(R Z5205 u120 120)⟩,⟨(R u28 Z1289 28),(R (R Z2612 u118 118) u122 122),Z4794,(R Z5370 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5393 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R (R Z2714 u84 84) u120 120) u124 124),Z4868⟩,⟨⟨(R u1 Z389 1),(R Z5769 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u100 Z1870 100),(R u28 Z3091 28),Z5012⟩,⟨⟨Z599,(R (R (R Z5869 u117 117) u120 120) u124 124),Z599,Z599⟩,Z2157,Z3739,(R (R Z5149 u20 20) u84 84)⟩,⟨(R (R Z938 u20 20) u27 27),Z2440,(R Z4299 u117 117),Z5271⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5540 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u62 Z1518 62),Z2825,(R (R Z4901 u120 120) u124 124)⟩,⟨⟨Z459,(R Z5793 u120 120),Z459,Z459⟩,Z1937,Z3352,(R (R Z5038 u112 112) u117 117)⟩,⟨⟨Z675,Z7167,Z675,Z675⟩,(R Z2239 u99 99),Z3806,(R (R Z5167 u20 20) u84 84)⟩,⟨(R u88 Z1103 88),(R u57 Z2515 57),(R (R Z4751 u20 20) u84 84),(R Z5293 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5721 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1729,(R Z2899 u64 64),Z4929⟩,⟨⟨Z485,(R Z5818 u112 112),Z485,Z485⟩,(R u71 Z2019 71),Z3519,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨Z771,Z7543,Z771,Z771⟩,(R u100 Z2283 100),Z3862,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120)⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),Z2581,Z4775,(R Z5333 u112 112)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5744 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1757,(R u62 (R u57 Z2966 57) 62),(R Z4949 u120 120)⟩,⟨⟨Z546,(R (R Z5840 u112 112) u120 120),Z546,Z546⟩,(R u57 Z2093 57),Z3639,(R (R Z5105 u20 20) u84 84)⟩,⟨⟨Z864,Z7814,Z864,Z864⟩,(R u62 Z2356 62),Z3885,(R Z5228 u112 112)⟩,⟨(R u28 Z1302 28),Z2643,Z4815,(R Z5375 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5398 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1449,(R Z2743 u61 61),(R Z4874 u124 124)⟩,⟨⟨(R u65 Z421 65),Z5774,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1898,(R u62 Z3192 62),Z5016⟩,⟨⟨Z631,Z6802,Z631,Z631⟩,(R (R Z2183 u110 110) u122 122),Z3762,(R (R (R Z5153 u20 20) u84 84) u117 117)⟩,⟨(R Z966 u84 84),(R (R Z2452 u112 112) u127 127),(R Z4683 u120 120),Z5277⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5548 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u63 Z1569 63),(R u63 Z2833 63),(R (R Z4910 u20 20) u84 84)⟩,⟨⟨Z470,(R (R Z5799 u112 112) u120 120),Z470,Z470⟩,(R (R Z1975 u110 110) u118 118),Z3376,(R Z5044 u120 120)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z7342,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,Z2245,Z3828,(R (R (R Z5172 u20 20) u84 84) u112 112)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u57 Z2522 57),(R (R Z4759 u20 20) u84 84),(R Z5299 u117 117)⟩⟩,⟨⟨⟨Z290,(R Z5728 u117 117),Z290,Z290⟩,(R u100 Z1740 100),(R u57 Z2940 57),(R Z4933 u117 117)⟩,⟨⟨Z489,Z5823,Z489,Z489⟩,Z2032,Z3568,(R (R Z5074 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),Z7566,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2318 u61 61),Z3873,Z5197⟩,⟨(R u121 Z1270 121),Z2589,(R Z4780 u117 117),(R Z5337 u120 120)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5750 u120 120) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u100 Z1856 100),Z3018,(R Z4972 u112 112)⟩,⟨⟨(R u28 Z563 28),(R (R Z5845 u112 112) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,(R u121 Z2115 121),Z3689,(R (R (R Z5111 u20 20) u84 84) u117 117)⟩,⟨⟨Z897,Z7834,Z897,Z897⟩,(R u62 Z2364 62),(R (R Z4158 u20 20) u84 84),(R Z5233 u124 124)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2660 u99 99),Z4849,(R Z5379 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5408 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1472 u61 61),(R u62 Z2780 62),(R Z4884 u112 112)⟩,⟨⟨(R u65 Z430 65),(R Z5780 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1919 u69 69),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5022 u112 112)⟩,⟨⟨(R Z646 u69 69),Z6882,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z2188 u110 110) u122 122),Z3778,(R (R (R Z5158 u20 20) u84 84) u112 112)⟩,⟨Z1050,Z2472,Z4735,(R Z5283 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5564 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u1 Z1666 1),(R u63 Z2842 63),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨Z477,(R Z5804 u120 120),Z477,Z477⟩,(R u7 Z1987 7),Z3427,(R (R Z5051 u117 117) u120 120)⟩,⟨⟨(R u7 Z713 7),(R Z7408 u80 80),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2252,Z3833,(R (R (R (R Z5176 u20 20) u84 84) u112 112) u124 124)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R u121 Z2547 121),(R (R Z4763 u20 20) u84 84),(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z5733 u112 112),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u100 Z1749 100),(R (R u57 Z2948 57) u61 61),Z4941⟩,⟨⟨Z493,(R Z5828 u117 117),Z493,Z493⟩,(R Z2053 u36 36),Z3589,(R (R Z5080 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),Z7683,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2336,Z3877,(R Z5201 u112 112)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z2607 u118 118) u122 122),Z4789,Z5365⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5757 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u100 Z1861 100),(R u63 (R u57 Z3029 57) 63),(R Z4976 u120 120)⟩,⟨⟨Z581,(R Z5854 u120 120),Z581,Z581⟩,(R u121 Z2123 121),Z3713,(R (R Z5139 u20 20) u84 84)⟩,⟨⟨Z909,Z7847,Z909,Z909⟩,Z2401,(R (R (R Z4179 u20 20) u84 84) u120 120),(R Z5261 u112 112)⟩,⟨(R u91 Z1387 91),(R Z2664 u99 99),(R Z4857 u124 124),Z5384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5390 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R u91 Z1392 91) u92 92) u95 95),Z2671,(R Z4864 u117 117)⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z5764 u117 117),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,(R u100 (R Z1867 u99 99) 100),(R u121 (R u91 Z3060 91) 121),(R Z5008 u117 117)⟩,⟨⟨(R Z596 u92 92),(R (R Z5863 u117 117) u120 120),(R Z596 u92 92),(R Z596 u92 92)⟩,Z2136,Z3735,(R (R (R Z5145 u20 20) u84 84) u120 120)⟩,⟨(R Z914 u84 84),(R u63 Z2413 63),Z4283,Z5268⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5415 u120 120) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u62 Z1507 62),(R u62 Z2789 62),(R Z4894 u117 117)⟩,⟨⟨Z452,Z5790,Z452,Z452⟩,Z1924,Z3325,(R Z5034 u124 124)⟩,⟨⟨Z655,(R Z7078 u80 80),Z655,Z655⟩,Z2228,Z3801,(R (R (R Z5163 u20 20) u84 84) u124 124)⟩,⟨(R (R Z1075 u69 69) u117 117),Z2507,(R Z4744 u112 112),(R Z5289 u120 120)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z5713 u117 117),(R u100 Z182 100),(R u100 Z182 100)⟩,(R u65 Z1704 65),Z2881,Z4923⟩,⟨⟨Z482,(R (R Z5812 u117 117) u124 124),Z482,Z482⟩,(R u71 Z2012 71),Z3472,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z7485 u80 80),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u100 Z2270 100),Z3859,(R (R (R Z5183 u20 20) u84 84) u117 117)⟩,⟨(R u71 Z1174 71),Z2570,Z4770,Z5330⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5740 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u100 Z1754 100),(R u121 Z2962 121),Z4946⟩,⟨⟨(R u91 Z535 91),(R (R Z5835 u120 120) u124 124),(R u91 Z535 91),(R u91 Z535 91)⟩,(R u57 Z2086 57),Z3620,(R (R (R Z5085 u20 20) u84 84) u120 120)⟩,⟨⟨(R u65 Z854 65),(R Z7792 u95 95),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2346 u110 110) u125 125),Z3882,(R Z5206 u124 124)⟩,⟨(R u28 Z1291 28),Z2619,(R Z4795 u117 117),(R Z5371 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5394 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u28 (R Z1417 u27 27) 28) u32 32),Z2735,(R Z4869 u112 112)⟩,⟨⟨(R u1 Z392 1),(R (R Z5770 u112 112) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1871,(R Z3092 u64 64),Z5013⟩,⟨⟨Z609,Z6697,Z609,Z609⟩,Z2159,Z3756,(R (R (R Z5150 u20 20) u84 84) u112 112)⟩,⟨(R u91 Z954 91),(R (R Z2448 u112 112) u127 127),(R Z4301 u120 120),(R Z5273 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5542,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u62 Z1519 62),Z2826,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z460,(R Z5794 u124 124),Z460,Z460⟩,Z1951,Z3353,(R (R Z5039 u112 112) u120 120)⟩,⟨⟨Z677,Z7169,Z677,Z677⟩,(R Z2241 u99 99),Z3823,(R (R (R Z5168 u20 20) u84 84) u117 117)⟩,⟨(R u88 Z1105 88),(R u57 Z2516 57),(R (R Z4752 u20 20) u84 84),(R (R Z5294 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5722 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1733 u36 36),(R (R Z2900 u24 24) u64 64),(R Z4930 u112 112)⟩,⟨⟨Z486,(R (R Z5819 u112 112) u117 117),Z486,Z486⟩,(R u71 Z2023 71),Z3534,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩,⟨⟨Z773,Z7562,Z773,Z773⟩,(R (R Z2291 u112 112) u124 124),Z3863,(R (R (R (R Z5188 u20 20) u84 84) u117 117) u124 124)⟩,⟨(R u57 Z1242 57),Z2582,Z4776,Z5334⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5745 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1758,(R u62 (R u57 Z2970 57) 62),(R Z4950 u124 124)⟩,⟨⟨(R u28 Z549 28),(R (R Z5841 u112 112) u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,(R u57 Z2095 57),Z3645,(R (R (R Z5108 u20 20) u84 84) u112 112)⟩,⟨⟨Z882,Z7815,Z882,Z882⟩,(R u62 Z2358 62),Z3986,Z5230⟩,⟨Z1305,Z2646,Z4817,Z5376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5401 u112 112) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1450,(R Z2744 u61 61),(R Z4876 u112 112)⟩,⟨⟨(R u65 Z422 65),(R Z5776 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1899,(R u62 Z3193 62),(R Z5017 u117 117)⟩,⟨⟨Z632,Z6877,Z632,Z632⟩,(R (R Z2185 u110 110) u122 122),Z3763,(R (R (R Z5154 u20 20) u84 84) u120 120)⟩,⟨Z1023,Z2456,(R Z4685 u124 124),(R Z5278 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5549 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1574 u27 27) u32 32),(R u63 Z2834 63),(R (R Z4911 u20 20) u84 84)⟩,⟨⟨Z472,(R (R Z5800 u112 112) u124 124),Z472,Z472⟩,(R (R Z1976 u110 110) u118 118),Z3382,(R Z5045 u124 124)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z7393,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z2246,Z3829,(R (R (R Z5173 u20 20) u84 84) u112 112)⟩,⟨(R u7 Z1143 7),(R u121 Z2535 121),(R (R Z4760 u20 20) u84 84),(R Z5300 u120 120)⟩⟩,⟨⟨⟨Z291,(R Z5729 u120 120),Z291,Z291⟩,(R u100 Z1741 100),(R u57 Z2945 57),(R Z4934 u120 120)⟩,⟨⟨Z490,(R Z5824 u117 117),Z490,Z490⟩,Z2044,Z3570,(R (R Z5077 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),Z7629,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2319 u61 61),Z3874,Z5198⟩,⟨(R u121 Z1271 121),Z2590,(R Z4782 u124 124),(R Z5338 u124 124)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z5753,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u100 Z1858 100),(R u63 (R u57 Z3019 57) 63),Z4973⟩,⟨⟨(R u28 Z565 28),(R (R (R Z5847 u112 112) u117 117) u120 120),(R u28 Z565 28),(R u28 Z565 28)⟩,(R u121 Z2117 121),Z3707,(R (R (R Z5112 u20 20) u84 84) u120 120)⟩,⟨⟨Z899,Z7837,Z899,Z899⟩,(R u62 Z2365 62),(R (R Z4165 u20 20) u84 84),Z5258⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z2661,Z4851,(R Z5380 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5409 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u62 Z2781 62),(R (R Z4885 u112 112) u117 117)⟩,⟨⟨Z436,(R Z5781 u124 124),Z436,Z436⟩,(R (R Z1920 u69 69) u117 117),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5025 u117 117)⟩,⟨⟨(R Z647 u69 69),Z6955,(R Z647 u69 69),(R Z647 u69 69)⟩,Z2194,Z3780,(R (R Z5159 u20 20) u84 84)⟩,⟨Z1051,(R Z2475 u64 64),Z4737,(R Z5285 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5570 u112 112) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u65 Z1692 65),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨Z478,(R Z5805 u124 124),Z478,Z478⟩,(R u7 Z1993 7),Z3452,(R (R Z5052 u117 117) u124 124)⟩,⟨⟨(R u7 Z714 7),(R Z7475 u80 80),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2254,Z3835,(R (R Z5178 u20 20) u84 84)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R u121 Z2548 121),(R (R (R Z4764 u20 20) u84 84) u117 117),(R (R Z5307 u117 117) u120 120)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5734 u112 112) u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u100 Z1750 100),(R u121 Z2955 121),Z4942⟩,⟨⟨(R Z514 u27 27),(R Z5829 u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,(R u100 Z2057 100),Z3594,(R (R (R Z5081 u20 20) u84 84) u112 112)⟩,⟨⟨(R u65 Z847 65),Z7684,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2339,Z3878,Z5202⟩,⟨(R u121 Z1279 121),(R (R Z2608 u118 118) u122 122),Z4790,(R Z5366 u112 112)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z5758 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u100 Z1863 100),(R u63 (R u57 Z3030 57) 63),(R Z4977 u124 124)⟩,⟨⟨Z587,(R Z5855 u124 124),Z587,Z587⟩,(R u121 Z2125 121),Z3716,(R (R Z5140 u20 20) u84 84)⟩,⟨⟨Z910,Z7850,Z910,Z910⟩,Z2402,(R (R (R Z4181 u20 20) u84 84) u124 124),Z5262⟩,⟨(R (R (R u91 Z1388 91) u92 92) u95 95),(R Z2665 u99 99),Z4859,Z5385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5391,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R u91 Z1393 91) u95 95),Z2677,(R Z4865 u120 120)⟩,⟨⟨(R u71 Z367 71),(R Z5766 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u100 (R Z1868 u99 99) 100),(R u28 Z3080 28),(R Z5009 u120 120)⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R (R Z5864 u117 117) u124 124),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,Z2151,Z3737,(R (R (R Z5146 u20 20) u84 84) u124 124)⟩,⟨(R Z916 u84 84),(R u63 Z2415 63),(R Z4287 u112 112),Z5269⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5537,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u62 Z1509 62),(R u62 Z2790 62),(R Z4896 u124 124)⟩,⟨⟨Z453,Z5791,Z453,Z453⟩,Z1925,Z3335,(R Z5036 u112 112)⟩,⟨⟨Z660,(R Z7081 u80 80),Z660,Z660⟩,(R Z2236 u99 99),Z3803,(R (R (R Z5165 u20 20) u84 84) u112 112)⟩,⟨Z1076,(R u57 Z2509 57),(R Z4748 u120 120),(R Z5290 u124 124)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5714 u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,(R Z1706 u99 99),Z2884,Z4926⟩,⟨⟨Z483,(R (R Z5814 u120 120) u124 124),Z483,Z483⟩,(R u71 Z2013 71),Z3495,(R (R Z5064 u20 20) u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z7486 u80 80),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2272,Z3860,(R (R (R Z5184 u20 20) u84 84) u120 120)⟩,⟨(R u96 (R u88 Z1210 88) 96),Z2572,Z4773,Z5331⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5741 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1755,(R u121 Z2963 121),Z4947⟩,⟨⟨(R u91 Z538 91),(R Z5838 u112 112),(R u91 Z538 91),(R u91 Z538 91)⟩,(R u57 Z2089 57),Z3632,(R (R (R Z5086 u20 20) u84 84) u124 124)⟩,⟨⟨(R u65 Z856 65),(R Z7793 u95 95),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u62 Z2351 62),Z3883,Z5224⟩,⟨(R u28 Z1299 28),Z2634,(R Z4796 u120 120),Z5373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5395 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R Z2740 u61 61),Z4870⟩,⟨⟨(R u65 Z415 65),(R (R Z5771 u112 112) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1879,(R u62 Z3189 62),(R Z5014 u112 112)⟩,⟨⟨Z628,Z6705,Z628,Z628⟩,Z2161,Z3759,(R (R Z5151 u20 20) u84 84)⟩,⟨(R u91 Z958 91),(R (R Z2450 u112 112) u127 127),(R Z4303 u120 120),(R Z5274 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5544 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u62 Z1520 62),(R u63 Z2827 63),(R (R Z4905 u20 20) u84 84)⟩,⟨⟨Z467,(R Z5796 u112 112),Z467,Z467⟩,(R (R Z1971 u110 110) u118 118),Z3357,(R (R Z5040 u112 112) u124 124)⟩,⟨⟨Z683,Z7171,Z683,Z683⟩,Z2242,Z3826,(R (R (R Z5169 u20 20) u84 84) u120 120)⟩,⟨Z1108,(R u57 Z2518 57),(R (R Z4757 u20 20) u84 84),(R (R Z5295 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5723 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1735 u36 36),(R (R Z2904 u24 24) u64 64),Z4931⟩,⟨⟨Z487,(R (R Z5820 u112 112) u120 120),Z487,Z487⟩,(R Z2024 u99 99),Z3564,(R (R (R Z5070 u20 20) u84 84) u120 120)⟩,⟨⟨(R Z779 u32 32),Z7563,(R Z779 u32 32),(R Z779 u32 32)⟩,Z2295,Z3866,(R (R (R (R Z5190 u20 20) u84 84) u120 120) u124 124)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2585,(R Z4777 u112 112),Z5335⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5747 u117 117) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1763,(R u62 (R u57 Z2971 57) 62),Z4968⟩,⟨⟨(R u28 Z552 28),(R (R Z5843 u112 112) u117 117),(R u28 Z552 28),(R u28 Z552 28)⟩,(R u57 Z2099 57),Z3647,(R (R Z5109 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),Z7816,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u62 Z2360 62),(R Z4021 u112 112),(R Z5231 u117 117)⟩,⟨Z1313,Z2648,(R Z4819 u112 112),Z5377⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5403,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1455,(R u62 Z2774 62),(R Z4881 u124 124)⟩,⟨⟨(R u65 Z424 65),(R Z5777 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1902,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z5018 u120 120)⟩,⟨⟨Z635,Z6878,Z635,Z635⟩,(R Z2186 u122 122),Z3775,(R (R (R Z5155 u20 20) u84 84) u124 124)⟩,⟨Z1032,Z2459,(R Z4687 u124 124),Z5279⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5552 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1659,(R u63 Z2836 63),(R (R Z4913 u20 20) u84 84)⟩,⟨⟨Z473,Z5802,Z473,Z473⟩,Z1977,Z3385,(R Z5047 u117 117)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z7395,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,Z2248,Z3830,(R (R (R (R Z5174 u20 20) u84 84) u112 112) u117 117)⟩,⟨(R u7 Z1146 7),(R u121 Z2541 121),(R (R (R Z4761 u20 20) u84 84) u112 112),(R Z5301 u124 124)⟩⟩,⟨⟨⟨Z292,(R Z5730 u124 124),Z292,Z292⟩,Z1743,(R u57 Z2946 57),(R Z4935 u124 124)⟩,⟨⟨Z491,(R Z5825 u120 120),Z491,Z491⟩,Z2045,Z3581,(R (R Z5078 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),Z7631,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2320 u61 61),Z3875,Z5199⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2596,Z4785,Z5363⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5754 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u100 Z1859 100),(R u57 Z3020 57),Z4974⟩,⟨⟨Z574,(R (R (R Z5848 u112 112) u117 117) u124 124),Z574,Z574⟩,(R u121 Z2119 121),Z3708,(R (R (R Z5113 u20 20) u84 84) u124 124)⟩,⟨⟨Z907,Z7839,Z907,Z907⟩,(R u62 Z2367 62),(R (R Z4167 u20 20) u84 84),Z5259⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z2662 u99 99),(R Z4852 u112 112),Z5382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z5410 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u62 Z2783 62),(R (R Z4886 u112 112) u120 120)⟩,⟨⟨Z440,(R (R Z5783 u117 117) u120 120),Z440,Z440⟩,(R (R Z1921 u69 69) u117 117),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5027 u124 124)⟩,⟨⟨(R Z650 u69 69),Z6956,(R Z650 u69 69),(R Z650 u69 69)⟩,Z2210,Z3782,(R (R Z5160 u20 20) u84 84)⟩,⟨Z1054,(R Z2477 u64 64),Z4741,Z5286⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5584 u120 120) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u65 Z1694 65),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z4918 u20 20) u84 84) u120 120)⟩,⟨⟨Z479,(R Z5807 u117 117),Z479,Z479⟩,(R u7 Z1996 7),Z3456,(R (R Z5054 u120 120) u124 124)⟩,⟨⟨(R u7 Z719 7),(R Z7476 u80 80),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2255,Z3840,(R (R (R Z5179 u20 20) u84 84) u117 117)⟩,⟨(R u88 (R u71 Z1165 71) 88),Z2560,(R (R (R Z4765 u20 20) u84 84) u120 120),(R (R Z5308 u117 117) u124 124)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5735 u112 112) u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u100 Z1751 100),(R u121 Z2956 121),Z4943⟩,⟨⟨(R u91 Z522 91),(R Z5830 u124 124),(R u91 Z522 91),(R u91 Z522 91)⟩,(R u100 Z2069 100),Z3596,(R (R Z5082 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),Z7686,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2342 u110 110) u125 125),Z3879,Z5203⟩,⟨(R u121 Z1280 121),(R Z2610 u122 122),Z4791,Z5367⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z5759 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u100 Z1864 100),(R u57 Z3032 57),Z5002⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R (R Z5857 u117 117) u120 120),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,(R u121 Z2126 121),Z3719,(R (R (R Z5141 u20 20) u84 84) u112 112)⟩,⟨⟨(R Z911 u84 84),Z7851,(R Z911 u84 84),(R Z911 u84 84)⟩,(R u63 Z2404 63),(R (R (R Z4183 u20 20) u84 84) u124 124),(R Z5264 u117 117)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u95 95),Z2666,Z4860,(R Z5386 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5392,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u28 Z1410 28),(R u100 Z2695 100),(R Z4866 u124 124)⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R Z5768 u112 112),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,(R u100 (R Z1869 u99 99) 100),(R u28 Z3081 28),(R Z5010 u124 124)⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R (R Z5866 u120 120) u124 124),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,Z2154,Z3738,(R (R Z5148 u20 20) u84 84)⟩,⟨Z917,Z2438,Z4291,(R Z5270 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5538 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u62 Z1510 62),(R u62 Z2792 62),(R (R Z4899 u117 117) u124 124)⟩,⟨⟨Z456,(R Z5792 u117 117),Z456,Z456⟩,Z1936,Z3351,(R Z5037 u112 112)⟩,⟨⟨Z664,Z7160,Z664,Z664⟩,Z2238,Z3805,(R (R Z5166 u20 20) u84 84)⟩,⟨(R Z1098 u24 24),(R u57 Z2512 57),(R Z4749 u124 124),(R Z5292 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5715 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1712,Z2890,Z4927⟩,⟨⟨Z484,(R Z5817 u112 112),Z484,Z484⟩,(R u71 Z2018 71),Z3505,(R (R (R Z5066 u20 20) u84 84) u112 112)⟩,⟨⟨Z765,(R Z7536 u95 95),Z765,Z765⟩,(R u100 Z2277 100),Z3861,(R (R (R Z5185 u20 20) u84 84) u124 124)⟩,⟨(R u96 (R u88 Z1222 88) 96),Z2576,Z4774,Z5332⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5743 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1756,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4948 u117 117)⟩,⟨⟨Z541,(R (R Z5839 u112 112) u117 117),Z541,Z541⟩,(R u57 Z2091 57),Z3633,(R (R Z5104 u20 20) u84 84)⟩,⟨⟨Z859,Z7812,Z859,Z859⟩,(R u62 Z2354 62),Z3884,Z5225⟩,⟨(R u28 Z1300 28),Z2635,(R Z4797 u124 124),Z5374⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5397 u112 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1448,(R Z2741 u61 61),(R Z4873 u120 120)⟩,⟨⟨(R u65 Z418 65),(R (R Z5772 u112 112) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1893,(R u62 Z3191 62),Z5015⟩,⟨⟨Z629,Z6747,Z629,Z629⟩,Z2162,Z3760,(R (R Z5152 u20 20) u84 84)⟩,⟨(R u91 Z961 91),(R (R Z2451 u112 112) u127 127),(R Z4681 u120 120),(R Z5275 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5547 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u63 Z1568 63),(R u63 Z2830 63),(R (R Z4907 u20 20) u84 84)⟩,⟨⟨Z469,(R (R Z5798 u112 112) u117 117),Z469,Z469⟩,(R (R Z1974 u110 110) u118 118),Z3375,(R Z5043 u117 117)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z7304 u80 80),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,Z2243,Z3827,(R (R (R Z5170 u20 20) u84 84) u124 124)⟩,⟨(R u88 Z1114 88),(R u57 Z2521 57),(R (R Z4758 u20 20) u84 84),(R (R Z5296 u112 112) u124 124)⟩⟩,⟨⟨⟨Z268,(R Z5725 u112 112),Z268,Z268⟩,(R u100 Z1739 100),(R u57 Z2939 57),Z4932⟩,⟨⟨Z488,(R (R Z5821 u112 112) u124 124),Z488,Z488⟩,Z2030,Z3566,(R (R (R Z5071 u20 20) u84 84) u124 124)⟩,⟨⟨(R Z783 u32 32),Z7564,(R Z783 u32 32),(R Z783 u32 32)⟩,(R Z2316 u61 61),Z3868,Z5194⟩,⟨(R u121 Z1268 121),Z2586,Z4778,(R Z5336 u117 117)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5748 u117 117) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1788 u36 36),(R u62 (R u57 Z2972 57) 62),Z4969⟩,⟨⟨(R u28 Z558 28),(R (R Z5844 u112 112) u120 120),(R u28 Z558 28),(R u28 Z558 28)⟩,(R u121 Z2112 121),Z3663,(R (R Z5110 u20 20) u84 84)⟩,⟨⟨Z895,Z7817,Z895,Z895⟩,(R u62 Z2362 62),(R Z4023 u112 112),(R Z5232 u120 120)⟩,⟨Z1322,Z2652,(R Z4824 u124 124),(R Z5378 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5406 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1470 u61 61),(R u62 Z2777 62),(R Z4883 u112 112)⟩,⟨⟨(R u65 Z428 65),(R Z5779 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1908,(R u63 Z3231 63),(R Z5019 u124 124)⟩,⟨⟨Z644,Z6880,Z644,Z644⟩,(R (R Z2187 u110 110) u122 122),Z3776,(R (R Z5157 u20 20) u84 84)⟩,⟨Z1046,Z2463,Z4734,(R Z5281 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5557 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u1 Z1663 1),(R u63 Z2840 63),(R (R (R Z4914 u20 20) u84 84) u112 112)⟩,⟨⟨Z476,(R Z5803 u117 117),Z476,Z476⟩,(R u7 Z1981 7),Z3386,(R Z5049 u124 124)⟩,⟨⟨Z705,Z7396,Z705,Z705⟩,Z2249,Z3831,(R (R (R (R Z5175 u20 20) u84 84) u112 112) u120 120)⟩,⟨(R u7 Z1149 7),(R u121 Z2542 121),(R (R Z4762 u20 20) u84 84),(R Z5304 u120 120)⟩⟩,⟨⟨⟨Z293,(R Z5732 u112 112),Z293,Z293⟩,Z1746,(R u57 Z2947 57),Z4938⟩,⟨⟨Z492,(R Z5826 u124 124),Z492,Z492⟩,Z2050,Z3582,(R (R Z5079 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),Z7682,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2321 u61 61),Z3876,Z5200⟩,⟨(R u121 (R u91 Z1276 91) 121),Z2602,Z4788,Z5364⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5755,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u100 Z1860 100),(R u57 Z3021 57),(R Z4975 u117 117)⟩,⟨⟨Z576,(R (R (R Z5850 u112 112) u120 120) u124 124),Z576,Z576⟩,(R u121 Z2121 121),Z3710,(R (R Z5138 u20 20) u84 84)⟩,⟨⟨Z908,Z7845,Z908,Z908⟩,(R u62 Z2368 62),(R (R (R Z4177 u20 20) u84 84) u120 120),Z5260⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2663 u99 99),(R Z4855 u117 117),(R Z5383 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z5412 u117 117) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u62 Z2786 62),(R (R Z4887 u112 112) u124 124)⟩,⟨⟨Z446,(R (R Z5784 u117 117) u124 124),Z446,Z446⟩,(R (R Z1922 u69 69) u117 117),Z3317,(R Z5029 u112 112)⟩,⟨⟨(R Z651 u69 69),Z7032,(R Z651 u69 69),(R Z651 u69 69)⟩,Z2212,Z3783,(R (R (R Z5161 u20 20) u84 84) u117 117)⟩,⟨Z1060,(R Z2478 u64 64),Z4742,Z5287⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5709,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u65 Z1695 65),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z4919 u20 20) u84 84) u124 124)⟩,⟨⟨Z480,(R Z5809 u124 124),Z480,Z480⟩,(R u7 Z1997 7),Z3458,(R (R Z5057 u20 20) u84 84)⟩,⟨⟨(R u7 Z725 7),(R Z7483 u80 80),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2258,Z3854,(R (R (R Z5180 u20 20) u84 84) u120 120)⟩,⟨(R u71 Z1167 71),Z2561,(R (R (R Z4766 u20 20) u84 84) u124 124),(R (R Z5310 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5736 u112 112) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u100 Z1752 100),(R u121 Z2957 121),Z4944⟩,⟨⟨(R u91 Z525 91),(R (R Z5832 u117 117) u120 120),(R u91 Z525 91),(R u91 Z525 91)⟩,(R (R Z2080 u112 112) u120 120),Z3606,(R (R Z5083 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z7772 u95 95),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2344 u110 110) u125 125),Z3880,(R Z5204 u117 117)⟩,⟨Z1288,(R (R Z2611 u118 118) u122 122),(R Z4792 u112 112),(R Z5369 u117 117)⟩⟩,⟨⟨⟨(R u88 (R u71 Z363 71) 88),(R Z5761 u112 112),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,(R u100 (R Z1865 u99 99) 100),(R u121 Z3058 121),(R Z5005 u112 112)⟩,⟨⟨(R Z594 u80 80),(R (R Z5858 u117 117) u124 124),(R Z594 u80 80),(R Z594 u80 80)⟩,(R u121 Z2128 121),Z3722,(R (R Z5142 u20 20) u84 84)⟩,⟨⟨(R Z912 u84 84),Z7852,(R Z912 u84 84),(R Z912 u84 84)⟩,(R u63 Z2407 63),Z4189,(R Z5265 u120 120)⟩,⟨(R (R (R u91 Z1390 91) u92 92) u95 95),Z2667,(R Z4861 u112 112),(R Z5387 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17755 ok17755)
