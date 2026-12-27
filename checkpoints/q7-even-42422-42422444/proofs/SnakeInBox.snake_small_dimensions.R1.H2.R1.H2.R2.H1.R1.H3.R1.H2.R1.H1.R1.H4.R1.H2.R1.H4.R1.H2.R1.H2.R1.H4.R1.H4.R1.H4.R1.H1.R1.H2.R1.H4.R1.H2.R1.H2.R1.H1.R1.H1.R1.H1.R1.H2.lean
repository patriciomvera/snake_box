import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s35381 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260753) (lf 90117) (lf 90117)) (node (lf 10805813401) (lf 7822194192156302082076) (lf 10805813401) (lf 10805813401)) (node (lf 99739700883462732043010058) (lf 8634085149367948017748) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835916005) (lf 7674521149379438624776) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 352267) (lf 963853892201398296) (lf 352267) (lf 352267)) (node (lf 127555161342088) (lf 8855473069064303984668) (lf 127555161342088) (lf 127555161342088)) (node (lf 16174948557) (lf 1035951068054077536) (lf 16174948557) (lf 16174948557)) (node (lf 131407344877774) (lf 8560009908611962896406) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12013707411) (lf 1035945568885194763) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 8633913994989921583156) (lf 11879686289) (lf 11879686289)) (node (lf 119311441764505) (lf 1130514567077117972) (lf 119311441764505) (lf 119311441764505)) (lf 1693419988264484952)) (node (node (lf 88520954929301) (lf 8855247886883911794712) (lf 88520954929301) (lf 88520954929301)) (node (lf 17248542881) (lf 8265105217603160948794) (lf 17248542881) (lf 17248542881)) (node (lf 1153045214564909264) (lf 1130500274902138922) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3326235))) (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 7896044218846057807900) (lf 12013838499) (lf 12013838499)) (node (lf 5436448843) (lf 1080980467258097748) (lf 5436448843) (lf 5436448843)) (node (lf 2040041) (lf 6051198665889813790732) (lf 2040041) (lf 2040041))) (node (node (lf 918828891648401540) (lf 1008892084880637963) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102266125508770) (lf 837764097147093036) (lf 102266125508770) (lf 102266125508770)) (node (lf 14295916691) (lf 9150639029324633423974) (lf 14295916691) (lf 14295916691)) (node (lf 132507057856721) (lf 8191327228716233981974) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117108257235091) (lf 1035953267681312868) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466515) (lf 8634031088580233429044) (lf 1466515) (lf 1466515)) (node (lf 6376087627) (lf 1130534358420930582) (lf 6376087627) (lf 6376087627)) (lf 1720444884563640382)) (node (node (lf 50029859676187) (lf 8633995044390051610648) (lf 50029859676187) (lf 50029859676187)) (node (lf 1613893) (lf 8855491099955487916090) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 1130525564072607792) (lf 15772442819) (lf 15772442819)) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3408241) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436579) (lf 8265096193911231774748) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695823) (lf 1053959969005453398) (lf 1695823) (lf 1695823)) (node (lf 15906726117) (lf 8560081960708442816524) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187975) (lf 98965106933812) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 8634040091381441675308) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106587207) (lf 1130507969201946632) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007219) (lf 8781695104366632828964) (lf 2007219) (lf 2007219))) (node (node (lf 7822230218758660702340) (lf 6346382606463792283672) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16577454231) (lf 1116991671688183860) (lf 16577454231) (lf 16577454231)) (node (lf 1826911) (lf 1130494776672829472) (lf 1826911) (lf 1826911)) (lf 3318163)) (node (node (lf 1286173) (lf 8486466127796380549144) (lf 1286173) (lf 1286173)) (node (lf 117111747289221) (lf 1080976068271882316) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074083391570215076) (lf 138002265882694) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522869))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (node (lf 15503515811) (lf 1053928081825939484) (lf 15503515811) (lf 15503515811)) (node (lf 16040845519) (lf 1117019159478976602) (lf 16040845519) (lf 16040845519)) (node (lf 69826438324327) (lf 8560081965106489327636) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10805715085) (lf 102263642112058) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 8855464070661142249516) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568621101206) (lf 1130500272888872972) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2023543) (lf 8781623053369664536624) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 7822194189957278826520) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371814629402) (lf 1035926878798266420) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123160269340878) (lf 1130517866685792292) (lf 123160269340878) (lf 123160269340878)) (lf 3244303)) (node (node (lf 2214846491) (lf 9150593950447406153752) (lf 2214846491) (lf 2214846491)) (node (lf 14564335753) (lf 8265105231896812109908) (lf 14564335753) (lf 14564335753)) (node (lf 135805726941351) (lf 1103509466550960216) (lf 135805726941351) (lf 135805726941351)) (lf 3342661)))) (node (node (node (node (lf 155659) (lf 3490135) (lf 155659) (lf 155659)) (node (lf 15100813469) (lf 7527082315773431414812) (lf 15100813469) (lf 15100813469)) (node (lf 113813212455107) (lf 8486529211176512684116) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175145191) (lf 8781325793804024987656) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000833945388945089052676) (lf 1035911486239457304) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827026571307) (lf 1053928083168247836) (lf 58827026571307) (lf 58827026571307)) (node (lf 132505178579089) (lf 9150666047623862812768) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856716849) (lf 7674593214670058078230) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161207443) (lf 117656200593419) (lf 14161207443) (lf 14161207443)) (node (lf 1974449) (lf 918833286070501428) (lf 1974449) (lf 1974449)) (node (lf 14564384921) (lf 1130488178931875862) (lf 14564384921) (lf 14564384921)) (lf 1153058410315284696)) (node (node (lf 119307817394327) (lf 7822257240352062128152) (lf 119307817394327) (lf 119307817394327)) (node (lf 140750240481440) (lf 1035930175722438714) (lf 140750240481440) (lf 140750240481440)) (node (lf 1153045214162190496) (lf 1130514568553513002) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3293473))) (node (node (node (lf 1597603) (lf 3342697) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 8633913981795782049820) (lf 15235113123) (lf 15235113123)) (node (lf 5436448837) (lf 1053959967663145046) (lf 5436448837) (lf 5436448837)) (node (lf 1630363545429098538) (lf 7010429357724455305228) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 139271) (lf 1080949681536499740) (lf 139271) (lf 139271)) (node (lf 1053944578930204834) (lf 8855355984270085161004) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 46734814781461) (lf 9150666053121420951658) (lf 46734814781461) (lf 46734814781461)) (node (lf 8892402629997261095088) (lf 8781695096670051434518) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 86321931657349) (lf 125353386295396) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557072917) (lf 963869282344288308) (lf 3557072917) (lf 3557072917)) (node (lf 50033349713947) (lf 1130496975293464602) (lf 50033349713947) (lf 50033349713947)) (lf 17249018081)) (node (node (lf 50031738707987) (lf 7896161310237346398232) (lf 50031738707987) (lf 50031738707987)) (node (lf 13758931139) (lf 8265096220299510841420) (lf 13758931139) (lf 13758931139)) (node (lf 57731139018789) (lf 138001460543550) (lf 57731139018789) (lf 57731139018789)) (lf 3440941))) (node (node (node (lf 10000375941) (lf 3539313) (lf 10000375941) (lf 10000375941)) (node (lf 12148056197) (lf 8855392004271011168284) (lf 12148056197) (lf 12148056197)) (node (lf 7449747535) (lf 1035951066443415642) (lf 7449747535) (lf 7449747535)) (node (lf 16175177933) (lf 8560289126291302236172) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187857) (lf 1035926877187244043) (lf 1187857) (lf 1187857)) (node (lf 130303739076749) (lf 1035922479141044268) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641470535) (lf 1130522262853320712) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023603) (lf 8781623047872106397734) (lf 2023603) (lf 2023603))) (node (node (lf 47830836387863) (lf 7895909108658213191704) (lf 47830836387863) (lf 47830836387863)) (node (lf 135252682358934) (lf 8634085131775761973300) (lf 135252682358934) (lf 135252682358934)) (node (lf 69825498701903) (lf 137999447277600) (lf 69825498701903) (lf 69825498701903)) (lf 3178761)) (node (node (lf 1946378261) (lf 963853891597418520) (lf 1946378261) (lf 1946378261)) (node (lf 12027664488512300269574) (lf 8486511192379956658252) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029942616103) (lf 138004279394374) (lf 61029942616103) (lf 61029942616103)) (lf 3359035))) (node (node (node (lf 9739988966106397196292) (lf 3408255) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 8412724189696705167388) (lf 11208532105) (lf 11208532105)) (node (lf 62128917192721) (lf 128651317035098) (lf 62128917192721) (lf 62128917192721)) (node (lf 110620845065368920025317422) (lf 8560226080294565445652) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456905) (lf 963886877550231636) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 8855473077860397006892) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 1130517865075179532) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800679) (lf 8781650085962545086532) (lf 8523800679) (lf 8523800679))) (node (node (lf 48930482233367) (lf 8412490000317058220056) (lf 48930482233367) (lf 48930482233367)) (node (lf 1126004372998078634) (lf 9150666023434607001652) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510338129) (lf 1130534359360454692) (lf 6510338129) (lf 6510338129)) (lf 3178773)) (node (node (lf 2080595991) (lf 1026904286380720152) (lf 2080595991) (lf 2080595991)) (node (lf 118761216049288) (lf 8855401042256591503444) (lf 118761216049288) (lf 118761216049288)) (node (lf 1108013067185963174) (lf 1130534363252768862) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3260743)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 15100813457) (lf 8412526031313100505116) (lf 15100813457) (lf 15100813457)) (node (lf 1053955576194228418) (lf 8634112170965712289876) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16175145189) (lf 8191102041038283653128) (lf 16175145189) (lf 16175145189))) (node (node (lf 112710479126669) (lf 83571944439832) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827831861283) (lf 810742496966901804) (lf 58827831861283) (lf 58827831861283)) (node (lf 132506252353681) (lf 8855473108646722584676) (lf 132506252353681) (lf 132506252353681)) (node (lf 1657386792661942320) (lf 8781397859094644441110) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1220629) (lf 136348502523994) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 8633995059783214399540) (lf 3959857203) (lf 3959857203)) (node (lf 123709622493337) (lf 1130496975025029142) (lf 123709622493337) (lf 123709622493337)) (lf 2105595)) (node (node (lf 720660063086346376) (lf 8633913979596758794264) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 5033730115) (lf 102263037837370) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 1130531061228175402) (lf 7181492323) (lf 7181492323)) (lf 3227941))) (node (node (node (lf 1409359877) (lf 3457387) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 8265060165114212745244) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323589) (lf 8486511197877514797142) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407411962059) (lf 7674512144379207122956) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 253963) (lf 1035922479140667403) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 8265096202707324796972) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530389) (lf 1130484879457419272) (lf 119311307530389) (lf 119311307530389)) (node (lf 974947) (lf 8560289133987883630618) (lf 974947) (lf 974947))) (node (node (lf 117110136316053) (lf 1080990361923141643) (lf 117110136316053) (lf 117110136316053)) (node (lf 134152566751380) (lf 8855401024664405458996) (lf 134152566751380) (lf 134152566751380)) (node (lf 745549) (lf 137999044624410) (lf 745549) (lf 745549)) (lf 2105569)) (node (node (lf 85232590957988797898440714) (lf 8486457120597125791768) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 125907840311491) (lf 8855392030659290234956) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 1130525565012131902) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244337))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 8265105201110486532124) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989319) (lf 123153758814298) (lf 6375989319) (lf 6375989319)) (node (lf 15906480301) (lf 6124994653782087483412) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 1116991672695062580) (lf 5435957261) (lf 5435957261)) (node (lf 1062944631225090188) (lf 94566456442924) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110881943) (lf 1103463281961631756) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859795) (lf 8191327239711350259754) (lf 1859795) (lf 1859795))) (node (node (lf 10256777031044749778950) (lf 8486204919017992585240) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8120606745) (lf 8486529193584326639668) (lf 8120606745) (lf 8120606745)) (node (lf 69825364418591) (lf 1130531060557086752) (lf 69825364418591) (lf 69825364418591)) (lf 3293449)) (node (node (lf 88521223397517) (lf 1053925882802683928) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768159698950) (lf 1008918475173527628) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 65428391780391) (lf 1130525565817438282) (lf 65428391780391) (lf 65428391780391)) (lf 3162431))) (node (node (node (lf 1188963496839159814) (lf 3539327) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15637733513) (lf 9150593952646429409308) (lf 15637733513) (lf 15637733513)) (node (lf 12396716473473078771728) (lf 8486529217773582450784) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192090831) (lf 8781695095570539806740) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14027202705) (lf 1035944469373550603) (lf 14027202705) (lf 14027202705)) (node (lf 1369155862660497452) (lf 9150638997438796218412) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 66526426882073) (lf 1130488178797658132) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130775) (lf 8781650089261079969866) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143619751945) (lf 774702707247513624) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823216705583) (lf 8486421110491804434490) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510288977) (lf 1130511269750145062) (lf 6510288977) (lf 6510288977)) (lf 3227927)) (node (node (lf 6375596055) (lf 1035911485635477528) (lf 6375596055) (lf 6375596055)) (node (lf 1044953874766004360) (lf 1026937269984641108) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 62129454243941) (lf 5903624711100845686792) (lf 62129454243941) (lf 62129454243941)) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 9150395794262824747036) (lf 2885984291) (lf 2885984291)) (node (lf 128656552321218) (lf 8855491114249139077204) (lf 128656552321218) (lf 128656552321218)) (node (lf 1908965) (lf 8560289124092278980616) (lf 1908965) (lf 1908965))) (node (node (lf 112711552835717) (lf 963856091224653852) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884532267569981440010) (lf 9150395803058917769260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 1053967665586847844) (lf 6107603027) (lf 6107603027)) (node (lf 141303419363561) (lf 972859988790263830) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 46732801187861) (lf 1035951066443415563) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 954862083089530932) (lf 12148170915) (lf 12148170915)) (node (lf 16711950553) (lf 1130514567211335702) (lf 16711950553) (lf 16711950553)) (lf 2007277)) (node (node (lf 972865490711134344) (lf 918817892907712536) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 15235326147) (lf 8634112156672061128762) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 138000521019440) (lf 15369789603) (lf 15369789603)) (lf 3260711))) (node (node (node (lf 2483134469) (lf 3260783) (lf 2483134469) (lf 2483134469)) (node (lf 11611185315) (lf 9150503880653881835548) (lf 11611185315) (lf 11611185315)) (node (lf 936861435992506508) (lf 1008923972731666518) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9224444023324234498250) (lf 8781316788803793485836) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 385055) (lf 837768495797583924) (lf 385055) (lf 385055)) (node (lf 1351106279510458404) (lf 963864884297777196) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 9002984002601856041108) (lf 1130493675550572552) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023669) (lf 8560054952304818077732) (lf 2023669) (lf 2023669))) (node (node (lf 117110136283269) (lf 126452293746699) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819259543) (lf 1026919677798596660) (lf 12819259543) (lf 12819259543)) (node (lf 794653) (lf 1130525562596212762) (lf 794653) (lf 794653)) (lf 3219847)) (node (node (lf 10470252690) (lf 954846692342661144) (lf 10470252690) (lf 10470252690)) (node (lf 15369674949) (lf 1008918473160212556) (lf 15369674949) (lf 15369674949)) (node (lf 130307497435301) (lf 1130517868833275972) (lf 130307497435301) (lf 130307497435301)) (lf 3375413))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (node (lf 1324114368157466630) (lf 9150548916650155622428) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14966989007) (lf 1117018059967332442) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574827) (lf 8559964871516177481748) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288604689) (lf 1008908580172857402) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 9150593961442522431532) (lf 4228259887) (lf 4228259887)) (node (lf 1108007568621101266) (lf 1130491476795719692) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2040053) (lf 8781695107665167712298) (lf 2040053) (lf 2040053))) (node (node (lf 14429642899) (lf 702645113209454616) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1026919679543509044) (lf 1531963) (lf 1531963)) (node (lf 123710025162959) (lf 1130500274499485732) (lf 123710025162959) (lf 123710025162959)) (lf 3244301)) (node (node (lf 87971467575444) (lf 8412724187497681911832) (lf 87971467575444) (lf 87971467575444)) (node (lf 15638143173) (lf 8855473095452583051340) (lf 15638143173) (lf 15638143173)) (node (lf 131407277777123) (lf 1130525566220091472) (lf 131407277777123) (lf 131407277777123)) (lf 3350935))) (node (node (node (lf 1187977) (lf 774702707851493400) (lf 1187977) (lf 1187977)) (node (lf 15637815433) (lf 8855464061865049227292) (lf 15637815433) (lf 15637815433)) (node (lf 15101206735) (lf 1026943868799320160) (lf 15101206735) (lf 15101206735)) (node (lf 131957436268774) (lf 6125039690877872898070) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1812111379) (lf 117656804606038) (lf 1812111379) (lf 1812111379)) (node (lf 1369155862660481040) (lf 1116987274044571692) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 66526963769369) (lf 1130496974890811412) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023639) (lf 8560289168072744091736) (lf 2023639) (lf 2023639))) (node (node (lf 2214797321) (lf 8264952076524132401176) (lf 2214797321) (lf 2214797321)) (node (lf 1432213954964602910) (lf 8265096210403906191418) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 123710025179297) (lf 1130522264866586662) (lf 123710025179297) (lf 123710025179297)) (lf 3162395)) (node (node (lf 53328528777233) (lf 1080947481909264408) (lf 53328528777233) (lf 53328528777233)) (node (lf 58829040083011) (lf 1117009263874228308) (lf 58829040083011) (lf 58829040083011)) (node (lf 1621357445551800420) (lf 5903633718300100444168) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3342667))))) (node (node (node (node (node (lf 155653) (lf 3293521) (lf 155653) (lf 155653)) (node (lf 123705863938201) (lf 774704903854850076) (lf 123705863938201) (lf 123705863938201)) (node (lf 99740291179273090748661770) (lf 8855446078252865290324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257893) (lf 7969669054559328321544) (lf 15638257893) (lf 15638257893))) (node (node (lf 614411) (lf 83571944144920) (lf 614411) (lf 614411)) (node (lf 127555161325704) (lf 9150620974244193681436) (lf 127555161325704) (lf 127555161325704)) (node (lf 14027432081) (lf 8855491120846208843872) (lf 14027432081) (lf 14027432081)) (node (lf 1974385) (lf 738672806958759958) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 1080981567373705302) (lf 14161191059) (lf 14161191059)) (node (lf 16174686381) (lf 9150422829054728552500) (lf 16174686381) (lf 16174686381)) (node (lf 15101272279) (lf 1130517865612050452) (lf 15101272279) (lf 15101272279)) (lf 141303956185305)) (node (node (lf 84122774184073) (lf 9150395792063801491480) (lf 84122774184073) (lf 84122774184073)) (node (lf 12752126112) (lf 963872583295090746) (lf 12752126112) (lf 12752126112)) (node (lf 1013431976446263456) (lf 1130507971483648042) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3178785))) (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 837755298638151708) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 1117009264277127252) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 6124985642184786214924) (lf 1925227) (lf 1925227))) (node (node (lf 918828892453732493) (lf 1026906486007955484) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1053944578930204834) (lf 7822338316140471222316) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14430134467) (lf 9150666050922397696102) (lf 14430134467) (lf 14430134467)) (node (lf 141303419314385) (lf 8560262110191096102934) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 99516339626131) (lf 1035953265466703883) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824099) (lf 8855392017465150701620) (lf 12550824099) (lf 12550824099)) (node (lf 6376087579) (lf 1130491477735243802) (lf 6376087579) (lf 6376087579)) (lf 1720444884563509310)) (node (node (lf 50029725442067) (lf 8855355973274968883224) (lf 50029725442067) (lf 50029725442067)) (node (lf 55531042086981) (lf 1053944575842664506) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442787) (lf 1130531061630828592) (lf 15772442787) (lf 15772442787)) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3441009) (lf 10000343173) (lf 10000343173)) (node (lf 12148121765) (lf 8412670146501176623132) (lf 12148121765) (lf 12148121765)) (node (lf 5436465227) (lf 9150666042126304673878) (lf 5436465227) (lf 5436465227)) (node (lf 15906726093) (lf 8781532961585907662860) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695889) (lf 1008905281637974068) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 963864886713696300) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 137997836664840) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056439) (lf 999890383050162214) (lf 2056439) (lf 2056439))) (node (node (lf 7822230220957683957892) (lf 6641530511643681980440) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16577257623) (lf 98964502954036) (lf 16577257623) (lf 16577257623)) (node (lf 53332690034775) (lf 1130496975696117792) (lf 53332690034775) (lf 53332690034775)) (lf 3350935)) (node (node (lf 18143888236565) (lf 8634040080386325397528) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182341) (lf 1117004865827717196) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041038983332) (lf 138002668585030) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178809))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 1892519) (lf 1080949679992815644) (lf 1892519) (lf 1892519)) (node (lf 1071978771065200842) (lf 126452293746778) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 61030076833871) (lf 8560172037099036901396) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 11879456909) (lf 112159246467148) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 9150611975841031946284) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568553951382) (lf 1130507969470382092) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523817079) (lf 8560289146082511536176) (lf 8523817079) (lf 8523817079))) (node (node (lf 1677910037) (lf 7895981166252251250712) (lf 1677910037) (lf 1677910037)) (node (lf 1414164371814563866) (lf 8855491096656953032756) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14967029966) (lf 1130522264732368932) (lf 14967029966) (lf 14967029966)) (lf 3260687)) (node (node (lf 2214846487) (lf 1008889887871205400) (lf 2214846487) (lf 2214846487)) (node (lf 15638077577) (lf 8412679184486756958292) (lf 15638077577) (lf 15638077577)) (node (lf 1108016365787996386) (lf 1130531064315183192) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3162439)))) (node (node (node (node (lf 286731) (lf 3391835) (lf 286731) (lf 286731)) (node (lf 10805780625) (lf 7822230220953321111580) (lf 10805780625) (lf 10805780625)) (node (lf 129206509478091) (lf 8634103163766457532500) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175145191) (lf 7969714090555602108424) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000834017446539126980612) (lf 1035911484024225803) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32438613270563) (lf 9150666010240467468316) (lf 32438613270563) (lf 32438613270563)) (node (lf 16175079633) (lf 1080987064327864416) (lf 16175079633) (lf 16175079633)) (node (lf 62129454063665) (lf 7969741119849947774998) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 123154362794074) (lf 12013756563) (lf 12013756563)) (node (lf 16174686353) (lf 8265060178308352278580) (lf 16174686353) (lf 16174686353)) (node (lf 136903762043033) (lf 1130491477466808342) (lf 136903762043033) (lf 136903762043033)) (lf 1153058410180968664)) (node (node (lf 119307280507017) (lf 837753099614896152) (lf 119307280507017) (lf 119307280507017)) (node (lf 17181311136) (lf 1053944574500356154) (lf 17181311136) (lf 17181311136)) (node (lf 1859683) (lf 1130517867088445482) (lf 1859683) (lf 1859683)) (lf 3326241))) (node (node (node (lf 873787397950718084) (lf 3359083) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8338730055520019054755) (lf 7822338307344378200092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082885) (lf 1117010363385856086) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630363545428901930) (lf 7231790286609372577804) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 253969) (lf 85770967695388) (lf 253969) (lf 253969)) (node (lf 128655344099490) (lf 9150503889449974857772) (lf 128655344099490) (lf 128655344099490)) (node (lf 5973385285) (lf 1117021358905032810) (lf 5973385285) (lf 5973385285)) (node (lf 9445818464107209818288) (lf 8191210137324945391642) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 99516339658901) (lf 1053968765702455398) (lf 99516339658901) (lf 99516339658901)) (node (lf 1387137825643986964) (lf 8265105214304626065460) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12765570287405265141786) (lf 1130500273828397082) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 2105593)) (node (node (lf 85231410240267290920763402) (lf 954846689926742040) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14295802051) (lf 8412670172889455689804) (lf 14295802051) (lf 14295802051)) (node (lf 1603338648727339076) (lf 1130514569895690302) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3522861))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (node (lf 15369412773) (lf 9150539909450900865052) (lf 15369412773) (lf 15369412773)) (node (lf 5302214727) (lf 1053965465221333082) (lf 5302214727) (lf 5302214727)) (node (lf 16175177901) (lf 8781650055176219508748) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140957193) (lf 1053941277911760948) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 1053936877918961708) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641372183) (lf 1130525561388253192) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056419) (lf 8781650069469870669862) (lf 2056419) (lf 2056419))) (node (node (lf 10256524826167014998022) (lf 702645110793535512) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 135251876954262) (lf 8855446060660679245876) (lf 135251876954262) (lf 135251876954262)) (node (lf 69825498701855) (lf 1130514567882424352) (lf 69825498701855) (lf 69825498701855)) (lf 3211529)) (node (node (lf 18143888187405) (lf 1008889885857890328) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736546106338197510) (lf 8634085144969901506636) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273252903) (lf 138004682096710) (lf 57731273252903) (lf 57731273252903)) (lf 3391803))) (node (node (node (lf 9739988966106397196292) (lf 3441023) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 8486511165991677591580) (lf 15637733541) (lf 15637733541)) (node (lf 12396644407632502292496) (lf 1117024657037197402) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 110621361578709332567638062) (lf 8191327227616722354196) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14026940553) (lf 1008922873824018516) (lf 14026940553) (lf 14026940553)) (node (lf 62125695688749) (lf 9150620983040286703660) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106603545) (lf 1130525561656688652) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523800663) (lf 999917870841004102) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677910025) (lf 8486276976612030644248) (lf 1677910025) (lf 1677910025)) (node (lf 1126004372998078618) (lf 1080962875072053300) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338081) (lf 1130496976098770982) (lf 6510338081) (lf 6510338081)) (lf 3195157)) (node (node (lf 4228112411) (lf 8634112137980363456536) (lf 4228112411) (lf 4228112411)) (node (lf 127557309071496) (lf 9150548947436481200212) (lf 127557309071496) (lf 127557309071496)) (node (lf 1108016365787996326) (lf 1130534363923857512) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3293511)))) (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 1008894837687255184) (lf 8486313007608072929308) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 113263389532354) (lf 8855473099850629562452) (lf 113263389532354) (lf 113263389532354)) (node (lf 16175145189) (lf 999873890375745544) (lf 16175145189) (lf 16175145189))) (node (node (lf 112711552868493) (lf 810733703893778460) (lf 112711552868493) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 8264952087519248678956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8855446076609906966672) (lf 9150621013826612281444) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1657386792259289136) (lf 765694404723032086) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 29139004497941) (lf 9060728922) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959840787) (lf 8855355988668131672116) (lf 3959840787) (lf 3959840787)) (node (lf 16711885013) (lf 1130500273559961622) (lf 16711885013) (lf 16711885013)) (lf 2056429)) (node (node (lf 7969714099905612644488) (lf 8855274908481676066840) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 5033746499) (lf 8855446063959214129210) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 1130534359763107882) (lf 15504023779) (lf 15504023779)) (lf 3162407))) (node (node (node (lf 2483101701) (lf 3506539) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275589) (lf 8412634117704157593628) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912724033677) (lf 8634085150467459645526) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411962027) (lf 7969660049559096819724) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385035) (lf 1116987274648551468) (lf 385035) (lf 385035)) (node (lf 24741897609229) (lf 8412670155297269645356) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 1130485978969063432) (lf 119311307415701) (lf 119311307415701)) (node (lf 811091) (lf 8781650062872800903194) (lf 811091) (lf 811091))) (node (node (lf 99516339626117) (lf 1117019160485757030) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098977826827436180) (lf 9150548929844295155764) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 745501) (lf 1130514567479771162) (lf 745501) (lf 745501)) (lf 3162371)) (node (node (lf 85232590957989897410068490) (lf 8634031073187070640152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182403) (lf 9150539935839179931724) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727093284) (lf 1130531062570352702) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3260721))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 8412679153700431380508) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 1035953265466703962) (lf 7449731143) (lf 7449731143)) (node (lf 8855504637150434525356) (lf 675621312663830548) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2214731785) (lf 1116991671687872523) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693858444) (lf 8412724198492798189612) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804250415255) (lf 1130484879725854732) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859763) (lf 8560262121186212380714) (lf 1859763) (lf 1859763))) (node (node (lf 10256777031044682629126) (lf 8633778871607937433624) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 20938391576) (lf 8634103146174271488052) (lf 20938391576) (lf 20938391576)) (node (lf 105785658228184424664121374) (lf 1130534359092019232) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326217)) (node (node (lf 86322065875085) (lf 1080947480969560088) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564335813) (lf 8486529206778466173004) (lf 14564335813) (lf 14564335813)) (node (lf 61029808136231) (lf 1130531063375659082) (lf 61029808136231) (lf 61029808136231)) (lf 3244351))) (node (node (node (lf 10268778629) (lf 123154362793995) (lf 10268778629) (lf 10268778629)) (node (lf 11879620745) (lf 1008892086894460956) (lf 11879620745) (lf 11879620745)) (node (lf 14027448525) (lf 8634103170363527299168) (lf 14027448525) (lf 14027448525)) (node (lf 132507192058063) (lf 5903651740395191353366) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7674638256168252833928) (lf 1080980467862077524) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124826914795126800) (lf 1053936879261270060) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769429) (lf 1130491477332590612) (lf 66526963769429) (lf 66526963769429)) (node (lf 2040055) (lf 8560262142076933308496) (lf 2040055) (lf 2040055))) (node (node (lf 2214797333) (lf 7822230218754297856024) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705567) (lf 8633995063081749282874) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510223393) (lf 137999849930790) (lf 6510223393) (lf 6510223393)) (lf 3277079)) (node (node (lf 6375858207) (lf 8855491081263790243864) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 1035944469373599828) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 7969660047360073564168) (lf 66527500755045) (lf 66527500755045)) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 810733703289798684) (lf 2886000675) (lf 2886000675)) (node (lf 128656686538946) (lf 9150639019429028773972) (lf 128656686538946) (lf 128656686538946)) (node (lf 16712081641) (lf 5534689831825006821388) (lf 16712081641) (lf 16712081641))) (node (node (lf 112711552966797) (lf 85770967400476) (lf 112711552966797) (lf 112711552966797)) (node (lf 102815948431523) (lf 810742499382820908) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107619411) (lf 9150666049822886068324) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074449) (lf 999881586957139990) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 83417800140907063963435012) (lf 1080987064931844192) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170899) (lf 8265096207105371308084) (lf 12148170899) (lf 12148170899)) (node (lf 15101272217) (lf 1130517865746268182) (lf 15101272217) (lf 15101272217)) (lf 140754267570412)) (node (node (lf 972865490711117960) (lf 8265060162915189489688) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 14161633475) (lf 8855473085556978401338) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 1130514568956166192) (lf 15772475619) (lf 15772475619)) (lf 3309863))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 12148056227) (lf 918820094346887196) (lf 12148056227) (lf 12148056227)) (node (lf 1062963875027697804) (lf 9150611998930776129622) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9224444023324234498218) (lf 8559964867118130970636) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 647199) (lf 918833289090400308) (lf 647199) (lf 647199)) (node (lf 1351106279510458380) (lf 8265105209906579554348) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1098995421161226388) (lf 1130494775062216712) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056437) (lf 8560081973902582349860) (lf 2056437) (lf 2056437))) (node (node (lf 6641530511650192507012) (lf 1117024658043895920) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12013854871) (lf 1035926877187555380) (lf 12013854871) (lf 12013854871)) (node (lf 696397) (lf 1130531060154433562) (lf 696397) (lf 696397)) (lf 3227907)) (node (node (lf 12483526811) (lf 963853889181499416) (lf 12483526811) (lf 12483526811)) (node (lf 14295801989) (lf 1026932871938129996) (lf 14295801989) (lf 14295801989)) (node (lf 9003074085041039229124) (lf 1130522266879852612) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391797))) (node (node (node (lf 188423) (lf 3473785) (lf 188423) (lf 188423)) (node (lf 1324114368627269638) (lf 1008892084881145884) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 16040730831) (lf 125352782102618) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574823) (lf 8560027921910960783380) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436088337) (lf 1053944574500093959) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 1008900882987483180) (lf 7449485359) (lf 7449485359)) (node (lf 999917878962176150) (lf 1130493675819008012) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2007269) (lf 7969930285327948841008) (lf 2007269) (lf 2007269))) (node (node (lf 963853893275631750) (lf 6641602569237720039448) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638576050203) (lf 8634112153373526245428) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269340878) (lf 1130507971080994852) (lf 123160269340878) (lf 123160269340878)) (lf 3326221)) (node (node (lf 87971467575436) (lf 8486511163792654336024) (lf 87971467575436) (lf 87971467575436)) (node (lf 14564237449) (lf 9150621000632472748108) (lf 14564237449) (lf 14564237449)) (node (lf 128108608643239) (lf 1130531063778312272) (lf 128108608643239) (lf 128108608643239)) (lf 3547567))) (node (node (node (lf 1253513) (lf 810731504870522904) (lf 1253513) (lf 1253513)) (node (lf 96768164659336) (lf 9150611967044938924060) (lf 96768164659336) (lf 96768164659336)) (node (lf 16174948559) (lf 8634112177562782056544) (lf 16174948559) (lf 16174948559)) (node (lf 1080995317913796814) (lf 720658408449245206) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1812127763) (lf 1008923973335646294) (lf 1812127763) (lf 1812127763)) (node (lf 1450157) (lf 837768492777685044) (lf 1450157) (lf 1450157)) (node (lf 123709622509781) (lf 1130500273425743892) (lf 123709622509781) (lf 123709622509781)) (node (lf 2039929) (lf 8781650096957661364312) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233353) (lf 8412526029114077249560) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564859) (lf 8855392020763685584954) (lf 1564859) (lf 1564859)) (node (lf 123710025113761) (lf 1130525563401519142) (lf 123710025113761) (lf 123710025113761)) (lf 3195163)) (node (node (lf 10625473221738958618640) (lf 1116976278928293912) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 58829979623499) (lf 116556688998484) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621361843598311524) (lf 6124994647185017716744) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3178833))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 286725) (lf 286725)) (node (lf 10805813393) (lf 8264916049926136627228) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385855918090) (lf 9150593983432754987092) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15638257893) (lf 8191029983444245594120) (lf 15638257893) (lf 15638257893))) (node (node (lf 1155085) (lf 1008889888475185176) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 8855491083462813499420) (lf 1400875) (lf 1400875)) (node (lf 132506252353741) (lf 9150639026026098540640) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 7231871356900223533078) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403111059) (lf 1117010364392734806) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 837768495193604148) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930391) (lf 1103509461987557396) (lf 136904298930391) (lf 136904298930391)) (lf 9445854497302812360920)) (node (node (lf 119307280507029) (lf 810731504266543128) (lf 119307280507029) (lf 119307280507029)) (node (lf 17181425840) (lf 1008908577555562554) (lf 17181425840) (lf 17181425840)) (node (lf 1153045214564909216) (lf 1130511270018580522) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3244321))) (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 8264979100320919928860) (lf 11476983971) (lf 11476983971)) (node (lf 5167996997) (lf 1008923970718351446) (lf 5167996997) (lf 5167996997)) (node (lf 61030076604459) (lf 6272559594774731063308) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 918828892453707908) (lf 1035913685262712860) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 128654404575394) (lf 918828888023990316) (lf 128654404575394) (lf 128654404575394)) (node (lf 14430134419) (lf 1080990362862747750) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107210014928) (lf 8560289131788860375062) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 117108525670547) (lf 1080989263955099748) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 9150539922645040398388) (lf 12550824083) (lf 12550824083)) (node (lf 6107521051) (lf 1130493676758532122) (lf 6107521051) (lf 6107521051)) (lf 1720444884026638398)) (node (node (lf 50031738724379) (lf 9150503878454858579992) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953868503918561476612) (lf 1080966173606936634) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8634112179769926238370) (lf 1130534360165761072) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375405))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (node (lf 11611185285) (lf 8486457122796149047324) (lf 11611185285) (lf 11611185285)) (node (lf 5436465223) (lf 1080981566769725526) (lf 5436465223) (lf 5436465223)) (node (lf 15906726061) (lf 8191327223218675843084) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695879) (lf 1026919680147488820) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 1008900880974168108) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775720983) (lf 1130514566271811592) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 8191327237512327004198) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957885309060) (lf 6862891440528599253016) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 104465551376534) (lf 8412724202890844700724) (lf 104465551376534) (lf 104465551376534)) (node (lf 69825498701915) (lf 1130500274231050272) (lf 69825498701915) (lf 69825498701915)) (lf 3482023)) (node (node (lf 18143888236557) (lf 8855401009271242670104) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172895966150788) (lf 112158642487372) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 138003205521478) (lf 1892455) (lf 1892455)) (lf 3277113))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 1116978477548650524) (lf 15503515811) (lf 15503515811)) (node (lf 1712209) (lf 1080992560946430042) (lf 1712209) (lf 1712209)) (node (lf 69826438324303) (lf 999880487445512212) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14026940557) (lf 1026932874287022156) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 1026915281496997932) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 137998105100300) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 8781650074967428808752) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768329) (lf 774702704831594520) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276699) (lf 9150639001836842729524) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 1130525563267301412) (lf 1843297) (lf 1843297)) (lf 3293455)) (node (node (lf 4228128799) (lf 8486529178191163850776) (lf 4228128799) (lf 4228128799)) (node (lf 15638143113) (lf 8486466160781729382484) (lf 15638143113) (lf 15638143113)) (node (lf 9076870068535266394278) (lf 1130534362850115672) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211591)))) (node (node (node (node (lf 548875) (lf 3490139) (lf 548875) (lf 548875)) (node (lf 123705863905425) (lf 810733700873879580) (lf 123705863905425) (lf 123705863905425)) (node (lf 129206375243971) (lf 8855464092651374805076) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712016103) (lf 8191075019440519381000) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000834017453136398098442) (lf 1080947482513244184) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 58827831877675) (lf 1080949680932519964) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101206673) (lf 1117015861346893920) (lf 15101206673) (lf 15101206673)) (node (lf 1657386792662138960) (lf 8191102048734865047574) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14161240211) (lf 126452897726554) (lf 14161240211) (lf 14161240211)) (node (lf 16174686353) (lf 8412634130898297126964) (lf 16174686353) (lf 16174686353)) (node (lf 15101272277) (lf 1130493676490096662) (lf 15101272277) (lf 15101272277)) (lf 2056427)) (node (node (lf 119307817394325) (lf 8264979098121896673304) (lf 119307817394325) (lf 119307817394325)) (node (lf 1597507) (lf 1080966172667232314) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 1130522265135022122) (lf 6913040483) (lf 6913040483)) (lf 3178789))) (node (node (node (lf 1089541) (lf 3391851) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 7896125283639350624284) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 117656200626262) (lf 114912724082829) (lf 114912724082829)) (node (lf 1630361895557480490) (lf 666609715362562060) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385041) (lf 94564040146951) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 7896161321232462676012) (lf 1417261) (lf 1417261)) (node (lf 5973385237) (lf 1117024657439916144) (lf 5973385237) (lf 5973385237)) (node (lf 9445818464106941382832) (lf 8781559990880253329434) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 117108525703317) (lf 1053968763756265483) (lf 117108525703317) (lf 117108525703317)) (node (lf 99517816152213) (lf 8412679166894570913844) (lf 99517816152213) (lf 99517816152213)) (node (lf 794715) (lf 1130507970409906202) (lf 794715) (lf 794715)) (lf 17248952545)) (node (node (lf 85232590831888008332066826) (lf 8265096191712208519192) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369543875) (lf 8486457149184428113996) (lf 15369543875) (lf 15369543875)) (node (lf 1603338648727339044) (lf 1130517868430622782) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (node (lf 15369281669) (lf 954848891365916700) (lf 15369281669) (lf 15369281669)) (node (lf 6375989323) (lf 1080987063388209242) (lf 6375989323) (lf 6375989323)) (node (lf 15906676941) (lf 8781695091172493295628) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 1080962875676033076) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907620) (lf 1080958476085837868) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151126) (lf 1130531058946473992) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 8560081977201117233194) (lf 2056403) (lf 2056403))) (node (node (lf 84023517438318590189256710) (lf 8264843990133075312664) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135252682260630) (lf 9150593965840568942644) (lf 135252682260630) (lf 135252682260630)) (node (lf 69825364451415) (lf 1130517866417356832) (lf 69825364451415) (lf 69825364451415)) (lf 3227913)) (node (node (lf 1946329101) (lf 1026904284635807768) (lf 1946329101) (lf 1946329101)) (node (lf 12027736550504384708614) (lf 8855446073854818779212) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61029808365639) (lf 1130517869235929162) (lf 61029808365639) (lf 61029808365639)) (lf 3473723))) (node (node (node (lf 1188959098322862084) (lf 3473791) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879637129) (lf 8634085118581622439964) (lf 11879637129) (lf 11879637129)) (node (lf 12396716465226540220432) (lf 131949851967578) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 110621361578709332299202606) (lf 8560262109091584475156) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879587985) (lf 1026937272333533268) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672337) (lf 1035922480751755308) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769431) (lf 1130534357749841932) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 1044957166320730182) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945346057) (lf 8633850929201975492632) (lf 48929945346057) (lf 48929945346057)) (node (lf 1126002723126591642) (lf 1116991672091082804) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690018385) (lf 1130500274633703462) (lf 53332690018385) (lf 53332690018385)) (lf 3162391)) (node (node (lf 6375596059) (lf 8855473066865280729112) (lf 6375596059) (lf 6375596059)) (node (lf 127557845942408) (lf 963886876946251860) (lf 127557845942408) (lf 127557845942408)) (node (lf 1108016365720846502) (lf 5460866824533992112136) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 8633886960198017777692) (lf 1335331) (lf 1335331)) (node (lf 1053955576194228418) (lf 9150621005030519259220) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16712016101) (lf 8191327221019652587528) (lf 16712016101) (lf 16712016101))) (node (node (lf 95118293049477) (lf 918820094950866972) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 8486313016404165951532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 1035953267077333092) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 792716002487304214) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46731190542357) (lf 1026943869403299936) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482931) (lf 918833288486420532) (lf 1482931) (lf 1482931)) (node (lf 14564368537) (lf 1130507970141470742) (lf 14564368537) (lf 14564368537)) (lf 2105589)) (node (node (lf 972865490711134356) (lf 7822338305145354944536) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 13624713411) (lf 9150593969139103825978) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 1130507971886301232) (lf 15772459235) (lf 15772459235)) (lf 3211559))) (node (node (node (lf 4630585349) (lf 3539307) (lf 4630585349) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 8633995046589074866204) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 130305886822541) (lf 8855446079352376918102) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407411765419) (lf 8191020978444014092300) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253959) (lf 94566456066055) (lf 253959) (lf 253959)) (node (lf 26941055082509) (lf 9150539918246993887276) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098997070630109380) (lf 1130488177992351752) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 811059) (lf 8560262115688654241824) (lf 811059) (lf 811059))) (node (node (lf 117108525670533) (lf 1117019159478976523) (lf 117108525670533) (lf 117108525670533)) (node (lf 134152566636692) (lf 963869284760207412) (lf 134152566636692) (lf 134152566636692)) (node (lf 794709) (lf 1130517866014703642) (lf 794709) (lf 794709)) (lf 3187075)) (node (node (lf 102814874558611) (lf 8855392002071987912728) (lf 102814874558611) (lf 102814874558611)) (node (lf 14295867589) (lf 954875279644983372) (lf 14295867589) (lf 14295867589)) (node (lf 130307497681061) (lf 1130534361105285182) (lf 130307497681061) (lf 130307497681061)) (lf 3309873))) (node (node (node (lf 7231862348606289805445) (lf 3408249) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1324083581831888902) (lf 8634040082585348653084) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 7449862223) (lf 1053967664244621402) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 7969669061156398088212) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 98965107228724) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 8486511174787770613804) (lf 3288719403) (lf 3288719403)) (node (lf 122609976631447) (lf 1130485979237498892) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 8781623050071129653290) (lf 1728691) (lf 1728691))) (node (node (lf 10268893331) (lf 8855139800492854706200) (lf 10268893331) (lf 10268893331)) (node (lf 20938948660) (lf 8855464075059188760628) (lf 20938948660) (lf 20938948660)) (node (lf 105785658228184424395685918) (lf 1130494776941264932) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3178765)) (node (node (lf 88521223348365) (lf 1116976278525394968) (lf 88521223348365) (lf 88521223348365)) (node (lf 15638077637) (lf 8855464088253328293964) (lf 15638077637) (lf 15638077637)) (node (lf 108203214782563847118798918) (lf 1130534361910591562) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277119))) (node (node (node (lf 1122437) (lf 126452897726475) (lf 1122437) (lf 1122437)) (node (lf 15637815461) (lf 8486529180390187106332) (lf 15637815461) (lf 15637815461)) (node (lf 123709085573325) (lf 8855464099248444571744) (lf 123709085573325) (lf 123709085573325)) (node (lf 131407411994831) (lf 7010456384819777716246) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1204243) (lf 1117009264881107028) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 9150666019036560490540) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287332377) (lf 1130493676355878932) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577781975) (lf 8781623070961850581072) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677893641) (lf 7896017195049270280216) (lf 1677893641) (lf 1677893641)) (node (lf 1432179320012783646) (lf 918836587021303866) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 53332287299617) (lf 1130514568285077542) (lf 53332287299617) (lf 53332287299617)) (lf 3293463)) (node (node (lf 1318945) (lf 1053925884144992280) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 1053958868151517268) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642343) (lf 8559955857719852957704) (lf 66528037642343) (lf 66528037642343)) (lf 3260747)))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 7527109337371195686940) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 1053958869493825620) (lf 1679437) (lf 1679437)) (node (lf 16712081641) (lf 5682263784414951669772) (lf 16712081641) (lf 16712081641))) (node (node (lf 774704907479523460) (lf 1008892084880637959) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129204227498147) (lf 837764094731173932) (lf 129204227498147) (lf 129204227498147)) (node (lf 14430150867) (lf 1117018060370149476) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074417) (lf 1044917583901933590) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 86321931657363) (lf 1117015861950873696) (lf 86321931657363) (lf 86321931657363)) (node (lf 1532083) (lf 8412670159695316156468) (lf 1532083) (lf 1532083)) (node (lf 16711884953) (lf 1130525562327777302) (lf 16711884953) (lf 16711884953)) (lf 69826438225983)) (node (node (lf 1269787) (lf 8412634115505134338072) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 9150620990736868098106) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 1130517867491098672) (lf 15504007363) (lf 15504007363)) (lf 3326247))) (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (node (lf 15369281699) (lf 7896161312436369653788) (lf 15369281699) (lf 15369281699)) (node (lf 1062962225558880396) (lf 9150621006130030886998) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224435015574619766954) (lf 8560027917512914272268) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 647215) (lf 954862086109429812) (lf 647215) (lf 647215)) (node (lf 1351104630041640972) (lf 8412679162496524402732) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1098997070629994644) (lf 1130496974085505032) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2007267) (lf 8560262117887677497380) (lf 2007267) (lf 2007267))) (node (node (lf 7822122132367603810436) (lf 131950456062064) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819161239) (lf 1053941275965472820) (lf 12819161239) (lf 12819161239)) (node (lf 696349) (lf 1130534358689366042) (lf 696349) (lf 696349)) (lf 3252619)) (node (node (lf 102265051635858) (lf 8265105198911463276568) (lf 102265051635858) (lf 102265051635858)) (node (lf 15369543813) (lf 1035940071327088716) (lf 15369543813) (lf 15369543813)) (node (lf 9003074085041039229092) (lf 1130531062973005892) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424565))) (node (node (node (lf 319495) (lf 3539321) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 1026906483659063324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966972619) (lf 1053968763756265562) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574799) (lf 8560036929110215540756) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5436219409) (lf 1053944576446644282) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 8486529189186280128556) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571222) (lf 1130494775330652172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007253) (lf 8191327243009885143088) (lf 2007253) (lf 2007253))) (node (node (lf 1253401) (lf 6862963498122637312024) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 8855473082258443518004) (lf 32439015923739) (lf 32439015923739)) (node (lf 15034212566) (lf 137999715713060) (lf 15034212566) (lf 15034212566)) (lf 3162383)) (node (node (lf 86321998758028) (lf 8634085116382599184408) (lf 86321998758028) (lf 86321998758028)) (node (lf 15637979273) (lf 9150666036628746534988) (lf 15637979273) (lf 15637979273)) (node (lf 131407277777063) (lf 1130534362313244752) (lf 131407277777063) (lf 131407277777063)) (lf 3178821))) (node (node (node (lf 106507) (lf 918817895927611416) (lf 106507) (lf 106507)) (node (lf 127555161342116) (lf 1026906485403975708) (lf 127555161342116) (lf 127555161342116)) (node (lf 132506252353743) (lf 8855473106447699329120) (lf 132506252353743) (lf 132506252353743)) (node (lf 131957436268750) (lf 7969714098252183502870) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10134659219) (lf 1008923970718318603) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 8264979113515059462196) (lf 11879686289) (lf 11879686289)) (node (lf 14564384981) (lf 1130507970007253012) (lf 14564384981) (lf 14564384981)) (node (lf 8121147481) (lf 8781695132953935151192) (lf 8121147481) (lf 8121147481))) (node (node (lf 5972959257) (lf 8486313005409049673752) (lf 5972959257) (lf 5972959257)) (node (lf 12819243169) (lf 9150539925943575281722) (lf 12819243169) (lf 12819243169)) (node (lf 123709622460577) (lf 1130531060959739942) (lf 123709622460577) (lf 123709622460577)) (lf 3244315)) (node (node (lf 10625756950164884652056) (lf 6641602571436743295004) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 58829979639883) (lf 8412724220483030745172) (lf 58829979639883) (lf 58829979639883)) (node (lf 1621361844068098150) (lf 6493929528659879837704) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3211601))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 548869) (lf 548869)) (node (lf 123705863938193) (lf 8412490002516081475612) (lf 123705863938193) (lf 123705863938193)) (node (lf 99740291233317385788735498) (lf 1008922873220038740) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803303) (lf 8559964864919107715080) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 80999653353768227677749252) (lf 1026904286984699928) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 9150638988642703196188) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709085556881) (lf 1053965466563592288) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913457) (lf 747680006213517334) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013723795) (lf 117656804900950) (lf 12013723795) (lf 12013723795)) (node (lf 1450129) (lf 7822338320538517733428) (lf 1450129) (lf 1450129)) (node (lf 123709622509721) (lf 1130534358286712852) (lf 123709622509721) (lf 123709622509721)) (lf 1153058410315284712)) (node (node (lf 88520954929289) (lf 7527109335172172431384) (lf 88520954929289) (lf 88520954929289)) (node (lf 17181425824) (lf 1026922976333479994) (lf 17181425824) (lf 17181425824)) (node (lf 1153045214564843680) (lf 138000118366250) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3277089))) (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 8412553052910864777244) (lf 12013887651) (lf 12013887651)) (node (lf 5167996941) (lf 1026938369496268886) (lf 5167996941) (lf 5167996941)) (node (lf 1630363545429098570) (lf 6493920523659648335884) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 139275) (lf 1035913683047514123) (lf 139275) (lf 139275)) (node (lf 128655344107691) (lf 8486421102795223040044) (lf 128655344107691) (lf 128655344107691)) (node (lf 1744981) (lf 1117019159881777254) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014896) (lf 8781650060673777647638) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 117110136283283) (lf 1117018060974129252) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 954862085505450036) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 1130494776270176282) (lf 52232909840411) (lf 52232909840411)) (lf 17249018097)) (node (node (lf 50031738740763) (lf 918817895323631640) (lf 50031738740763) (lf 50031738740763)) (node (lf 11953940561512599404548) (lf 954875277229064268) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 1130511271360757822) (lf 1876069) (lf 1876069)) (lf 3391789))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 15369347237) (lf 8634031075386093895708) (lf 15369347237) (lf 15369347237)) (node (lf 6376005711) (lf 1026943867054456922) (lf 6376005711) (lf 6376005711)) (node (lf 16175177957) (lf 8560262104693537964044) (lf 16175177957) (lf 16175177957))) (node (node (lf 13825605766) (lf 1035926879402246196) (lf 13825605766) (lf 13825605766)) (node (lf 97318390243469) (lf 1026915279752085548) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 1130517864806744072) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 8560262118987189125158) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 7822122132363240767512) (lf 1237015) (lf 1237015)) (node (lf 135252682358950) (lf 8486511179185817124916) (lf 135252682358950) (lf 135252682358950)) (node (lf 69825498701911) (lf 1130507970812559392) (lf 69825498701911) (lf 69825498701911)) (lf 3383707)) (node (node (lf 15944730714125) (lf 9150548914451132366872) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687948871) (lf 8412724216084984234060) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029942616135) (lf 138003608223814) (lf 61029942616135) (lf 61029942616135)) (lf 3309881))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 11879637157) (lf 85770363420700) (lf 11879637157) (lf 11879637157)) (node (lf 62128917192781) (lf 1117021358502264922) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324271) (lf 8560199058696801173524) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10805715081) (lf 1035940071326973963) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 8634112148975479734316) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 1130514566540247052) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 8560289153779092930622) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797335) (lf 8264916047727113371672) (lf 2214797335) (lf 2214797335)) (node (lf 105015911211163) (lf 1053941277307781172) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338137) (lf 1130531060825522212) (lf 6510338137) (lf 6510338137)) (lf 3326223)) (node (node (lf 6375612447) (lf 8855464059666025971736) (lf 6375612447) (lf 6375612447)) (node (lf 127557846040772) (lf 8634040113371674230868) (lf 127557846040772) (lf 127557846040772)) (node (lf 1071984270166999206) (lf 1130531064717836382) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 15100813465) (lf 8264952078723155656732) (lf 15100813465) (lf 15100813465)) (node (lf 129206509461699) (lf 9150611997831264501844) (lf 129206509461699) (lf 129206509461699)) (node (lf 1908967) (lf 8560009900915381501960) (lf 1908967) (lf 1908967))) (node (node (lf 95118293082253) (lf 1116976279532273688) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831894059) (lf 7822230229749414133804) (lf 58827831894059) (lf 58827831894059)) (node (lf 16174948497) (lf 8634112179761805312100) (lf 16174948497) (lf 16174948497)) (node (lf 1657386792662138928) (lf 8560036930209727168534) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7748434236364146507923) (lf 126450683035659) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 8486421107193269551156) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 1130494776001740822) (lf 136904298930389) (lf 136904298930389)) (lf 2056379)) (node (node (lf 119307817394313) (lf 8486340027006813945880) (lf 119307817394313) (lf 119307817394313)) (node (lf 4765294659) (lf 1116994970223067194) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 1130525563669954602) (lf 7181475939) (lf 7181475939)) (lf 3195173))) (node (node (node (lf 872488965) (lf 3441003) (lf 872488965) (lf 872488965)) (node (lf 55528894275619) (lf 918820091930968092) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713566560397) (lf 8412724221582542372950) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407546245291) (lf 7453151215494289850380) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 647185) (lf 94567060422700) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 954857685043019820) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704818709) (lf 1130480481410842632) (lf 5704818709) (lf 5704818709)) (node (lf 9445818463007429755056) (lf 8191327230915257237530) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 117108257235077) (lf 1080990363466727526) (lf 117108257235077) (lf 117108257235077)) (node (lf 134152566751396) (lf 8634040095779488186420) (lf 134152566751396) (lf 134152566751396)) (node (lf 745557) (lf 1130511268944838682) (lf 745557) (lf 745557)) (lf 2105585)) (node (node (lf 85232590957989897477251082) (lf 8412670144302153367576) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111747289283) (lf 8634031101774372962380) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134550210374361710628) (lf 1130522266477199422) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3211569))) (node (node (node (lf 11074183301) (lf 3424627) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436549) (lf 963856088204754972) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731147) (lf 1117015860944044122) (lf 7449731147) (lf 7449731147)) (node (lf 15906676909) (lf 5903633724897170210836) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 1116991671687872519) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907596) (lf 1116987273641672748) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311441748119) (lf 1130534357481406472) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056371) (lf 999892582073417770) (lf 2056371) (lf 2056371))) (node (node (lf 10256777027746147745798) (lf 8412417942723020161048) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107989973884518550) (lf 1008905281033994292) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 69825364418639) (lf 1130525562998865952) (lf 69825364418639) (lf 69825364418639)) (lf 3260681)) (node (node (lf 88521223397525) (lf 1035911484024766488) (lf 88521223397525) (lf 88521223397525)) (node (lf 12027736550504854511622) (lf 9150593979034708475980) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61029808365607) (lf 1130522267282505802) (lf 61029808365607) (lf 61029808365607)) (lf 3522875))) (node (node (node (lf 1188963496369373188) (lf 3506559) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15637815463) (lf 8855446047466539712540) (lf 15637815463) (lf 15637815463)) (node (lf 101553901350691461298487312) (lf 136347898544218) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 110621361574202983892762670) (lf 8560289130689348747284) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14027071633) (lf 1035944471588290644) (lf 14027071633) (lf 14027071633)) (node (lf 1369121227842879504) (lf 8855491092258906521644) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53332287348761) (lf 1130485979774369812) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130791) (lf 1071978764487606342) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972893719) (lf 9150359763266782461976) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 918836584605384762) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 1130507971215212582) (lf 53332689952801) (lf 53332689952801)) (lf 3211543)) (node (node (lf 4228112407) (lf 9150620972045170425880) (lf 4228112407) (lf 4228112407)) (node (lf 127557846040712) (lf 1008922871206723668) (lf 127557846040712) (lf 127557846040712)) (node (lf 1908841) (lf 5534689829625983565832) (lf 1908841) (lf 1908841)) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 8855247889082935050268) (lf 2617548835) (lf 2617548835)) (node (lf 128656686547147) (lf 1035944470984310868) (lf 128656686547147) (lf 128656686547147)) (node (lf 16712016101) (lf 8560262102494514708488) (lf 16712016101) (lf 16712016101))) (node (node (lf 112710479093893) (lf 954848891969896476) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884532267570048622602) (lf 8633886968994110799916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839167571) (lf 8855491123045232099428) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107217) (lf 8191210135125922136086) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46732801155093) (lf 1035951068658057312) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550840499) (lf 7896161325630509187124) (lf 12550840499) (lf 12550840499)) (node (lf 136903762026649) (lf 137998776188950) (lf 136903762026649) (lf 136903762026649)) (lf 2105581)) (node (node (lf 972861642219094152) (lf 7896125281440327368728) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14161584323) (lf 8634103149472806371386) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 1130511270421233712) (lf 15369789635) (lf 15369789635)) (lf 3227943))) (node (node (node (lf 1409392645) (lf 3162479) (lf 1409392645) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 8855355975473992138780) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1062963875027697860) (lf 9150593984532266614870) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 129207851638955) (lf 8559955859918876213260) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385031) (lf 94567060717612) (lf 385031) (lf 385031)) (node (lf 11068262641749675245580) (lf 954857687458938924) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1098997070630109332) (lf 1130491476527284232) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1666396739890462770) (lf 8560289137286418513952) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117110136348821) (lf 126452897923174) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819259559) (lf 1008905279020679220) (lf 12819259559) (lf 12819259559)) (node (lf 794701) (lf 1130522264061280282) (lf 794701) (lf 794701)) (lf 3195139)) (node (node (lf 102265051635858) (lf 9150539907251877609496) (lf 102265051635858) (lf 102265051635858)) (node (lf 15369609413) (lf 963882476483821644) (lf 15369609413) (lf 15369609413)) (node (lf 125909316706469) (lf 138001863196740) (lf 125909316706469) (lf 125909316706469)) (lf 3326257))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 8855401011470265925660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027448523) (lf 1080989262411497562) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929895) (lf 8191029990041315360788) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957257) (lf 102263641817146) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 8634085127377715462188) (lf 3288719399) (lf 3288719399)) (node (lf 135804653068439) (lf 1130488178260787212) (lf 135804653068439) (lf 135804653068439)) (node (lf 9224480056518695862450) (lf 8781650071668893925418) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429659287) (lf 9150287705672744402968) (lf 14429659287) (lf 14429659287)) (node (lf 20938948632) (lf 9150611980239078457396) (lf 20938948632) (lf 20938948632)) (node (lf 105785658223678075989245982) (lf 1130496975964553252) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195149)) (node (node (lf 720662262378037388) (lf 83571340165144) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14027366537) (lf 9150611993433217990732) (lf 14027366537) (lf 14027366537)) (node (lf 108203214782563847118798886) (lf 1130522267685158992) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309887))) (node (node (node (lf 10268844169) (lf 702645113813434392) (lf 10268844169) (lf 10268844169)) (node (lf 15637717129) (lf 8634103132980131954716) (lf 15637717129) (lf 15637717129)) (node (lf 132505178595533) (lf 9150612004428334268512) (lf 132505178595533) (lf 132505178595533)) (node (lf 1080995317913796814) (lf 8191048005539336503318) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1543675923) (lf 116557293273172) (lf 1543675923) (lf 1543675923)) (node (lf 1369155862660497424) (lf 1080958477025542188) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526426865689) (lf 1130494775867523092) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023655) (lf 8781650092559614853200) (lf 2023655) (lf 2023655))) (node (node (lf 5972893717) (lf 810731501850624024) (lf 5972893717) (lf 5972893717)) (node (lf 11732696719070832476190) (lf 954865381624414266) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123710025179345) (lf 1130517866820010022) (lf 123710025179345) (lf 123710025179345)) (lf 3326231)) (node (node (lf 53328528793625) (lf 9150666008041444212760) (lf 53328528793625) (lf 53328528793625)) (node (lf 50032947060803) (lf 1080980466318393428) (lf 50032947060803) (lf 50032947060803)) (node (lf 66528037642341) (lf 5682272789415183171592) (lf 66528037642341) (lf 66528037642341)) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 7822257242551085383708) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 9150666041026793046100) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974505) (lf 5903624713299868942348) (lf 1974505) (lf 1974505))) (node (node (lf 918820095555379332) (lf 1008892087498440732) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129205167022243) (lf 8412553061706957799468) (lf 129205167022243) (lf 129205167022243)) (node (lf 14295916739) (lf 8855491124144743727206) (lf 14295916739) (lf 14295916739)) (node (lf 132507191877809) (lf 1071939182068809750) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516071190675) (lf 123154363039840) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466531) (lf 8486457135990288580660) (lf 1466531) (lf 1466531)) (node (lf 9150593986187843240088) (lf 1130531059885998102) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 1720444884563640414)) (node (node (lf 32437673631771) (lf 8486421091800106762264) (lf 32437673631771) (lf 32437673631771)) (node (lf 1017928978064244931) (lf 1035930177333149754) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15504007331) (lf 1130522265537675312) (lf 15504007331) (lf 15504007331)) (lf 3162411))) (node (node (node (lf 4630814725) (lf 3375473) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565667) (lf 954848888949997596) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062963875027648652) (lf 1035945570495938646) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175177963) (lf 8560054939110678544396) (lf 16175177963) (lf 16175177963))) (node (node (lf 81605370723245044590002182) (lf 963869285364187188) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 8486466138791496826924) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1761367) (lf 1130500272620437512) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 8781650068370359042084) (lf 2007251) (lf 2007251))) (node (node (lf 7822230220957885309074) (lf 136348502573176) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16577454247) (lf 1080962874132348980) (lf 16577454247) (lf 16577454247)) (node (lf 630813) (lf 1130493677161185312) (lf 630813) (lf 630813)) (lf 3285391)) (node (node (lf 12483518610) (lf 8412679151501408124952) (lf 12483518610) (lf 12483518610)) (node (lf 125908377247941) (lf 1053954470105006156) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003056068993060733092) (lf 1130534361507938372) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473717))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 1368227) (lf 1035913683048022044) (lf 1368227) (lf 1368227)) (node (lf 16040714443) (lf 1080990361923141722) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574767) (lf 8560054943508725055508) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9731940489) (lf 1053944574500093963) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 8634103141776224976940) (lf 4228243499) (lf 4228243499)) (node (lf 1108004270019068054) (lf 1130496974353940492) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2007221) (lf 8560262124484747264048) (lf 2007221) (lf 2007221))) (node (node (lf 18143619768341) (lf 7527046284777389129752) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414164371814629418) (lf 9150620987438333214772) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15034212558) (lf 1130514568150859812) (lf 15034212558) (lf 15034212558)) (lf 3211535)) (node (node (lf 87971467526284) (lf 8855446045267516456984) (lf 87971467526284) (lf 87971467526284)) (node (lf 15638143185) (lf 963886874530332756) (lf 15638143185) (lf 15638143185)) (node (lf 131407143526567) (lf 1130525566756962392) (lf 131407143526567) (lf 131407143526567)) (lf 3195205))) (node (node (node (lf 221195) (lf 954846692946640920) (lf 221195) (lf 221195)) (node (lf 127554490237064) (lf 8634112140179386712092) (lf 127554490237064) (lf 127554490237064)) (node (lf 15101206733) (lf 9150621011627589025888) (lf 15101206733) (lf 15101206733)) (node (lf 131957436235982) (lf 8191075027137100775446) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10403094675) (lf 1035945571099918422) (lf 10403094675) (lf 10403094675)) (node (lf 16174686381) (lf 8486340042399976734772) (lf 16174686381) (lf 16174686381)) (node (lf 136903762043093) (lf 137998641971220) (lf 136903762043093) (lf 136903762043093)) (node (lf 8121032793) (lf 8781695136252470034526) (lf 8121032793) (lf 8121032793))) (node (node (lf 5972893705) (lf 8633886957998994522136) (lf 5972893705) (lf 5972893705)) (node (lf 17248542897) (lf 963872580879171642) (lf 17248542897) (lf 17248542897)) (node (lf 141302345375905) (lf 1130534359494672422) (lf 141302345375905) (lf 141302345375905)) (lf 3277083)) (node (node (lf 10625756950164884619280) (lf 7527046286976412385308) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 58829979607107) (lf 8486511196778003169364) (lf 58829979607107) (lf 58829979607107)) (node (lf 132506789404901) (lf 675614715594063880) (lf 132506789404901) (lf 132506789404901)) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p35381 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x110478f8d7f069609547bb87971a7a1cf43b080bf01b637747c784571ef237a278fc7110d76098c1378aed1bd617cc78f4f839eea364c3878aa10e1a2bcc14788b5010202c46d28ae51bba1c4436686c307163c446f48acf1ede372c56e8d2109c6132c561422f845e3e0c6f48f8f8102018c058833d1afe017410d82dd04aa1e4c3cb87350e7a1eb43b08f8f1b4a2b741774f8f81620c1c1be8d53018e110422c80bf01b637727c1c081045e018c0588acf067a35fc02e821b05ba09543cb873d0ec202fc0648add06fa354c06d8ddd1eee031c69e84571ef3149c6ea4add8192018c6d28ae5019e03543c6cddd19da333c02080c708e60282151c42d082d08d606e8ddc846703d407d8adc845f08d46f48d2101621d1c384870f0e1a1b3c361836f0696098c12f82a31b261e3469e80fb046608bc1c68f8d1e563752117c76f0e721cdc3b687350eaa03ec040805b045e00b400a82191ad2013c02582691a0e33b466780cb038e021a119c05b02a6052c25f816702de15747bc8d52845f016c3b6876f0e6a1ce43e187371f1e09447c182331ad208bc00a4f8f8d9e0c9c5ed835304d205ac667423384a23e0c1198d689f1b0e4c6e54f8b9e82031a7c1c35306aa2a540b785f315511e3602d870f0d9e1aec0df801901ea03fc683833102c609440a58d690eda0ca439a87c306a508d6690805b01621d1c38786cf0d7615347c185271a7a06fc7ba8019004a03d407f8d931a0e054c198876d04a21cd46b4878d04320ca401e82349f131dd410d8f8784aa3e163a0879a9f0715142a685410e221c3c38686cd0d8637542718abb0a4634f40dd81bf004e106c22b8f818412161a7bfc869105b218c4164f7d8f3602fc3a087649eef1c3c7b84f758e1e1c3415340b19ee6354c1be80b11b493dce38781e103c63dca058c70f017202c405587110e1a0ba4177838b0f5a1ebc39a87390f261f8c3ab8f77054e3dd46c98de908b211746ee8dd5016a35fc19e8d2103d234f40dd81cf03a2341c6768423006e022a05ac0b9016a3dee10d82549eef02ec05c80b51eee34f40f481ed1a4237a419e85631afe12fc12a8dcb00260f227bbcf771eea157c6f44f798af237927bbc70f037606fc10481051aa6078c6904f758e1e07c40f68f739a4234f47b8c105037d3dbe17780bf1edb1eb4784c85f0eb92b9606e82ef0f5a1cd43ae80bf088a372a570c1c1038607146838ced15a7012404e4acf88a2372a3a3c7470e221b0c35d87070c2a1d1e30c8746908b21b434787458e8a2112563c5410b0d2aae074838a95531b8c3908aa79e121c023a3c7470e261c4436586bb0b762aac5538aa907a61a92553cdeb0d761c4c36585bb0d8617d42f18aa695531c345778acd076e0eb45638aa8954f1c345738ac9076e0eb45638aa695571b2c35d87130b762b3c3868af1076e0eb45554a9f8d961b0c56947478e8e2a7a56ec9691a792a7e54f8add0c2a2ad42978ace95bb1c4c388870d0d961b0c35d85bb0e0a0edc1d68af1159e2aae5558ac788320fec6ea4a9f8d9a1aec54f4ab384962f6a54fc3b9096925a638781be8e8f379437f86191bd51c263848ae115791c263848ae315ca0dbc371872110ca1d1c4298add1bca1b3435d8a9f12d21bfc27b817f1bd62acc66783dd09692af636786c306952a7e3848ae315ca0dbc371872110ca1d1c4298add1bca1c3c54f8ac70d9a1aec0ab8155157a06fc2748d3d1566069425b812d140d2b863848ae315ca0dbc371872110ca1d1c4298add067a34846f286cd0d86137c6e584c715792b7657286e30d961b0c27287010bde2b74569c2630bc91c265698ac70e12143c2978ab28e131c4436186bb0e112b76572836f15ba1ba43868adf0cc21c84432874710a61c042f785f515c23dae38987110e1a0c2435386af08b61a027b4c6dd076a12d27b3c6d90a2618343824f65860e0e2a7b1c15706953d8637187228f77218c3dd4f5f82563d6e36f8f5a9ebb123c0634f5b862a0cc27acc6f31e9d181e36c87270c0d3d5e28484de9eab3cb40154f53825a07627a8c6dd093a140409684b695a72b4c2968ac69e9f1cac7a6c6d90e11213e42786b69e9703bc1c546078c0e1c127a4c2090b11201e43388068f7b21643de4f47861a031a7a2c6950e353d0e01280270b493d06102809103b53cfe36586bd0e353cf632683bf086d1f761d280150fba217c3994f3b8e3e1a344328867107d2f761b6821f05492f6e36f832e97b3060407e813a97a72f4c5eacbd50be217dc5ed4bd597ba17cc5ec4bd397ae2f542fa8bd29e731e4c42f87ac86db1c3c1b647d190be1f4279bc0c304253cd63f48f3390761dca798c317065d3cbe062802a9e5b088411186d69e57117420d4f298de21572732c461018d395e7358e57098e3992385c72b0e153c9e073818704253c5e7888f169e4b0604791c0fd02793c8628c870a9e3f1b0c3838af89e3b1c343878ba29e370f242358f198fc6138642f87fa89b7138436384da8aff15fc38d4f17998a149c6654f1584263c4e398871a849f0e541274f118af611642af424f8856115c2094241849e0904015462f8c5e0a9a787c22505413c3642a881790c6205a35fc6cd0d7e3c2e328871a891b11e424680c69e13214c783c86710c93c1608681b89e073c0c60184e918693c0e27684f317d13c0624f84a10055) (ReplayFast.packedGroup 6 0x9ac1d885ba886708d403280b10e261c4436786bb059a097c19e832f03620e2c0638f8f15a61d1c67a8a9706521b3c366810f19f633bc67882db03d210ca54bc70d15362a5c1318661152910ce03f844100b603ec7b780dd01aa3e5c36686cb1962340c020845701423cbc219839e99eb34947ce8cf48e8f1c4c166871107162b4c7d18f9b0e8e1aac23b80a11f32343469280fb1f293e661578d291a223e6467c4fa39f3a3e7c1578fa19a5607a46894f9f9a5207a46884f9d9a1a07a469247478e260b34388838b15a61b3c35d832f1f361d1c6928cf580fe33d27cdcd2b1ab2344c67d8f9981f63e5a569c1d515a53e5e02d832902c60d4c0a58f930f851d1e1578d291a22016c07d8f97013a00b4024804119f21d1c65e4f978e1a07541008cf90652058c4bf89810cb2261267ac4410e260b3436786cd1ab234346928d5700b603ec7ca80a1013a10740ea810f19ea3cbc0b1838d0812052c6af876f0c4a1ce43f884029f2b016c0168049008233d465c874782c61d1a7c9c85f0ed93e4602d803301a605947c6c0691ee702fc784cf090e911dfe265815287f320ec3bf42358e1e1c3466740b18e261c3c38680b107f208cc11a82cd199f0894155423585f602c2119c3f91ad235fc10b805d01620ab411980ab01723dcc6a9837d1f063692119c0b104660bec6d2423387f235a46bf821701620ab4389870f0e1a1b3c36686c305d20b5c16682ab004200944b48d3d00fe08d445780d901ba03546a98ddd199e3c441f0834b046613640ad42358e1e1c341558021046a3c6e22080c6915f0b5c02e8f6e845f08bc3c9423380ba05740c38d21046607a44574ae183d2052a1fccae11e36354c7c78d3d01620b1c6d283f9199e035402c82c51b260b540408235055a2a747c680c70e6a11043c98f6f1ef607a46bf833d1a413e3e0e88acc9f1b03547c3c7ad05dd2a7e018817500d10fe657080b1058e36941348d7f058a364c10d805d00c20b540408235055a1c4c38886c30d7609543c987950f36091c13b87350e721d046f587070d4e2a7c3d687a10fd60a54063805d15c202c41638da5058a364c16a82ad08820bbc06e8ddd08ae11cc6ea8dcb17a60fe42e583ca9f070bbc79c82549e3f217c3c94f1b83ea2b8405882c71bcb1c441c54c4190c21dea570c0b105f62b76389870f0e1a2b7211ac0b10e261c3c3868301046a2b7616789c385a61e3610f82aa846b02c418081b18e2203841c540b19eea364c058878d06fa36941588ced01c23dd46c9878d06fa369416a80b1056233b41578d690096020404e80a103aa341c0e88d3d046a07040d842359b4a1c4c38886cb0d8605dc0ba8de5199e0f941f083db1bd61a9c6ee843704d21a2c06e89c31b96178c6bf85cb18bd06c611a86cf0d7602c47ba8d930f1a0df46d282b119da0abc6b4804b013a075419880a1083a0b5404087130362270c6ea85271bd23c446ee843715ba12fc6e584430726017c1e487e30e6a1d243fd846d0d1601c46f583dd199d2b76104855c93871074217842d1b9636fc6ee805f088a0e3c4e18de908ba157c2b18565097e3c6a52ac85f0fc5270e222805f03da02fc3ae87610e6a1cf43fd87e708d6150c1e441b19b4a0ac467681d51a0e03e416a82af1ad2012c04081b11baa10bc2168dcb1bba017c22289c31bd207b40d680bf0ef62746430875e93871c3422e841b0abe00a42bc82510c320f9a0d8cda5056233b40ea8d0701f21074040870d138637742218a550fea1cfc3bf81b1051a08044e84a5581023e3420049c3883a3c442198de91b7e2b3c0f68adc846b1e341be8da5016208d46ea80dd1bba3c446f489c30a4e348438987111b4a0bb406e80d51bba333c1f181870d4e274a11ac78d153a0df40638da508ae08d24e1c541015602a43c680b11eea364c040870d0d9a1b0c0a3823302961dbc39c877b035606b41468dcb09c6132c52a89c31882080c2a28c3295bb0e440d684010efe20ec3fa478d9aa61c443c68f1f15ba0e2a3c6cf751b262b8419e8d7f05ba086c02e8d531ee62a74040815d02e605f40bc8d071bca333c07e815b09a237a45678aab0f1a3de605f8f870ec92aae3888aaa9e3f3dd46c98ae1067a35fc16e821b00ba354c7b98f7901923c7a7bccf751b262b8419e8d7f05ba086c6a98f730f1a017478fc25503f61e4c42f878295cb031c22081fb017e3c243c1478d9aa62a7406680d301b61e32570cd531ee61c4436786c31a42016c0b3834b071608cc0a5876d0e6a1e0c56e81fb01a609b46674add83822b3469e8ae1038a038c6764acd8e1e06ea54ec6cf0d8622de0318065069522be0a58255115b1dcc41d87988e8f0354384c14b00d20a463b6822f90be1d22058c22f0e123ddc69e8f751b261c3c54e870d15960a3c14888af115a02c40408f8f067a37a46bf8acf04aa1e543cb87390e7a1dec3f88761017e032456e80c706fa354c06680d301b62b846768ccf1bba06b40208457002202846ea841d08011c2611787470e121c4436786c30696098c56488b707160c241378acd0be237aa45bcd211eea364c387822f153a1c34565828f115a02c404086cd0d860df46d28ae51bba3c446f48dcb09c6132c55c48b590ce212a117cf751b261c3c1178aa10e1a2bcc1478291116a22dc05887470e12020436786c31f060c1c1be8d53018e)) (q (ReplayFast.packedGroup 6 0x11243448c9f18be2e6c14682f30f5a1cd43ae8793017e10146efc1a71a4d03466bb8dc3080a114c7cf40a981be0ec436186cb0bda02c405382db015202bc06e8ddf01a13e7e3cd87410fd60f2c1e78393097e373422e85629bbf018c6588d9788b2031a658c0631aee370c063845d04b637343cd83930e821fac1e540d181ba02a416d870f0e1a1ebc65880d11b2e362c6bb8dc584ae368e10a82aa9b2f01ec02080630e261b3c36686cb0d861aec1f183d707c216ec26c815b004a03f412d827d066235ac162825099631c3c3868d8f1bb20a9c1f18ac1858a09f23d7c0dd01520b6c3d78d7b1bb210141f083e30f26377c6f387350dfe1a1c41285fc8f5f037405482db0e221b3436186bb01a210146bb8d7307c60f846be87071af2136437f84c31879101610d825681a3037405780a90f261e6c39a8741104a1fac0688dc307c20f8c6e28dc90dfe1a1c2fe40d187960f3c1c784c301a20f5c1f08dba81a336e41ed8dd6814f0ec40588d6d00ba0b9465880d11f3e029c0648fbb1f42360410d8fc1080a36743d78da11582095c3cd87410fd636641e583cf071e130c6cb83db1b3d1ebe172805d0f5e1fac3a0879b1f7d1ebe658805d0f5e11746cc8d9b0ba61ce61c983ca880b010410d8f771a560b946d187950f361ce43a084050fd6368422c8cb100ba0a8c6cd8563097e36642e9839307a1368e172805d04ae17241f18da29f8335b47d08d8104363ddc69580c9014e0b9402e8cbf01a6035c6a28d9d1e2209ec6d0804b080a1ce43ca8fbf84ae2b062e98d98880b32c43d087f115820a8c6cd86250a4e0a5420282ad083a0282151c70d05453ef60b5814a9f770ec455e4fa78726132c1e84f9f876235b405880d11f42360410d8f9f19620b9402e870f0e1a1b3c36586c3153a06c41a58255018e3ddc3cb8d2b0e7a1d8405f81ed1b4211742f68d991b36174c3128b99034e31727d0ccb11ada0b9402e870f0e1a0a9c16282ab042a09ec13e82550f361d041ee87eb1b2e36641c785d307953e7e387870d00fe02046958d8112d23e5e01282aa99cf0174387870d04aa3dec10a82ab1b012bde7c78d44957f183c2f240d1876202c40688d9d1ada2b747ba8d8104360b9402e82550f2e1cf43b087950e721fc4670807d19621b3c3618abf017e03346a28af7069532c62298d9895ef3ddc695806315ba3dd46c08ce100fa3c440778da1018e2b0622a84571b36366431283930a4e101a55fcabd1eee34ac0f681e11b423c446a240d19ada2b747ba8d8104360b9402e82550f2e1cf43b08ce100fa034422480bf157a3ddc69581ed1b4201f4224879b0e821fac3ca87390fe21ebc22e8d9b1b32189421184038726100a3d7c44900ba158c25f8d990ba60f3a1d8c0b10e261c4438683b115ba3e7c55f833d04c60e2c3d78ce11a263e840f88acd039e3684100820919f63c442af81631b3a11746cd843b0c4a108c4d047af8e220e2c05582e10102019456082b105de1eb43d787350e721e7c3ab8af71e2203bc67a80c7159a073c22b81c1010e001401b82950c4a340257bc7130e221aac57b86890d0e346c6ed81e904d634d46b08acd03823e9a57bc70d15d22bdc5774ac18e220e2c389870d19aa07a40f88cd719d62b340e78f110402334c3558ce902c61a244f689f90cc227ca55fc0b11f3e0b8404083b115ba01946f2833d04c62afc6588cd515820abc66d8269195e3ec4224845519d23c446754ac199aa016c17080810e1a1b343618f9719d23c440778ceb018e115c6738ce509c618942658ac0996332c4220844908aa031c07782110abe376255fc2e101021c4c3888ce11a26016c55f8f110d5636740688449017e3edc3af8cbf0e7209a413887a11ab2368c15982190d0a0a545748af78cc22bda55fcd1305c202046d084551f6e2afc65f4fb780b600bc065816b1f192afe6d08d130d9a1b0c13482711ab2368c1598d9909c6132c2e38abe9963020415880cf19613e7e1d88add1eea02c46c08cdf1f3e3794067807d05b63edc19e8d1119623ec415a8cbd04d2355a7cfc3b115ba3dd466f8d8101621c4c388833d1bca34447cf81f1159a073c6c78201041233e4788855f02c61aac6c5845d0d1210ec6c4842313453ee63b8814a9f6f112422a8d8b1e22363a7dac0f501f625a46944fb381f610ca7d8c05b01aa05ac7d7c0bf1f5b1d743b087350e7a1d243b88fab80d2000c0a54f9781ba11247cb4fa985ea02fa7d3c0cf0072021c1778fa58eae3e8e43087ae9f3b115c0634433886602fa7cdc8510ee13e663b8873f90a21d82219c7631e66052a1d8c1b1086608d403280b10e22031c1c5833d1f1e0ec4156873e9f2f02fc34482f58eca0bd47cac7410f691cfe22087130e221c3c386873f015602e47cf8fa105de1eb439a883719ea3c4422e86ab1f2a07a468d8d190d1218945d081a718c93e5669a8d331a621a24312866904d6171c69d4cf5998634e40f88d08998707a40f68d1c8e7f11046618d2b1a2603ec02d8d9904d209ac65f8da302d6171c0a5876d0ee61cd439f87490fd201bc663c0070795330e54b844119620354389871104d209ac1318cb519861d1c3538ccd08ae3c5c34385c718bd32c616d8f6f00b6017c68b4a9780fe0204694474781ba035466343b1843a012c38986cf0d9a1b2c35d80a115a60cc408782511e5e) (ReplayFast.packedGroup 6 0x3ea27e5cd4b03c63462162c2c51a1207846854fc99a8607840f18d291eee3442550c14b01f603dc67849d1817e27443d0479f90be1e7a145caa10516337a7e2c70f0e1a0a9c15688ae9f87086c2e9825c9f7701747bd8fc304b53e1e05f8dc98e7e3dea6b8c8510f2d32ee0b0814a95430ad41588d56916b1e1439ac8510e9902a602e80a88cc705940fd45d180b602fc7cc8152885b1c3420b8ce5085a370a2e7c21b052a1e7c39a8f86858b078c0f48d2285170abc66d40a7814e3eea054c03100d1029e05383b101621c4c388870f0e1a1b3c36686c30d76018c054828b054e0aac1628add0036009411c80df04fa2f6c063838b030e0f8c1ee83e50c3e056c25a84d90282117421b835d0ba2174c6aa8d771ae2173c67b45d19aba370c6db8cff0b9f1a2420f832916250d766ba85d31b810a2e0548f770162029c16d83b10e261c443868a971f8a0d742e686631aea3e7c6b984530b9e0a2c32b86610ba21aac1518457049e337420b8d71056200ec20e82f31f4a022a2e8c70f18da2e9414681a71f510a2e1d880a70b9e02c46b985c71afa22d414545cf81ba033c6bb82a319b90a2e05883b10e1a35cc2298f9f014e0b6c389871105160bcc3d687350b9e2b2c6328add05461aaa145c70d1f3e1c4c388870f0562337415186ab18ca2e8414585d0916b1c34344865b1aee0a8c56e8cdd05622bca331c0b107623ddc054835d0b9a3f1454b80b10ba6086c05382db1b8222d433182950f3e1cd43d682f105de1a240678dc305463392331c0b10ba6029c38786630cae19846e482a315ba33945688aa1019e32ea6e4c0a70e261c4438786ab1b8631b45d280dd1977069c45748b58162174c2e48dc9014e0b6c38987110e1e0abc1588d5d19ca09dc15186ab1b861d1c2248689116a19841468ba4916b086c02e870d18ca174645a87350f5a0bda1aecf7701520ec4058835d0b9b349c2e98d3086bb02c47e280a9014e0ec41b7835d0c4a3f246b985cd0b8e189429287130e1a174411682af059a2b2a2e7c75d0f3e0a5414b8219034e355405f827701aa32ea1aec0b11f8a18947bb8a970152029c1b785cf0b923f2c1ae82af0a4a174245ac75d0f3e02fc0d382988ba31c4c388870d18d2196c63286a70c3a184c6338c550b5a3d84294cf0710290d762e485cf0ba2086c31282db0e261c3414a879f0e6a1eb4178865b15e631a478e82cd048e14a41ae822d193216b435b88b510293f2e05480b11f8a18947e4c7130e221c342938c690cb631947e3c61f0d4d3f1605480b1076235ac7e1c5d31b0d3c5e025809c9b7b020402e821b080a0a543ca8d6390c21e8239fc73f0f2d3316104838a996f01742024c9f9e220e2a5cfc65918c52bb602680a0858b1c3c38682a7058a2b723d7c04101390bd6387870d173e19645cc40a987623e7c36186cb0bda3ddc05880a705b61c4c388870f01522b747ba8a9705ea337c6b58d87019e114c39e8cbd00f61ebc3558d8b0d12317c6b18b9a8f5f1c4c38886cd0d861aec1f183d707c21a9c6c887051b1a12d43438c1313da13dc651473d805e199403682570e92004c39a87e307950bd67bb80a915ba3dd454b83b10d861b2c2f680b1014e0b6c38682f50f5e327c39e8457082e120465b82b115ce2bb4574c65915d132de7cf8cdd19ca32bc20284530cc9327e03d8dbc8f5f036406a80cf19b232bc78887ae85eb0bd406e80cf19d102a61d886c30d9617b47bb80a7016202a41628a97193e32dc3a382f4996f1cf4151c45705451cf616d870d1f821cf406c80d5196e32d46628f170c4a31727e0c44f08a6370239ecf9f0e1e1c343a08d731a62370420286250f2e2e6462e873d034e331a3a0cfc1080a1e6c3328741198a1fac39c4fc18e1e1c346938d750c4a0e4c5cc8c5d0796069c3a1c7ed017e1d0c3b346658f261e6c39a87410e921fac3324c9f87620b147cf86c30d9617b47bb80b1014e0b6c6b58d87197a114c06a8c9f01ca3ddc6948a9700c6031c22c825b1b1e1e5c0f6873d198f1d8405f4c9f8e261c443558c90858b1c3c38682a7058a09ea648c74705b61c3c54b8d291b0e362c65e84530d12317c5cd81a7158302fc3ae87610e6a1cf43a487e70ccb331c03640a987623e7c36186cb0bda3ddc05880a705b61c4c388870f0e1a037c03d80a91b7a2b043558c911262327c62f8b9b194a19946b14fa1871e377e05f83cb0ec236ee42887e69ac73ddc17b87ad0e6a1d743c980bf04b6377a658c2c5054d32467cf806305b61c3c38686cd0d861a243438dc31b16376c22983e519620aac26c802502b52b0603d80a7076202c438987110e1e1c341f183d707c21a9c64886871b222b041534c918d861c4435d87050d9a12d438986cb0b761c3c38689ed1922304c65184f71b1a378c6dd82a70b520b146b14dbd9f3e1b0c36585ed05b61c4c38886cd0d760bd41f183d707c21a9c25a87051b7a1a1c4f68fa11826328c3d684f70e6a35e43c984049b7b3e7c6e48dbd1afa114c1c7840507963efe3cd88110fd50bd60408f9f0d861b2c2f682db0e261c4435580d105ea10143c987970e6a1cf43d687611f421a246e18d351bb2114c0f680be9f431c3c3868c9f17360a3417942f581020b6c387870d1aee349c6bd84490d1207b464f8b9b017e0a3417a4f9f80ba017c6b940d181020b6c387870d01a2))) (q (q (ReplayFast.packedGroup 6 0x29c7ee8d810cf20acc7b5826b1ab1074638781bb0382098c1568f7505163f447bb86bb0d961c4c386837d04ce09bc1368309060e077c2de8679010a02c40e88fe303fa08c4647865b192d07f61888d0d056e0cac69f8cb900b6078c040828702c6034c57241d18e1a2d9c64c8231057d06f63b48a9d0d761b3c36181bd03fa05742b5837d1a4607440bc817302fa0d2c65a8cf11a6e09cc02180fd065e1daa2b5c2ad1eea34a454e8711014e34ac15782b11a4a335c02581b10716100e050871315a6031c678845f08b605d40bb8437196a0f6c69b41fd8e1a06f415687691eea34a44fa81fd06fa34ac15782b1041608046928f1719ad07f638681bd13ea31a42978533183a3d4c54441d18d761b3c36587130e1a3794133826f1a4a0cbc0e841bd855a1da47ba8d29050e2a5c54e81bd007a1f3c3ed88710d761b3c201822d055e0acc1978d2b19ae0df40718d230ad63424162805b03fa20443cd8f7b1a4e09b465a8f1b1f2107f61be8d231a12059c02d82c501c61dd43c48aa102a2012404e81c103fa1ebe37585470e4515ae7ba8d29067a349c02e8f7b0f361e4c408885f0f121f0c2b5815d02f205cc0be8cb519e234dc02080fd0ed7050427e815a8ad70d5c1a98f610652079c678856b009207f40e0809c88070ab43b48f751a520a1c01e87c910ce1ee4692876b067a349c02e8f7b0f3620443a887f708060df41398d23196a05e40698fe500d20c44018832a88070ab47ba8a971a522a740538d2b0562335c02581b10142031c20e844108be34cc2018d308ed71b3c361870d0696098c13582671ed619e40534769837a060c69641c78e1a1c3c154802512d100f601e81bd86de06f40c181c686c703fc0df41c7855a1c3438782a71a5106f61b781bd038d07de01a806c838f071c0fb43138e220e120fbc6bb0d9e1b2c36187110e261c3469282af056634ac66b832f068e098c13787071a7616f40fb8b5316b617cc5b241f7855a1c441c3832915a633c20e8cb670b7a08c464c41c78d9e1b0c388834704ce0e120dec36f03073ddc36786c3069100f635d86cf0e1a0d841b1831306220a1c01e8b6706620cbc7e88d2d03063f9465a4183855a1c441398d2b0562335c08dcad3071500f614282ad0ed600f47f18cb50306046c66b82b3056234941398d2a83072aac156818306fa34ac1588cd7037a1eba0c1caab0d761b3c386818303b20cc43d781c71429060e35d86cf0d861c44386838b04da09cc1a5832f030625fa0dec6bb0d9e1c345698331040225fa08dc04101be028420e87af00c2020435d86cf0e1a046c68480c7067a11042398d271a6a01747bd879b10221d9440181bd1a460df45698209014e0cc45a48461167a151469c41bd81b602fc0fb846a8237058c6788ad302ce348a01ec2ad1a5a33047bb8d151fce338c06f87af037a074467e8d4702be3ddc68a80df0f5e07446a381e3037a33f402d814b0eda1dcc42f883b0ed21e6408d8f7b007a35bc1348d5a9fcf0acc1588d5b04e636523b5c70f1fce34b47bb8d151fd6351c0df8f8f01fe338c67e80cb02c21daa7f5cf771a2a034c0b2876b9fd2016403487490e96217c43087930ed63dec6b7811b19c60acc1588d5b04ce365208dc70f037a33f408d81c1037506f638781bc9fd31c3c017803119c633f40dec0ff03a606f27f3c2851fc63f9602c8fe506fa348c069817906a61f1c3e2881110761d443cc80691ef600cc69382671a493f961568d2b05620abc66b8d2500961aec36787110e1a0e2c0d88ad3013a33c4198820102ea25fa7f1c6bb0d9e1c343878fd11eee06ec14583311fc602140ef837d040233ec689816312fd3f8e7bb8fd10d761b3c361870d1fba0c24198834b04c62d8c33c8b5b1fc3196c0584fdd8e223f74670428b9eee1b3c36187110e1a0ba4053834b04c60e2c33c8f8f1ed609ac1454ad381c22b4a7efc16502c233cc7c78cd29fbb3e3c1c54fdb8e1a116c34d867c90cb219c4328f609f3f34a43128d329557039c5554d6588ce0fec6e647b58e221c4c3868f1108c21abc33e47479eea0bc417480a7153a1b3c361871106960e2c7bb8a971aae3e7c3da80c9015e033c06e8d651fb2117c22d84610e8e35dc6748d351bb237346e18f7b008202841c985270f36107440887f708013f6636586c30e1a1a0433e860b0bd135967da8d8a9aaf0b5416b8d6a8f6b3e7c7bb8a970d961b0c17787b110a21e5c3da8d571ef6349c6b2860f0bd1359638686811f9a11847ec4d579f3e35ac6c3825b04aa172c10b8d9104ee355a3dac2ef0f6221443cb874d1f3e2a5c3da8f7b04aa32f4002806c8f6b0bbc3da881110063e7c3868d271ae63594341867d088211847b78fd983da35ea6b2cd651aee3f5e0778fb588b6031a6b2c4451f5211c40f685651af632ce230855e85e30ba4053870d04c60cf433c86810d063dac34d846104d609c43a382f105f21ec4428873b0ee21dfc16a8cb28eff016c6c78d871f6a07c43bf4cb380b61c34340846108be02047e68cf503e225a46e38ccb1aca374407a821900660e4c00a42f18e8e344416a82f11a2e1ec46868cb300be2144019874d00d93f562288d729fa7037c3d74fd181fe25a20e3c1c71fa2334c0e18cd69fa3072c0e28cf0838f33cc69181c719b13f3e340867d0c1318243574fcd8e1a19e434086830882) (ReplayFast.packedGroup 6 0x419606a844b1581418e29185251ba13ce617b8f391ef51ce622180590e71418638686810b8a110c06b807f00b20b7c05f875f0ec22184428877b0f421f9c8018dc720bf01641e5505d9ef61e4c332905b90be17143d69059a08619e282bc0d50196338282ac7fb08d9414e54e8f46a0a30df46cd504f88b61c3433e869f209e031c0328fd8a0771c3438782ab004240ea827c36f0e2203bc1c4504d8e1a40f420b503b8e261c3438782a70556031c10f903aa097111c06b805908e2150c1e75049879201ac823c4bf02ba056a822cdcd088e3f9a821c68305ed40fe01180c6861b0b547d841b180b21c4c3868dd901ae0c340d88dd0861b376403f8443061a40fc6c7430d9bb2110c03f870d0e1e0a9c7e282fb1b4106c622f84170836031c33e8395061a06c421f504188b61b2c361870d1fb61a0419e85e8a07f0b747c3503d8912031a457c07f0e1a1c3c6c48dcd046a0a9c06b8d75055a22bc17d8d9aa077039416950398e1e1c34155802908be106a81bc0e1018d3f9e02c870d0e1e36246e6823501ae3f9a81ac45b0d961b0c38682350cfa1a0434d85e89fcf0aac6ba821f05c6357c05f80331fcd40ce386867d1b321a7c6e150319bd2132c690502f99d60a8c6ec4b838e1e2e0a816cd8f19be362c29382a31b1140ae6c0869f1b1540a61ad81b2a04f0164003806aa04b1d9c05f5023a0460b7c6d45023846a361a80fccf1203d40862b281fea03f360c1708db483ef106c0fb83951b4d407620e84168387350c0e18cf8a03705840355019883a11aa80bc1610299405602c81650299404e019806ca0130164804501180b200b4036500f89963462806c03d1f3e34f2805c625080d33c616f8cf0a01302fc0fbc75d10be1d2402c81f6a00f106c1ca83eaa00b1c343ff880510a21f643f38767079602fc1c6839305be106c6c44aef8ade2bba801c2df06b6004400981b307fe0a625c1c4cb0e3a2e0a560c0591581400626585d09f73059407d88511f7121c60b288709fff059446e4fc19f82372c2258dd49ffb1d7405f4ffb8e9a21443d882f69ff301640384ff79a6e0b646c14ff584363df27b6c0bf1eda0bda7f9c35b17093fc617f82a69fdf3fbc17282e71add3fbe6bf82e31b693fb60bc8dbc9fd702fc7f3c75d10be1d240364fe59b06362438e852718c53f8e38e835b06ed3df67be82569fc320443cd82569fbb05ac3844fab84b63e6e79c82f6909b218c42686b69ea705ac46e4f1d8e1a3c6e184867c9b7b01646de4f178e6a1ec2784cf7300e1379625f85650ab936f601980689b47059406982d70e11356e2e286809ab3364c56f8d689aa301640354d3f8d861c44366808100fa020c6a18cdf1b12361c15184cb09c6161c6c5856f11f934de16f82d51b292e062b784cb170134363128dd099e30b9c6c94cef846a1a0c6c38d991b520b7c06a82f6998315bc238470980b23304408879b04aa003c0028708998301643a887751f552b3e22a8ace99731cfc12d4cb59aa21a746a94c998e3a0de264bc83b0fa9323e6a18adf1a7d1e36386870f1ab21e346c04af395e634f256fc21f15bd2e5e3f383c89603018c268815a95e70d6c6c947ed8fb21fb2578c70d0e1e0b0c1534aef817e11c4270875c95cf36041ad8d9495bf1c3438782c105512aae45a81fa932301646a08cdd01a607ec01789910f0d2a8636586c30bd125b602c80cb12d92646035883b0e9d25b6043806b11bf1cd43ac48dd81f6052a149c0810525236e7bb8fd103211f2e43187ca90e3016406981e303f6052c437cf9b0f0905c638781bb12d203fc0ef80851eee3f7c67781711a15215e25f855d1a710b1e07182c71e2d202e1be8d2a901320244bf8b21022a2852404c8090226045c5234809936604644a948039e1201aa3fbc39307911f3e34f867c8f93218c405476b90b2215a3b4c765017d173e6968f771a2915ae1be8adc88070dbc1c342f19a123f4467741bd9012204c437403d837a00f418942b780ba1c343878f7b04aa368c694403d837a00f415b8d2b05e2349c16b805d0e8e2b74053870d0e1e2a740d880c708be116c6998d35010603742e782ef1a521ec41558851042a1e5c12a42f1846a0bc215bc6cf0d861c44389870d0e1e3ddc7e88969037600941a5838b05563e3c10082f1059e25b4689816319f506f601e86cf0d861c340de82b708063ddc1a582fb0612098c57786791fc22b9a201c03d056e06f435d86c30e221c3417d83091eea2bbc694840304de098c3838d3b15ce17d457844038e1a349c16e8dbd0b8a196c33c8232856f1c3417d8af2837b0bec0de41fd84c60d1a0dec1830d761b3c36586c30e261c341848aef068e099c13782631a7616f457385f115bd00f636786c30e1a1c3c01e8f1d037a1da40fe8f7706960c241318ba1173219e47f041fd855a3dd40de870f0e1a00f446f88db1a5207f469382dd04360a643d1828790a21e5c7bd41fd8d761b3c36587130e1a1c3c133826f1a4a0cbc2de8b0104622e5a0dec03d037a0c4a0e8c6830cf106f61568f75037a34a469582af0562349466b804b014e1c3438781b1013a2374388838b0402100c4c841bd855a3dd4386870f0e223ddc7e8828b0376344c67d838b02c608044c8403d855a1aec36786c30e1a00f43e488670f4a1ee43b48f75153a06f47bb8fd105160d2c198826303a2)) (q (ReplayFast.packedGroup 6 0x1c34229844507fa10b41fa90691ad3413c33e442d8e1a117420d83950abe105c23f82df00b235dc6dc803500da1d2442f87931ef50ff63868ba508ba157c20b847f1bb9022e5d2829708ba157c2b28563097e1c3420d8395071a105c20e87f705be07ac03f8059017e1d743b0885f10a21d543fd87e71ad236dc01a83f51b3211ac21682b101150fd6386841b072a008c20b8713207e41c40634297974a0a5c6e78dc1174a1fdc14b8dcf0882157c1ad870d0e1e110c1fa83fd16e6423c7e050919e220e22847c70d0cfa12146e14dcf8882157c2b281eb00b2112c2228dcd1e2215dc6a58dcf02f622d603888b503fd0a5e14b85251b8133be2af85650e1a19f46778ff585d21c34819867d0d0611c26e9c56508d50a5e3fb82df00fe07ac02c80bf0ec221443f3875f10c20d6c5d282970ac612fc1e4877b00fe004429981aa852f1fdc16f807f03d6016405f82970a4a3fd43ae885f0ff62e9422c8dcd1ba6366c344853108d9374e03f81eb00b202fc3b088510fce1d7442f8749211a417c2e3826f1ba5423602c908b800e01b27fac2970fee0b7c03f81eb00b214946ba835d1fe9413e34085dd0d5d0a5e3fb82df00fe07ac02c80bf0eba217c3fd8ba50e1a0a5c6ea84610cfa413c2af86831b9a35762b28470852f1fdc16f807f03d6016405f876110a21f9c3af88610f421dec3ae885f0ff61d241ad8ba52006357467283c9083a0fec21184bf20220a5c2b182ad018611840508cec9abb01646ae8de588b211846ee4ce580b20f246f2846a8fef07ac5d2807f0e1a1c3c3fb845d083600a467282ab2115237e46f808aa1171c3422e855f082e361c222847f1b15339622e870d083600a438782ab19c935a602c83c899cb11742af85650e1a106c1c68417083a01646c390130fc61f9c42f88510ff61d8423580bf1b1641a467847f7974a1fdc7e08d6905ce07ac5d2807f00b202fc3ae876110be21443fd87e719ca08d46c48d871abf08d402c8393202611646af8d8b1b021a242388de50791404e02c8d5c9abf08d422c8d8b0e72171c1378d9099cb35a417381eb174a422c0d18ce503d601fc1738059017e1c3438782a7055a1d7442f87ad05ce0bbc6cc4ce585ce07ac1fbc07f00b202fc1fb8ce49abb158c25f83c899cb1d7442f874900b21c3438782ab043e404c6aa43f780b21c3438785d3055608547be41a380fe016405f870d0e1e2b7c57882a705560ab410a81a307ee370239bc0ed0b110fde3af88610e6e1d7442f875500fe01646ae8ce500660fda0d1c07f00b202fc3af88610e6e1d7442f87551abe00cc8178d7519ba0e4c0d1502f80b240ba6afc75f10c21cdc3ae885f0eaa01fc02c8d5f19b60e4c01781a38346021a845c2e700fe07ac02c80bf0ec221443f38d891ad6361c844c0590726174c1e88739097e362c841c4590ac535a65d287f71f82364c11a836f1fde07ac03f8059017e1d7442f874919630164386870f00da00bc0198ced196235a26acc76110a21e5c6c982351afe0dbc7f780591ab2085c12a47f783d601fc02c870d08c2157c2b29083046a19f46c390870d061fdc3f187e710be21443fd876108e202fc16c902aa107419c8429083210f421c6e08d87088640d46e15087889611146c490351b99421616c82e31ad9420e23081eb00fe016438680bf0ec221443f387970fee356e6ad8dc580b21c343878d731b8a361a3fbc4610ac612fc02c87f71fcf362481a8fe6a0cf1184831c6cb0d861c3433e86810d3a17a2816c0ed018d2e96833852320c6371c8168ba506ee36c483781e11a9e0df4053506f9bd20b84229807f00b202fc3b088510ee241bc6bd83b106fa0cf46a78fff1a3941be170845300fe016410d902f8ba63df21bbcba500fe07ac1ad8376974b032c06b902e86ef37a4170870d1b8e114c02c80bf0eba217c3aa83771b422b043ea8dd90546115c8378cea8fab1c44389870d0e1e119434486ab174a19845d043779bd2371c22982e100b202fc3ae885f0ec221443f3879721061d8c41d87d50ebe21843d087fb207e37641bb905f0b8e09bc6f3437785c21c341c6801308320a6420e83770cb211b2841cde905c2371c02c8fc31af540b683385231bd2371c229807f1b1e08d46bd82e50ba640b48368db103d6420a816d02d20c5420e5608dc6a10317b483dc5d317313e1e03f805906fa353c0f08f86a0db01fc02c870d0e1e08d47ba8d7b05560ab4172821504aa1e6c3c9881110be1d943d680bf05de07846d0837d1a9d0fde836808707ee068e0d18014a0df0ac483d466ba0de1a2483e866aa0ff05e446e8d1aa0fb016438690190cae41f280cc0590e1a406283ec47108da150c20e83c9071a1062241c483018d406682f83cf071a150c80c8418a0f740748365079a07e0df46a6507782f207fa83acd6f06fa35040bc81faa07f1c3481f5073872a41c6071843ea07f115c078903f083541be02c870d0a9a15141e4846b071a107420c4db5816236d21bbc23519e20dda816c70d0e1e032406a80cb01ae40b41558021018e115c6ce8af119d141b6017808aa0a3034c06a90511a953f8e3b1883b0faa3f8a835c0591ef53f8e6ea82e103da3f8a833c70d0a46418c22f84170836371c20e838d20ce3764834c45f0e1a106c011904da09a19f2833c44501ae1c3433e86810d0617142368f1920bd) (q (ReplayFast.packedGroup 6 0x177435787b520d215dc64884df2082365469b90651b552e5e0e181a101a2022c5d2807f00b21d9c6da845303522dc43f388510ec202fc0f080a705e92dd623f841694530e341c98ba11b991f566d685771b5d1d9e0688fd88e6f02fc3ae876110be21443a487e721160f2217acdad1e22351a0e1c1a1174a03442af85650ac612fc045807f00b211140e18235082236d41d88d831b2a0b8434484710ffe201442887d90fce1d9c1e780bf034e1f520e1c44503422e94068855f0aca158c25f808b00fe016439b8db516e20bd40d380bf0e82070a17ac6c30d9617b45ba82f48e6f016420841a1974a03442af8563011601fc02c86c30d9a06841fa8737052e28a46da8fc117460b8464880bf172e36ac5cd8dcc992306740f082c5067a351a5cbc393097e01643b08851172d2e8e11a855f0ac61b0c3668d8b1b062e6e2bb833d09bd28a6388870d0cfa1a7c28185888e6f03445d285630abe0684232871120e2140c39b4411888a1c3433e86810d06068e2e28410834303440458ba500fe01648318db508a6068c5cd81a90fce21443b080bf03c2068414b8d4b20f2351a14bcf1106fa36b20d0c08b01a2418c6da845300fe068c5cd8059174a06a43f388510ec202fc0d081a703c21f8c42f8755033a1c3438783f31b9e36e4042802f01120fec14b8a291e22076a0d4c4530ac612fc02c81a9071a0e4c5d0835d079d2e86386841a97370b946bb8b9981e21cfe54e80c68353114c80941a3811603448318db508a62e942af85650ac612fc03f80590346070c0d485d30e7e35bc170837d017e07846a041a980b203445d28563097e157c2b2808b20c636d40d181c308a61b0c36585ed00fe0f3c17a87e3034e069442f80bf0f0606a239fc70d0e1e0d742e9841b1ad600a415542f588a60bd4208c3cf1e3211c20e1c4530e1a1d743b0885f10a21fec3f3846b07920f3c20e838d08220d720d1c08b01a2418c6da84530d861b2c2f68ba50abe15942b184bf00fe01641c983c90fc61f9c42f88510f061fec3b0847108d60fec0d181a7034a02fc0d4c2e520e9068e341870d0e1e2e8c32d8b7281a3022c5d2846101a236a4053808b174a03446d484611b6a110403f805906fa35240f08179034608d419e8d870386345a0d1cba501a2022c6d4837d1a9207842308db508ba110403f80591ae60b940d180bf0e7e3eea068c08b174a118422c80d11b5a029c0458ba508b203446d684611b6a110403f805906fa35340f08179035208d419e8d8b1a36070e1708fb2835303445d28459011636b41be8d4d03c211846da845d088201fc02c8d7705ca174c0d18f7d0436362a068c08b174a118422e81a901a20ec42928daa81a32e9423084590e221c4c0d486ab011636d40e182e108ba110403f819d00b21b2c361870d0e1e17b406886250e8202fc0d38b731746196c5d040d180b2366c1ae80d08e831d8442887e70eba217c3fd805907261ce41e485d3097e35b42ae86891ab906a60458ba508c236d40e182e108ba110403f819d00b21d040d48dab06fa0cf41628d1902d63eca0d4c1a90e82022c5d284611b6a070c22c87110e261c34387862517462e6c5cc865b174209bc3524b9b8d961b0c30785e283531d045d2845d011606940d485251b560df419e8d4b10e234623a0c08b174a11846da81c305c21174220807f033a016403386cb0d8617b45cd8c9106ba1d02648cba508c21b0c36585ed011636d4386870f0c4a2e8c5cc865b0ba6171c5d0861f1af92e6e0458ba508c236d40e182e1088201fc02c81a7034a02fc3ae876110be21443c187971f8641d20e1cba508c2022c0e18b9b046a0ec46c14b9b974a118422c87110e26070c355808b1b6a11040ce86cb0d8617b43ac83f7034e2dcc5bac5d30faa35b25b9c70f05ea2e6a1fbc3f716e30b6c1728d6c8eb301640338d811ad6174c64841c3974a117422080c3011601643ac82351b12360c1c9837d067a350c7e48d1102d603ec438814b038207140e1876d0ee6337c024885f1076027c3fd87e9083a33923acc08b174a11846da845d08b2110403f80590d961b0c2f6904f16e62dc43ac8af11b0635ac1be82e521123f243a147598116338c3ac837d03c233625b8c713010a108c21d8b7096e71c343878d8906ba0a9c17a830317352dc6386870f16e62dd43308b70a09f022c5d284611b6a110406180c500fe01640d381a5209e0ff43ac8af11b0635ac1be82e51a8605e4572475981162e942308db508ba110466f875919b9413e0458ba508c236d422e84411b1235d43acc2e503450ff60178393084602243ac875710a221843f387fd19c9022e5d2808b01a6035c1fe8dc31e223522217c4591b850ff65d2808b01a6032c06b904f01aa35146dc835b0192019c38683fd0abe41c46e782a3082e3534217857907d141c603280c687fb2e9422e83fca09f33a47888cd89b9f1b2c361870d0e1e418c2f68dcf1e22352c6a98d410c4a41ea6e7cdcd1bba189414b4d459a8a3c446ce4db99b6e3c446a18af119b136de6748af11b151fde6c98af119d90ff604580d7174a11642928dcc852f1b2c361870d0e1e42046bb408b852e022c1fe442d8e221c4c3868465089235a46e543fd8e1a2e9422e841b072a36dc1c68417083a00d402c806d0e9621843ef852f0749022e0458ba5052e11743fb87110e26) (ReplayFast.packedGroup 6 0xc07c839500d6341c20c815d00a20ed409e4f878ec620ec407808b1ab21c74792c5690aa5336e0d88235011601fc02c846108be345466d8da91b0e37041ad82df017e1d7c430877b0f421fc48274d1583d607b46d84cdb88c206c411a807f00b23e1c05f8cdb00fe01647c380bf08be11840d8823500ca022c3868b9b19ba3c9416f8dab07263fb433c8683208a217c3f187790fde0f2420384bf0996130c1478d151b5e06cc0c480f502b5411602c87490ff601c4036847102ba05d4017856519fa338c0ea8f369fdb0e4c045807f00b2171439c87e30fca217c43087490ef61fc4036840700060a3c0d94f25836208d403f80591f0e02fc22f84650e1a360c8228f25061219e25cdc4650e2207d42b7858717353c9611a80590b8a1ce43f1885f0e9201c4036817902d605fc0ba802d005e00d466e8d111b1a33e466f8d8503aa12cc7924f8788be11840d88235011601fc02c870d0eba1d7c068885f10c217143a487fb0ef619e4808868308da11c47c38db11f76363a7c3c41d0e1a117c06885c50cf2030c7c38fc31b56108c78d8ce29f87022c387876706b6151c5c84f87883a1c3422f80d10b8a19e4061846500fe360c822842319be3c6e17f80a099bb351c16f8d4299b736c416f8d8e97371c343878b8518a2312c14783711b0503463b088510fce1d7c430877b0e72417c0688daa836305ec0d8825d8882097483180b108a6370c81f8fc084bb1104232844517363f0a0d8ca9d0362097466d90751aed336e12e81b102f62a741be8cdb03c241d46a64cdb82f606c478e9081016109760d8817b06fa022c388870d08ca2e6c2c3825d1a8235ec2b78c511896414c33e8c4d0cb202c212ec37d04ba0dbc3868cdd13233c6c6da41b182f60df44c881b103c2097422c8d4c836305ec0d880b100fe336c8368d7299ef01647c34cdb932205ec0d880b10e1e1c3467b8d77207e35d41c98fed05c2336c6b54cf7836205ec67b80b0932305ec1be8991211207846a45089932205ec0d880b11ae6420603f906d80b20b9405f875d0ec2217c42887490f2e323c7c3c17900d235e6002825499bb0b9403f8059017e1d844288797191e11941be87110b0e33747c3906d1b1d323e1be805904aa3dec10b8c8e99bb01fc02c82e5017e1d7442f87fb01161c342b78c5118961964660499182f606c4058837d00b2264405c81e11a82174c332825a93231b0c0d886cb0bda05ec058837d011633dc6a081791af211746ba83931fda0b846b58af119ba07144c84fed82f60df46a08179036202c40618a9d011601fc02c80bf15ca1d7c0e2886119ba1fc4578900b1ad535e66a084650e221c342c38d7b0ade31446258661189133de03f805905ca174c65c41b182f61c3c1be807f00b21c34230845b04ba06c46bb8dc31fe232e416e8d8b19b70bec1534cb9997202fa0d8c17b06fa118412e845b0e22161c387808b0e1a06c46e38d490ade2e1462582fb054e2b141468d8684bb07b40f08d4e8363116c0bd837d0e2211842c386c30d9e0d2c0458059036235ec6a0856f02f2272c0ff81570f0a309442884c30e9a35e40358185006233da0d8c45b08c22a7412e81b0915f0b747bd425d88b605ec22f807f04ba0b747f688af0726336c39c4fed8e1a1c3c2e285cb0cf21a7418182a71b21336e1be808b00fe1f8c3f2885f10c21d243c187f10802108c83b8adf15e2336c7f68cd8a0ef350c65ac56f20ed097602c80bf0eba1d8442f88510ff61f9c3cb8cb520be004c12e4cb58caa0df438685c50b9619e465a868319811f3e38687ce96eb11042af870d1f822dd46e1507b9bb241d607880c6a09f400c809c1af1fe714fc2004ff18e1a17142e586790d3a376a7f3c8610fe12e6602c8b989f87111c6e34fbb86b63ece0d9800300d93e6636586c30e1a1c3c6e38dcb0bda1c746318b9118d2244c32b835b18da3e646c34fab80b202fc3ae885f0e9201b40028f7c9f331c3438782a7060b0c140634f19a01610046c1842315e2338a6f3c61f0d493756026809e8aaf1c742ab4dcf81161b2c361870d0e1e371c6e585ed0e3a2e446348c6306b6195c6c38ff118d9347e6b58af119b9343e38e8c62974b1194388858701161c3c6f48d531ab215bc7f94b9987920f3c1c6839317420d746ea47b599c62bc46c1476780b21d7c3b0886110a21dec3f380d1079106860d085cb1af6132c68741a19bce132c68f417b8d9e1b0c1a340d183d6022c03f8011072606cc1ad8fe681172e9404580d10192034c06a80d705ea35141be8d4d08b21cfa068cba50e221c340688b9902f606841d886810bba1ed41c5417b97321d9c0bd80d11b8603c48384b999b9e06845cc8655014d2e660d08ba501a22e645cd4dcf8ece05ec5d280d1011636d48318c9f1aee367416b81c2993f1c4464f4767811603445d285630abe05ec3b38d7d8d861b346d4833d1abb140c26f476788ca2e9406887670342029c5cdc55f0ac61b3c361871106fa1624268834a972f02fc7cc814c8fab0b5c6b941c380b21c3433e86810d0617146cc8fab1ae506860bd808b1b5105ee5d280d10ac612fc2af808b00fe01640d081c3172e2e6c6da83b108a636543ea82f505b607840bd8ce5817e1d743b0885f10a21d243f3806b000e0f225cdcba50abe158c045807f0d861c44389870d0d9a19f43408ba30b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x67c22081b1052e40cc5678b751b8d0a5e0d88441089607dc81f87cf1f8107de1fa8dcc83631104222844307ea37020cfc1b1033e07dc0f58c9106fa0a5c68a41f7833e06c411a806505d201fc02c81f715de0df419e8ba5206602c451482e1017e1d84428877120ea2e6a5d2c07f00b2361c78c86669737016483f8d4c95df07dc0cf81b1046a0194174808b085e40cc5d290751b5928a683a8d8a885f10bc6c386671b52371c4c8c70f06b61c745c846679b960dde22d8dc283ef067c0d88235011601fc0fb836f067a0ddc78e80b1145203ec3338fed0ac62e8c25f82e10ba10dde0fb81b1067a0df40cf8235011601fc02c8377016228a43338fed08b211746c58dcd05c22642333c6c30d9a15042718666945307dc0d8833d033e08d4045807f00b2346c688903f05c234644c8c0bf20163f9c3af466780fe1c3407d84cb185230b433385d086ef01fc36187110e1a1b34230845b049e161c2718d8b1a363e1c07d84cb18520a3c2e841f7833e06c411a808b00fe01640fb8377203e02fc3af88610fe22bbc5cd807f00b206c411a819f03ee0ddc80f80bf00ca022c387899106b62e4438e80c701e237721bbc2e900b21c3433e86810f9e40ac2e28dad14520b7c6ef41f7833e06c411a807f00b207dc127901f017e0ddc6d684591b610dde3af88610fe2067c12781b1046a022c03f904506ee116422e8de520163732127c46108b637620fbc19f036208d4045807f00b207dc80f80bf0ebe21843f8824f15df360c6d68db5207e402c6d5424f80fe016405f875f10c21fc43bd819f01161c3c4c8835b172240240d981af0e3a36fc0088ddd049e3fcc7f149918ec620ec407875f10c21fc40cf81b1046a022c03f8d591b161c7481f85531b120e4c29b840083ef01fc22f845b1b9a36b46c5839305be0d6c05f875f10c21dec3f89012833f06c4032819f03ee07ac8168c9083ef067c0d881f706de2bbc4c88dc70ac635f42af4aef83ee06c419e819f0d861b3482789911e3a41bc2b18d5d0abd26460fb81b1067a0df41b7819f046a1c3465a899091bb414c33e41f7833e06c403f805903ee408c05f875d10be1eb43fd88dd15de36a45d2c23501161c343878dcb07ea361c1ad8b8b0c4a3702577ccef1b8d237603f8059036207dc81180bf0eba217c3fd88dd15de36a246ec19f036201947fa856f205a35220fbc19f036208d4045807f00b207dc46e901f017e1d7c43087f11736360c6da900b07ea36aa5cdc76110a21f9c3af88610fe21dec0d88235011601fc02c83770ac612fc1fa83c91abe00448144377811601fc6f48d8f06ee402c6e848dd836208d4386867d0d3a104446e8db0882301642b1855f097e159420848dd88ca019c3868d8f20c2401c6e841f7833e06c411a808b00fe016438688dd203e02fc3af88610fe22bbc6c18db5201607dc6d54aef833e06c4032902d0ec620ec4078541036208d4045870f174a1c745c8855306b615bc6a148dd833e06c411a8065011601fc02c870d0cfa1a0c46e8aef205a351a577c54117362bba46ec1b1033e1c3434085c50cfa1a74341823500ca40b4232807f00b2019c38688dd19ba02fc80380d091bb4014660419f836208d403f8059033e0dbc1be8c91067a335446e80b11b0e3c6617080bf0ec221443b88d171ffe352265ac07f00b23c6417080bf0eba1d8442f88510f061dc47a98cb49e33016483b8d431a223ee43c248dd80b211846e38d171a9205ac2b788dd10df21bc0ff4cd5833e06c419e836f06fa324411a808b00fe016466a80b11e323fb422e904f05c202fc3ae875f0ec2217c43088510f061fc43f3877120be12fc2ae85652016352c68c816503fd402e1c9900aa0bf0f24008839302a63462827c1b1067a0dbc1be8c91046a01646a1904f1a213fb68378d8e9e33022c03f80590d861b342a08f1909c60b8405f875d0ec2217c42887830fce3fb42658cb5996a342a7f6c70d1fd933560cf81b1067a0dbc1be8c9100b2118466a8d4f1a3a413e0b288dd0eda217c7ddc74900e13356366819f03620cf4361846109c611941be87110b0e0dbc6488235011601fc02c870d1e32335405f8f87051e31a4625854718513e1e3878b91170a151c5bf4cd588be067c0d8833d06de0df464880590ec221443b88cd51a9634640b280fb0996053266ac76110a21f9c3af88610fe21d7442f8749033e06c419e80c3011601fc02c870d07261ce41e484010b8a132c20e84230cf2404478d8cd49e331b3436184e308ca1c442c38d431a2215bc2658c2499b707ac6d4419f833e36a40d8823519b6067c045870d0e1e372c78c8d8706b62e2c3128dc708ba370278cc2350e1e1c745c8835b1b0d067e66d81b1046a022c03f80590e1a1c3c7c381eb192234546c18db508ba36ac1c986251e322e2c3f9819f10a20ff4530874d19c6075454f8cfc9f0f06c411a8cdb203e022c03f8059017e3e1c3af88610fe23eec6d88db508ba36ac1c98f189f7706c411a8cdb203e01fc02c80bf0ebe21843bd875d10be1d247c3808b1f76411611a8d8f08ba357e3b088510fce1d7442f87fb046a35646af8d889f0f336c0d8807f1f0e36d456085c704de36ca7f6cc29079e19846164f8780fe016405f875f10c21dec3ae885f0e9211942a0846301161c343878f8706b62e4480481af03661c746df81c101ea) (ReplayFast.packedGroup 6 0x3e4068819f00b206a422d9069207608cc19e8ba3035e361a119c0f901a206a422d8fdb0e1a2a8434041a98e1e01643868d8b046a3dd41558d77055a085416b8f828347067c18940f9833e03e405380f901a2067c6ce845b206641a46cd845b0e1a1a042e28059072641041e58d130fc6217c0b58fba81f3067c6cc819f1b2a07ac03f80590346369417380bf0ec221443f380d1011606a411a80f8835336946ce876708b206a20d1c19f1b32067c6ca81eb01a2367481a80f981f23602068c19f0e221c4c23280d103461abc30f81a3889211146e584410e1a19f2068c19f0346029c06841c38d120bda068c1c301a208cc6d4823508ca067c388871303461aac068808b0e1e372c6c3868906b62e32119c1c308ca067c388871303461aac068808b04650fd602c8f6e861b1a2438e8c6c84671b2c3618dcb0bda1e320e1c19f01a236620d1c0d108ca067c03f819d034636640e18235030a0cf42308cf51a2e0c346c341c3833e366411987d5038508ce03f805908c235cc6e382d703da3f1405f8dc91b0d068e0688465033e022c03f8059034608cc11a81851fee118422f8d151b8236a46c380bf0ebe21843bd87a10fe2400c21084008467034466d80d11b5203440d1807f00b20b6405f875d0ebe217c43087490ef60fdc03f805901a2068c16c80bf0ec221443cb82330e1a356a119c07f00b21c342308d151ae636a417180bf0eba1d8442f88510f5a1e5c11985c520b108ce6b98059080a37120d1c19f1b310346232819f01161b2c36187110e261c343ac86ab01a20ec411985ed0f1a1d046b685d3173e3172068c465033e1c4438987590d56034404580590efe08d41fa88d703d634546da85630abe1a243c684bf0aca068a46bc7590efe08d480f808b033e119438887130d560fd4068807f00b21c3405f875d0ebe217c43087fb0fe2235c6da8d830d12402c236901d1b55235e3ac877f046a407c03f8059017e1d7c430877b0eba217c3fd87490116067c23287110e261aac1fa80d111ae0fde1ad83f691af364c3448c6d08e21c742b2855f1b1d1dfe232819f0e221c4c3ac86ab01a2022c03f80590d961b0c7f785ed0efe02fc0f58db50f1a36523bfc6c30d9617b47f784650e221c4c355875d0ec2217c42887490fce1e5c5cc84bf0ac61d9c3bf878d8d121d023bfc0591afe35e403647678d861b2c2f68d951ada36946d0871d0ba6318a3acc0d108ca067c38887130e1a3f3a0c2c7110e261c346b440f980fe01640cf8d37017e1d8442887e70ebe21843bd875d10be1d24142808b0e1e2b9c46b81b301ea004400180fb079201ac8238d1281a311940cf808b0e221c4c38680f9046a03441d886ab07ea06140f58d151b6a360c22e86891b56189463241858116067c07c823501a20ec423287110e261aac1fa901f00fe016405f875d0ebe1d8442f886110a21d243fd877b0fce06141fb835b1b6a1a243a6c4710a6e11b21fbc08b00fe01647d943f58e1a1c3c5738da517162e4432c8b8c830b119438887130d561c346c18d811b261a246368c650e3a19846c7873908ba3622068c0f908c2034468a833d1985034622f846101f208d40cf808b00b21b0c386870f0d9a034419e84e3035e061416a835d18520a3c5bf4185833e01fc02c80bf0ec221443f3877120be0d740c28fb11a3906160c2900e86bb36842658d12835f363c6c48d1107261dfc26587770fda0f22068c45f08c2030c232819f011601fc02c87110e261c341ae8d37017e1d743af80d110be21842e287490ff61dec33c90110d061abc238846d083a0fd46e88db108460d6c67581af0382027a1fac56d1f8636bc6d5841f07b2369a1aec45f08c203e411a8465033e022c03f80590e221c4c3868d831b1e36046c482d9072602fc3af80d10ece21842e284c30fe219e46c684010d5e107c1ec8d8481f311940cf808b0d961b0c388871301f21aac2f683f706ba07ac6da87410d120fd23a0c70d18da31943308c5e87eb01646b68aef0ba619921aec19f01f2029c0cf80f907ee0fd4142807f00b202fc36186cb0bda119438887130d561d643a68d7b1ade35fc22e835b0e820d745b94759850a067c1fb808b0e9a35bc4c88d7e8e9b01fc02c80bf0ebe21843bd875d10be1d24045819d1f5601b42e980031b6a2bcc0d947339b2a26446d243f79fde2dc411943f5833e067423280f907ea01fc02c80bf0eba217c3a483f719610fd636186cb0bda1c4438986ab0eb2364a07cc19f00b21c3423080f9017207b46bd8da105f241746c742f98e1a1c3c15582a703a308541568f8281f311840cf807f00b203e46bd8da105ae02fc6e48b7481f3067c07c828503a2355c16e8d6c83a303e422f819f00fe016405f876110a21e5c577818520d635d20c2c07f00b202fc3b088510fce1d7c43087f10eba217c3fd808b0e1a0e4c39c84070792171425f86791f9a1a0c14684710aca3e1a07cc70f08be067c03f80590e1a0fd415582a7004a085410f82ad16ea03e416b8d751aaa00cc03687490e9a217c42887e30f621ce417c85c503a103e6062819f00fe01646cd878d072600cc036874910be1f8c39983c9002a12fc26584c301f2344c6cf8cfb030a056a5bac70d0e1e0fd415382ad00b202fc3b088510f2e3dbc577cce71ad90fd602c870d1b0235ac16b80bf1f56416c3ae419f85d2)) (q (ReplayFast.packedGroup 6 0x3ddc1a7475f8882022c01e870d0e1e34f46938d331f3e020c57882ab19ae0854065902e834306840c1873c8e7f01646908cbb1a0d1cf60458d308e67346468083ff810200c40b08f8c834301ac0c181a085f33ddc36786c3069d093e0f78d211a3208ce3128d108363354c7c78cec8343035c220808b007a016469e82e7034208d454b8f9f08ba05ec69c80bf0e3a1d743b0876310be214441d87fb0fce203c83e8f248343022c69e82e701ae110401e86cb0d8617b469385d303463e7c22e8d390342343a0d1c08b00b22bc439e8cd68343022c69e8d270ba61b0c36585ed05ce035c232844100b205ec2318d390e3a24e405f875d0ec2217c42887fb0fce4062035c08b0e1e0c4c3ac81a11a5a2b340df801f01fe06c404585cf1a5a1c3c0df80ff19fa05847f480590882117c2308dab1b6236a41c9806a83433c740d183130eb2022c361870f0d9a110422f846102f608cc0d08d35049e37347bb81bf0106346c27180f5099630b45bf83710ba108ce045846102f61104189875900b20be404082df017e1d7442f87490e7d0686045846102f6117c22083130eb21c3c0d081f71a66374404082df046506860c181a0865f132c80b41a1834208d4045846102f6110406183130eb21c3469482df01f2034420e841f084617146978cd70cf2013478d41a1811611840bd845f08820c4c3ac870f034235d40fb8d331ba20b8c04082328343022c230817b08821c34387832f1eee06fc01282ab03420b7c1718d6a83430e4c04183130eb2016438680d1017e17143b0867910a21a743f381a107910cbe045846102f6110418987590e1a349c17180d10b8a172c33c869d1a75068e189875901161c3c0d18d2d159a06fc00f80ff0362022c2e78d2d0e1e06fc07f8cfd02c23fa401e80590882117c2308dab1b620ffc6d441a386261d64045870f065e068c69a8411959a06fc00f80ff03631ccc06341a386261d64197808b0e1e068c0d88d31159a06fc83880ff0e6506c61898759065e418a0d1c70d06261d64197867d0d061a042e281b105be02040458059088a10440bd80bf03461d743b0885f10a21fec3f3904b08da40746e847598116034c06580d71a9a33a47c78d34865f022c230817b08be11040d882df01020c4c02c870f017e1d743b0885f10a21d243b8873f065e34d41278f77037e346c07a80ff0e83132c80b8d028e7f022c02c870f1a623ddc0df8d1701fe33fc35dc03120350cbe04580590e1e068c6998dd11eee06fc68c80f501fe132c80b8d0084673ddc0df8d1901ea40020d8c31301161c3c1978233046a362c69481b1159a06fc07f86bb20e21cce07180ed03bd1aee0458d291eee344438781bf01fe33e40b08031007a016422f846103ee363c17c83ff87fe01ae265806b0c130f24217ca550e910c4e22d87ce8353022c386870f1a5a06a46c14233a0c60cbc045845f08c208cc17c81f702f60b8c189432f8196035c6db4313810611040458059017e1d8442887e7034634d41278ff11eee3e9c68d42f981161c343878d310352361a119c08b0e1a1c3c69381a91ad507de045870d0e1e34cc6c481a99f2e06fa0d1c08b007a0fec07c417b83de07cc68e8f771a7103e604180590e1a034405f85c50eba19e442f868320a9034602c80830e861ce2045c0d10192035406b80f901163674053845b0e7d022e07c80d101ae032c06980af015602b4064808b00fe01641be90791a9a352c66c8af1153a031c6a1845b1a9202c480587f310a21dc43cb8c8f1a820cf47a98d0a81f3034406b80d501a6022c07c81a902f635143998da082f706a404580d101aa032c06b80f903461b2c361870d02f640fc0fb8db51b5636a4312826f1b66178c2e38c5c83ef022c06880d50196035c07c81a302f640fc0d480c90e1a1c3c1ad8b8b20e211640fb89911a1907de04580f902f61c3c35d86cb0d861c44389826704de16f46f585e30e0e2e1c5c485f3171d06a604580d101aa035c07c80d3035235146c082350ece36620d4c08b01a2035406580d701f2068c06986cb0d861fdc6dc87b50352019411a8d8f207e28a4217826f1b22178c2e38fe4835303440658d1f01a6035c6dc80f90fee022c0d48f990d961b0c2e985ed121a318c38e907a8353022c06880d50196035c07c81a30d961b0c2f68dcf0ba61c3462e8c630cb211ec3a041a38e1a1c3c6ce8dad1bba36dc1ad8991171637643128dcd08ba07da07cc0f908b61f3c189419f98821f9207cc0d101ae032c06a80d301161aec36786c30e221c3c6ce8dad1a9a36dc1ad817b04ce09bc6b0832f0e0e376c57d8b8f06520d4437f8d03131606346eb40d1833e068c05380f9088203440cf870d0d0219f434181a9046641a413180bd193e0be41fb8fd51af50fde02c8f3885f3366c2268da08467067c07c870d088219f434087110e2618220d4c44104660be40d490691b12113464f8d8e86ef1c448488de885f340e484342339b3a40ec6c040f9833e068c07c80a6835f016417c40f9834603e4068819f0e1a06bc16a823306ee116c34082630e1a068c0cf80d101f206bc16a823306ee116c33e868300fe016464f8d7b03da3db21bbc07f1aee0cf40c28d1b06ee093c07d81e9200108ce07c81af05aa034403f80590e1a3dec3cd87931022217c3b287ad017e0bdc0f68683049e19f20d7c1a306de) (ReplayFast.packedGroup 6 0x1c3407c81a100ca08d415181b103f602ac05d81e502f611742b1855f1742105c3da84bf071a10747bb8d2b1a6234f4691857b079234d43f184e1065d07ee386808b00b21b0c38887130e1e1b340fd8dcb1b3234c46c380d51eee06fc040802708361064220845708ba107405f8dc30d56371c271875d0d120c3438e885f188a1fec2a1846e83f71c3402c86c30e1e1b3411981fb159a06fc3af802701ea03fc20d84190882115c22e841d09c6093c17c835d017e020403e8d111b1e337c7c78d3e86bb01643ae876110be21443fd8771065e346c3a08dd8865f1a2423642f980b2364c69083ff1a0d093e0e0808b007a3684689835d19f636046d2871d170600c40b08081051a25b4561809b19c107ee04580591a56342454b8d3d01aa114c05f875d0ec21d9442f885110221fec3f3883d03f62e841c683c9097e132c2b18d388467022c02c8f771a562a5c69e80d508a602fc3ae87610eca217c42888110e921fec3f3883d03f62e84013838d072a34bc01a904883f7022c69e84531a560354388871308ae117469a86ab1a7219ac18641b180ca1c3422f904d0309068607c808b00b2068405580bb02f611742b18ba10f6a12fc1c683951eee34bc69880350c1201b20d0c06b210a022c38781a11b3234c46b980d51eee06fc07f8708834301ac07c86cf0d861d9c84281830116016469e8d2b1a4e173422980d51f561994005825683071c34045805908be40e45d08027072a25a46978d2b1a62349c54b8d29006a0354036874910be1d743c980bf080a11142e285cb1a6a19dc34d8d3a81f3022c01e80f9034208d43338f77049e03e40d082350cce1c3c0df80ff00d61d7c7bb8cf10306016438881b11a3234046c4803102c202040e380bf088210b45678dcd212237420e3c059100506c607c81a1046a199c38781bf01fe01ac3af8f7719e201643888083036202fc226844f088637a48488ddc8363022c01e8235046601643ae885f0e9206c431286bb19f106c63ae885f0e92016435d8d068343060c39e8f77034207bc68b41a180d603e40c18fef0e7a1c3c0df80ff0ebe3ddc3e780f91fde01ac0c1873d034206c4226844f08860ddc6ee41b1838e020c38781bf01fe03d43af8f7700b202fc3b088510ee206c40418372836301646898cbb19f5068638781bf01fe03d47bb87730e7d060e07c806b011600f40c182350cce3ddc3af824f0cce1c3c0df80ff1eee33c47e0805905f206843998d8883431c3c0df80f51eee33c4045803d00b21b0c3668083046602fc3b088510ee206842b1855f097e137c2bc8171029906866788059010602fc3ae885f0f061d24045803d1eee08cc38781bf01fe2b340e084590ef606841fe86251fbe07ec0d842f98cce1c3c0df80ff01ea3ddc7e0808b007a016417c8083017e1d84428877104660cbc3129031202e341a197c05919f20cbc6c742338466348217cc0591b1234646808dd1010205842658b96830703e40358fef05f2060a1b9c2ad07e9060e36186cb0bda3f0404587110e2634f46958d331a4e174c0c181e502f6348c78886ab1a6a2dcc34483731949060e2e98083011634ac06a8faa81f301ac045870f01f2060c3ea8065030a34c456681bf018e03fc3f247099a2e1c2467f418381f201ac3878183159a06fc00f80ff0faa061406387e581de03940ef47d581f23f623e7cd751a323404384c1610e111ed604586c30d9a07bc0f2817b1a16158c2af878d8af2137a3afc0d301aa2bdc82b418381f201ac045870d1a5634cc16c80831fb2061434085c520ca07940bd8f111a4503e6035818301f10a8e69b8ff71b0106863ac805919f21aec68840f9811611840bd845b0eb2110406180591a5634cc69a8d3105b2020c07c80d1083a107c21185c51a5e335c02680a1055a3f32035c08b007a0164386870f00d6068469685cf1b6a06fc7f4802701fe33f40b082a301020b843128dab0836110422b845d0eb236c40f88f8c854706a40d0c06b0e261c340d082a3046a10443af866708ca105c20d907320e10a8e15181a108221cf239fc0591a42364c6bf81ef1f121cfa3b9c70f037e03fc07a8f77011600f402c8083089e189467c8d1102c2052c3b9883b0ec602fc06980cb1a863e3c66f42a380d63fbc0d0808b00b21c3438782a30ac612fc3c6841b0052009c1c689691a7a349c2e6845307a21fac408879b0556022c02c84051a511e360d082a30ac612fc2af806b1fde1b0c366878d1eee35723c6cfc10116016469e8d271a66199c2e9839315be0f4469287eb042e3f82151c6c300d61b2c2f68fef0342022c02c870d02f61e3420d8027071a25a469e8d390b9a114c38e83cb12721f9c4288761017e032c3ac82a319ad1e3603581a10f1a104436186cb0bda022c69a8d3d1a4e34e4078871d0ba624dc063478d80d6022c0bd8fef0342104406b8fc1011634f46938d330ba60342208c70f0821199e045900c83430684333806b046a060c3af477f9a2221c46a1475f811600f469a8d3d207e3e7a333c08b03421dec01e870d0e1e1d7c3338d31037e00941558d870c4a370481f8dc28ef7022c01e870d0e1e11646f2845d1a6a37340df8625004a0aac6c5475f8d8601ac36585ed0342022c366875f207e377469a8d771bb2174c7bb871d1a36138c2658c3e8ebf022c0bd806b1fde1b3c361875f0ecf))) (q (q (ReplayFast.packedGroup 6 0x5642880148e0f21443c8470590be3ff235dc85f106d1ade42f87ee8cef1f6c3e0466b8fb61eaa333c813101918f642388308c77211c4114639908e206a25dc86709751896433882a8c13219c40f46078fb220a22e7c7d9100917363ec87e08b87204441345c190221f1a2dfc83b101d16f641d87c48b7720ec3c344e190c21f7a25ec8610f1d12ee42586b6802b1cec00a406981a6016403444b986b607ac16f8374896f017445744b581f6016c570446f8dde3d9a216c6d90e15104636d85bc86671b7c19944058e1a18ea1b5c70f06d50ffe36c870487fb1b7425b43f78e1a18f20adc06302b50fd636d85ba87631b6c2e143778db616fa1b9c6db0b810da636e84bc86bb1b7425c43358dba12d2198c6dd09750c4e3868638861b1b7c19842f98dbe0cd217ac6d90e0d0bc63878368858b1bbc30342b78dbe3cc201ec03d19950a8e01e8cc8852f00f465f428f807a32f2145c03d195d0a1e01e8ccc80d32aac034425d8aea22d2127c5a1005502a606a80a883ef038404f809d03ee084a11ac0d905dd08ce398838483f73e8c3d041f78e623c2a0e8c651086d071e40887d6836303547ee41af8f2e21443e941a98a8e2ae20d1c7d90ff1068642f877882bf03dc0af814a830b009c1e2406b8e1a01aa0c1c0fd09bd05ee4e8829882e31c4c386870f13860a9a05fc763017d058628d858881f303c46cb40b581d2031a045c48b0b1101c603180c680d72a8433c403d80d603e4038833d007a022c1be82c502c21174208408b807a01c40d0806a807b01ac03882350e22022c01e838b1f1e2b74127807100d600f41d8808b00ca2b34388838b040a031c230833d01f2344c0f88da0807b022c0358071067a08d41be8411007a058423080b0811701ac038833d046a03e41628cf50cce0df40c2407182f601c407c80ab0172022c6938d2b016a06bc69440b580e2022c6958d27016a34c407c80bb015602e4035805902e202c42e68665080905c607c80ab01721c3422f867d0d060fda05ac17b016900f607c808b007a3f243128fca82c31c3c0df80f5159a07047bb80f902c221c40f88d4e82c3342c0f38d1c816b01c407c80ab0172022c02c870d0e1e349c69580b51eea074415540b5811634cc07c80ab01721c343338d2907ee02d4341879b0cfa19e4408845b0b8a1fac69a87391a6101c607c80bb015602e4035808b0d9e1b0c1be807106963ddc6938d2303ce34e469890670162199c2e981a281f301ac07c817102c2060c0d0c1b10761060e03580f902e20584387833d046a0df40c18acd037e071c20881c101ea117c3bf82e10161060e07c806b02e2058481f837d067a08d4032870d011600f402c8d31152e34a4684829702d6060c05f82e1051e34f40fb8f470cf9060e02c8fac82e301ac06980d7034241e43af416182f603e4038806b0116349c69582d70306029a038c06b0116016436786c306fa0d2c7bb8d271a4605e4038874910be1e4c15b82dd05ca34a481c8d3c81f301ac045803d0e1e03e411a833d02c21d6482881a1159a06fc3af81c101ea0df4189877f0c4a02c20b0c06b01f20cf411a8711035207ec5668fd1038205c41c58f8f15ba08cc0b0824f85161d1a0b0c0b3011600f467d8d8119c200c40b0828912d908ce68982d51a2105c638781fb037e03d456681c100d63f44045803d00ce1c441be841102e2236c3bf81df05c20a3c14480b113162574189846101360c0c2c38987132635944c641fb80d6022c01e870d0cce34a416a828f1a560df418988dd03ef34d46918d090d861c4438786cd08c234e42718587170234c20d4c0f90e1e019402c871103522b340df80f5038e0e2c10280c7088207ec05f8081010607da0fdc0590eba1d8442f88510e921dc47de806b067a022c02c8a9f05e1071e38781bf01ea2b340e0806b1fa20cf411a806500b20df420881710efe030c220808115ca02fc6798031038d06a603580f9067a08d40458d330cce2a5c684816b035234ac7d8844b1a6106a6035808b00b20df41898d231a6a110c05f875d0ec2217c42887830ee207fc0a885650ade215a07cc6cf0d8603e40d481a181aa034c035808b1016348a07cc6cf0d8603e40d081a99eee0d2a0d0c06b0166022c6998d2705ae0b741728d2b1a5234f41be8adf15e23dd41898d231a4a335c1568d3502f200cc6de842311bd03e607c817b9eee2af207cc0f9011634ac6998d2702f611342218d39193e34d20bdc08b1a66020c02c80bf1f8a1d841438d2881f301ac04580590d9e1b0c1be834b1eee34cc6938d23010603e412e80be81f31d743b0885f10a21d243cb8cf680d7022c02c870d0e1e01ac07c8d2d1b2a173c7bb81bf0ebe009401380f501fe05ec6d5841b083236a4220845f08ae117420e81a90556407c6da8db1010207c41ae80be82f7022c07c85cf1a5a1c3c0df80ff19fa0584035875f1fd200f4041817b1ade08d46c182a30c4a36d40d081fb03e2078c6d88d47030b1184788818483f701647c641a1889636a20bdc083011603e42e78d2d0e1e06fc07f8cfd02c22b340e0806b0ebe3fa4054874b10c21d5c0bd81f103c636c46a382f51f1e338c211808882f701ac07c8d950116173c696870f037e03fc67e81610ebe02a43a4885f0eda1d7416b808301ea016405f814d0882113425f85631b6103e6035808b00b2) (ReplayFast.packedGroup 6 0x18b23e6c63d0f991d5622587548de308041c3450b8de2142c7a74227844e08a436b4af78af21582579c0f10925113e22783930ba60f42226c083089a1c12071c0e305860282578c367036d2bbe374872095570b0410f82a090cb219442949d180c6136a211c423083e38aa4b4c68f12bb1d1442d4827904e0f220b6ce3302da386a49cc0ef01c238c20afc44502be0f3a49ac04f028124c63218404925b03dc07d8e1c9247016c5cb491980a600aa487c59d0dee1b5a149c3010ca2024c16741fb85aa0bbc0fd8292852b0b5410c82af0529240622985c7079523c61b382a091cf0dec18e82f091bf026c0ef48b191620e2a419c20f106522c607c8588914f16342d648758bae182440a486182560c32428c1310619051607f81b6827f051400c813e906b1964390407d80fa229c299890e80fb214448c807d126a1ca443088751069222e36883f490c3243c430852d1231218603e8935121e143c577484f8e561c6a425c63f0e3520d610488338b12161407c838a8f930cd43638f4c8f8316ac385882e8ccf191c357452b8d8a1042255c6f11e9901f64e888df11e201f4272890f06d20ed44ae407d91be23c403e892d0a562154445892313a224e437187010bde17dc498863f10a22464286872d09160ff42c086a5093a19c42b142ff841e1cc42c4407d80fa239c4b4888b124601f4473884b1066199c4e88af107fa143429b891880fb222c491884b105e1c2c2c7852b10aa24e437187c911e201f438084ab0b5501f644589230bee24c432485ef0f9223c442588350cd601f4040853512321cb43e082e905fe0aec45847c99116248c42588330cce2744555452b9116248c416852b109624b2295c52b0f922464396882d109e1c34487852f10c11f263e489d112012aae57883b5066114ae3e489d10a562464480c53511e22bc4198853715551ace28683fc8a57222c49189310bee1f2440b89d1127201fc04188df11e22bc419883fd074213ec2d589010d6614ac4874af1927201fc0418495093a243c480852b8a9a14aa577c52f11e12b9e2ca824708212b961df833095bf16543404acd8df2138a464c6f90691222e566891915be232444585150a6a23c256fcacd13a22b84478853512312b3656f8acc95c30ee41b448c993a2232256fc9d10a362b7a566c9d1159a2b7e44588c986a2232412582f8959f1cc42c0408b8e5a022a566c20f13a201ec0cd4ac3893a0ff24e8c9d1121d2af632483090f812ae6286833495570ed44734aa1877e0dca4e8c5330a5e274254fc6f902ae0d224e8c9d111e12a5e39886df0e3518ae32c862a94531cc4104838693a3229c09b812d11920d4444549c380f60fc24c9c72f06120e2a3fec4e10ff926461d085aa930f04d4198496d8b32165c01549698a7623c24aec53111cd243635c871a91bf14bc48748dd840e031a46dc12d07f9235e1dc8334916b1194457c50d0b01219e181838a90c71654208486191e2217e36e871a9097020c040884a90b31dac417485785f60e12428c52d121d213e04180810c8e18fc491892d1097163c316484780ba1fac6dd8f85198e002c12b483d882e106c1ca843e907720f40f4883a907b20f473a81f11d5520f60f781eb03e639da41dc1ed03d63a5a3aac39303970f2c0afc42f00d903360778d96810f016c26587571e6a054a01bc03700b60334043815f1f261d52043c1cb010d20de16c837490630354036482b8ed2071c1ba4829806a0f2c413c42f1aa1208e020809e9043194421e46698d0a171c334481f8dfe17f2127c5a3049d206e2d286d690330ed421b48138fda0f220bdc08105be0d6c0bd4811845e095a3f2c1e10fc9203e10b8dbd045e0952406c31517b5202e32183f6900b16541fa4803819600bc6a847f98e9235423fbc37f0e351c1e10c82950e0e08da3f9c4fd093a3da23f8c57508d51fbe1c783c88fcf19c406347e5805e071403447e384ae004c1e547e188c219fa3efc34106721b5a3edc2d70b921a1c33446a3896a22b412d435386a612da350c6a30d421c6a3ecc2c90e351f5e20e83a68fab132c0a947d3824608ec01547cf9f2a0bda3e3cf2d04a10d4e3cc85bd06a51f1624586ae8f83120435747b59ae21ffa3d5c6430e351e9e0128107061a09423d1c3b70c9a3cfc1fa47a19f2612d23cdc7850e6a3fe23cbc1751aa11e4e077821285230a446a8439787320e5c36b479180960b2421a80a08f1f35443c3c29109691dfe1c0871a8e0f1c1c3d1477b9f0a1d4403641f7809207540fb434d82b61be41a34345868a1b241a647799f7e0f2a3b9c6ff06ad1dc639a806c84bb016412e476d80ba3df23b3c05d1971034622580d08ccb017c332476583c63e423b1c07d1f6d1d8606b846a8ebf111c660475d85b20bda3acc0832015155e22a85568eaf11347d3415f83c6057a3a0c1e320291cfe0f18da28e7b1b64790406d80b201b2037c05900dd06ae03f81aa84ab017412a429581020a520d6c07f035906ce03f81b2879b017c1e643cb80be0f2a043c07d010d0f2602f83c887a3017c1e843cf80be0f3a12cc05d04b1095e02e825684b7017412d415380b6054a0a6c05b0299053e02d814e82a3016c0a8414b80b6052a200c0830801022603e8088811b01f4046429981020a62203c083080d1cee42c884e8e672164410470b90b22062384c8630f4d)) (q (ReplayFast.packedGroup 6 0x3d4e10785848d5b0e6c3564f4d89d213cc6174f398b2219843134f31863a0dec1b54f258dee3592790cf211e4a28ac29b8a409e4b14e429f8ba89e4314ec29a853d1461012e025809e9e3b292c29f8bb29e3717cc65d4f1984c617a2785c24705990e761ce85a49d570a0c41182d29d2f164c2ff84109cef115c22f86aa9ceb0dec1c24e738cc22bbc72ac36f0709393e37a85e29c270f9c02383ee9bf31b8c3748c929bef13a46194df387360434797841a9be314b44e64def824a00aa6f4cb6316ca2d9c6e38b5a9bcb106c22b843e9bbf151c6134ddd8782261a6edc0ff027537661da8f690662145409d4dcf8046373a6ebc4a3005537460ab8d5c9b9f031420d42298452087c2084dcd8bea32ea6e5c6d10d8a13626e4c3b7172d371e32d85f51551371608281b89b8717dc3474dc181ba0b647b74d1d848e0ec2300c6011a3936fe374865b0e3d063e0c782129b6f36dc60c4db985020b0413f4db78cb630426dac6590cc231f26d9c6590cc2304a6d8c5450a8e2f7a6d7c119022e25626d6c6590cc22d726d5c02b064a36a625286d69b4f03f41a54da58cc22a9a566c4a502b22b326d1c6611551368630f86ae88ef0c0c23b841b00460e546d08da29afb1cbc6be4da3a07a10fa6d0c30308ee024c063447788ee117c69a484f86020b4a36cc6d9109d367e3978384982f195c60b4d9d8cb217dc553462d8e7620bc3164d9b843e0dca6ccccaf0e021b9c59a4d9588ca10fa6c9c1470999364632c8aa89b1f18f443687209b1b164c6c5c6030821362632d8aee9b0f0c0c69a4d858b962a9a6bcc4ed1af118ae2fa862b10b232ea6c1c1f50705360617d82d29aff183c2f34d7d86060e126bdc76b0e0126a627689a89af3196c2a38aa68ee3035c3b847d384921f4a0bdc1eb02f5097606b825c8f4f03f43d348758be221d23a1c4510e8534663748d1899c3035c67041f78e2607da0e1c0dd0385057e06b815e810f07c4043466988a619a20d8c2d70361034606b80d0999707b46654cb98dba32e23e2c72d0f891d7e06d875e9aef03643ae475988961d622abc1f30aad1d5e02f87568723110c1c848678e5e219a39ec5f1114d1ca6394873c89571ca42554d75808235a26b9c04b04a135be0c48f369adb174c3324d6b8c3e1aa26b4c61f07d5359618e83468f931c5c3e44d6189fa0cd21ffc3350d8e0ffa6afc8410d1d357628484da99cb3394000800d104d356e382800d0791072e0e582589ab31bdc1a58d578da617a26aac5950c8210426a6c2e905011e5e06a8664845f0e3c01a8d4d0e92295478f83cb017a096a07bc16b01ee00c43cb814b017202ac12d822f1aa11e5e01887751e663e143a7825b015a1e5a6a9c6d50695039618b836a814703940514d4f88be18d433d4665839619926a6c16b00dd352e02781429a9314bc29e853b145d1bb637686e70dd6329a6a3cd450a5e14ec4cc4d45935614cc4a3417782ee37ba6a1c36d05822f726a0c5b3174a1a3a69fc8911552223a69ec57508e134ee10b82e304a9208e06f88229a731b5c1cb8d378b3e00aa553c6e3154e1c7a69ac72f0d550e461c8841f080134ce11282a49a6305e40698d50874f00fc2d483a69a5f11742af4d2d8c861684206831290eb1634453865b10e934ae026809c9a5337cc0b58e549a4f13ac27784f118091d0e03f805f098607b43a187ee9a4b22142798d2399fe223a66bc5d319ad15de2bb855a9a4307c4265814c9a3f0fd436883309a3b164c1fa4d1b842e095268cc65b0ba9345e10d876c996f0b7465b4d15803e005c36f86dd0281344e3f48dbb1e66331c004814c9a23164c2084d0f8b1a16aa2f5c72f1979179e2f586c50bcd2b9624e8ae49a1b1b8c38f4d0b8ca2026c21f48b39166234411889269a1308c42d941cb802600140e54d0787420faa681c0351aa20e9c270874a82e7018c03081729a0304dc1094cff8c4233ba67ec06300c2384c0b58e9a99f7193c38d4829871e20a267cc0c50abd33de031849d09bd33d603180611c2a38142638e1299e705bc6fc417399e633d40b981671bdd33d60318cf300c237e40b18df099e705e40ba816b1c9d33c612b88ad02a533be3798ba299db01940318315069533ae0328ce98b2617a2673c21719c71fac7c2825899c31d3c3f49027079120de0f2883699bf0b5c3b646658cca095a66ec6d10daa08aa66dc2ab063a0daa66cc21719af0b9412b477188d61dc43ff4cd58cea166c2f14ccd81861a02665c52703651ab61ce86d6830306040ad46a98d521c5c3564cc983de054a661c5030b0227442464cbf842232fa1b1c1db06c6077a660c45f0c620e7420a4cbf890e161a65ec70f0e3532ee37287009973127437c86d6996b144c7b44cb18b1e16aa058c70d0cf202c2657c6e30e0132960ed81d9009202825cbc593172d327e37c84d89923163c40a86250c4d323e32b85910c4d31b6328809b059d31961d683bd0055061600c8184988b01340524c29870a0ba43474ba58e16210a377c6ef17471cac17a4ba18e56145c7a64811902201b25cfc07b05052e6e40384cc9733083c1c34b978c060fd25c8c61b05e92e361ee83348a0b39cc0bc8df6895714142554b8b841e0e2a5c4c3090d5d2e1e28a83fc970701ec0cc47bf8c721efa5c0c4fb15852dd62c785ac96e719542c7828d0c512dc62c7828d07f6) (q (ReplayFast.packedGroup 6 0xedc23b4b418a5a2fda178c32305e12cd60318061032d2cce1bd815b06891c0e0308065050109061dc82408c2b2d042768b2887ff13941b4812d15422d3459984ef13050ece2c886570c5109061208317057b04dc186424184820af427283350da218541ff871707e90af612082bd0bde144c1ff83350e2e222a15ec2bd04824124381900d11760ecc28986151df122ee45d8b430a862cd245dc5470a8a2ca2381c64d20821c0c45d8cb4848317ac12045ff86de0e0a120c2bd048217fc09b841895432a844bc84f116552a8627c84ed12e917fe19886d5061a0af412084199bca4032120c4190c9a090430c83f507621b4c2cb85fe9177193436886d5093e2a842ffcbdd03a63652120c64d057a0da419884e50da21b5424f84a11b922a841fa8bdd1b2a0f7c04b843707e6373c6f98241043e0bc41b78f391bd1148632c8aa68833157415e86470bfe148430883f50da216642cb83310832049409a813700563cbc46088d51176232c46188c70d02151433083fb1de1379629b852d1611148620b852093ab0c8c1b5436d93aa13bc6154325836a0db2191c323064a00aa4ccc5370a5a26626cacde5087935861268376884f02146ca43c38cb234321d9c55d0766412215ec3b905790ece1e183b30aba127479484ff07fa04942138f2f0abd109e36d870f0646166436b42bd857a17ac2ae43ff8a2618541ff42bd857a109a2f5c49d1ac1109e1dc842688df0d444b842bd87723cf475682bd0e1e17ac23b8e43204e19647d985470dd61c7c436874520361b6438b86151faa1a442b8851308de19e477d4fd585d22e8c36386c90d8a0e2c1988377039e2f727d9d01b209214dc5db4f3d8a5a0af2756c2bd08ee14b429b83511bde2662721c537178137be0968d658a2a0da2350c6e30cb617d479d462b8dee098c2c986050bc9180632d8f3a8a43191c36d870f1e7a10f435083f507621b44369900717b90af61dc82bd084f11dc5e241fd8dee07f215ed0470a420ee415e86f3189d0af67d985eb158a313432c82bd1772313432c8f3111ce0a1469985230d8e1bdc19a83310cf2312427281d30c56109621384251c85148e1bd8d64857b242c3268f3d087a119404280970a462a841fa822d0bde1a344208709057a0a1447345238da216642cb8def066114861dc9047206617ac7d985210de6406a290cf3d0c9a10f475684652082180432c852103a62b9438185230dd630da756cdc90cf1148e326833115ca1b4480983f50bde3cea290c5211de2148c75645218a4214947594601991241243008c350cf236d463e854d1faa149475981d30e070da41988703111540ce1dc847706a214c4819899aa08f312c8238c850e56410481a5049893a13fc19a504787720d4481989dca08b196c2fa868c8bd71b6c32385ea9b9319346e450418db6193465e503f8a8e13b4553501984d2179a7d9c8e720323ecc20c5019877e11de326847711cd3d9e18e90188ddf0dec47386f91ecd183630686eea07b3f4c1f54c7398e62fd629a852d17e931ce7e68c0098671bdc7c14ad799062b5c6398c87046217dc1a889dd06f6239c69983451aca055c37b8c3318f618262c6873d102a18e4783860910b636fc68c84c31b9940ee1bd8386a073409c62590358a622f2a819c8e706f604b469983310d8e3592818c61907e93e7e36386d511ce0dec7cf502f89ca0d72815c1cf037140a65a4852d1679409e29b852d177d3f3e29c8fcea04714e429b8a34a03f2f2c29f8a6c9ffb1c3c7fe4ddf8a8a377a80ec5370a5a2eea80dd01b0a6214b45e7501b989e14dc5e146b58d6a0caa80ccf6705e1405e37b859f0dad405662c852d18ed404e2a68545186d40468078c4f0a6629c2807c52d0a722992806cb0b0a622cda79cd00b1b3640323e0c58f1e7217cc3e0500d968e14b459d500b968614b45a75009812e0f0421f500783a60cc21b6c2a506d9401659c852d168940068008a0f0a662cda800c52d0a7228325e2d0010a5a14dc5e250038dba19242f5500197a214c46284fff9e1a1c027fec31d19713fde2a68c2e8b631ef4385832b1fe616c27fac599047a10422ffc6470b2617fc1fa4ff3874204441984ff19fe228e429b8a709fe314fc29c8bce9fdf3fbc29b853914653fbe5e38fed8a7e29a27f4cfe917a214fc5394fe98a6e14e451d4fe5809e0cc27f1c4fd193d3f865f985311759366e3308f391efe2bba23bcd9b0549105e23b84169f872fe42968c0488ef192423b8fc29fbf2abc2968ab088ef192423b4417882e106422b845f0052361c15288e69fb714c45d94d878c96361a7eccfd90a5a14cc5204fd997de14e451f4fd59e723dfc7e44fcb8a7a3f2a7e8c52f0a762c227e7c52d14c1366e2cc8d9a9f9b14bc29a8c4a9f9714bc29a8a5a9f931984374871e9f8b14bc29a8c4e9f8717ac35c8f829f830dec792c2631e493ef603d83ee9f7714bc29a8b369f7314bc29d853517713ede297853518a13ece01482a49f5b04544c24aa38a7e2a8a7d5c53f160d3e9e29d8a349f47170c3f546f3863a239c1bd86f31f3f34cc1a34f998a7a27fa28ec51d1eb13e5e2a3871e9f2314ec58a4f8f86f63e36397830907093e2629c8b1a9f0f1bdc1a542f58de60bd27c1c8e706f63d9a7bec6f902ae13727bdc3091a693dde242858697231bcc5c84f6d890a16027b3cd331ac9) (ReplayFast.packedGroup 6 0x2f7e02881409753404c6158c4e93ab00ac0da89d489471be425146ed8dda2f7a14bc4f917510a3e14682b885170a5c147828a97a337945e847478caa0dbc554428f9eea1d1c158828ea0c7087c1544d299a5205d40b18e02a0a30e54015504b86060b4a824c6d5061940d60ad834a96671bb4599501d99f22742806cf5f062a0d361a683449b6b1bdc6d886d68c4b18943144b91972236d2801c34b1fb7042436b4fb796060a345b24da98df236a27cfc12300553d4618c831b005536c618f8db089a7134c26786d69e3705540c94db1864200aa615c54718552fbe6d88bee9bcb14d429b8bb48a87247c4898543120d367637c84a506421b5a6b5cf01005604941fe4d37813610ea672c1570689319e36a834692eb25dc2a6897497df2f842a68bee98bb41444e5854d137930fe4eb85431391309e02f8ce48203040408186d6984b0c841a3417b843605ea5efc6e5187d2f3e322870d1e252e1e27889b48813102421d483d983e27dc2758c42881320f42048f2a955b2ab427484f712c52ab655684f112c12d762f985f716b92cce3748c3c8c4f163c3134adb88fe0fa256bc48b1ad52b562978b4292d341a45ed46f38cb225a465746ef8412264a243cc230a5e31ba20bd04b057d0c960618562862f0c5c2978fda862f2fe429d8bc282c311fc0b04241890e11d4063404d863a1bbc0268241082e1bcc63b8317168a0c947a88acb86a22762192c6ef064a239c6998ad48ddf013420b82411f6e2ff2290c9d909e230ba20bc04d0482105c2968c54882f1bbc0268acb048214b44738d33203a400c62b8417184e148c62d84ed0dee377c62985f50a412b5629186c7057a2cca430c4ed10c12b2e02682412091218627c89be899b13b45f14417848201343799014809b0c7402642bd825a2e1a0d4c52d1521013615e81a9009a133462586f3190a090456b900320690136377858f0352239c1428d330a461b8437b804d15762b1456d8ad50a9a1984831871e809b133443082bd0352239c69983250a461bdc363828506f6105c599812d04020cc40ef8383009a038a20bc2310b1e400c6408629105e1c2c5ba83510bee105a430c6ef03521bcc2668c4f057a2b6411888e71a663234298852320262f3c37b900318fe32242f888a70a523f2220bc4172082277a3e0c59d1a6d133615e81a9048221842668ad70e5e0d444ee8201207513363e08861057a06a426686ef18ce08044c98f0315962d262748c24959717dc2c78ab117c22fbc118854d0b5a14a41e144cd8dde13323e0c861057a06a43e086ef0dc62b2c1a8852f158a272c118820118ba4162565c6e315622f845f782310a9a41646ce85310bde300c30a8ba88f8306a46da42618b3e09842f444cd980e0ffe2748c38857b06a46f283ff057a2d221ffcde50dba2f7c26681a9064a1bcc3878f1b11862cdc7cf84e507fe12745618335026a0e845658b470fe61f041fd8b0a87ff0ffc1da900c9f3f37940d48f1b099a2f7c1928f9f1ea241927cfcb37165615346ce8b4b2006403278dc2bd1bcb06a418b8da59f762c6a69cc52f1395319e82b8be109e226b262ec5f713263132619c4f113c52f7e0d48317169d13360d486f317be2d320dec1bd09992f7e15e8860835314b40d44acb8dea34e23c5c5cf0f152af60a3834483531bbc0d446158e5e2af20d4cc67062e1bcc5ef8615186606a4272906d025a3e7c1fe41a986f6239c69985230dee06a45658c5d04622b262c685f31e363c342d641a98dc6379482c8231035236945644de58be617dc7c68c5e9867319c61984ed185930ce379831718ce2f7c30a8ad118d230b411886e720b217cc6198c628c2b185459e8b431176367459f90031bc92f7e63383171722411c4738d330a461bdc5fa8bdf0dc641dc0d4906f159141de11890590be641ce29a8bf2a0df19842f98aa697bf13b42798bde903313b42798aac882f1204324841710312e6e5cd885298cf14b437786f318ce30ac2c7906f0a8e239c1428d330a461bdc630866120c63f22837c6f318dd41b627684f9137541ae27e8ac2a0d308ec124802aa0cf1bdc131905d8b3a17a27b1c6f91ec5218682e9066862f0c5c430832520c9419e3798fc2a0cb239c1bd8d331ece1be459950639efe18a2830c535181d417e2978ac4980b3f146024c258a5e309282ec6f31f89416e185848f0d5141663808f0d16e9415e27b84e913793ede2978c469b6b3edc6034325804a0c92645c09703bd32066da8c81191516c624a85b0a0ab14d460e4bfb8a6a2c9a5c8c52d0a6a2fea393c7271721414e29a8fde835315140d450518a8a151c4dd4d8f9b1e413e2c78628a09b188413e4ae98cc22ba2825c66b10392d0629a8b40a09314d42968bf0a08f14d42968b18a0830ed46f7448388e6120a819c0c30ac124de37289368947128c36b502787e60e8421b50078a8e36fa7eacde9009a07727dcc3bd06ed2f46603853b17a13ece29d8bcc9903195c6404f3d876e10da583c5350a6e2c1a5d9cf3d0a6a14dc5d94f3d980a14ec5e7447788ba1052120c4770482373a79cd04512ba3732794c59306ed3bc630c84109d5b08044c94e978dee17a2721c6471d2d37ce32383b09b9f3ee46e74de983b2077407080a09b9f373c29b852d174d373e5d4853117dd32d612683b097bb301c27c89b88933313c24c8c0488ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13b4277893f174222420c9c5510356241c0628561005e00c403280630a8633d40dc8891025a148c0c988ab11c23abc0d289128357007c00b81ab0282050c0318061098906ae67f81ab117e241447c8351110204b429988988357150c67f80c50ac200c40d5869e837313bc0b58ea0835733d4018806500c6007c00b84ed1dd63b1475085450356070409d81b902ba3abc25a87751f0a1a8c12c80ad000a1e3a0d5c03109da019476280631d423bac2a2876119ea007c00b8021112604ec0dc815d1d5e07a407d84b50ede1dd46208f85035632dc1ac8ed103620a8417d8edc912704b4018852d06a2220a42ec2e306e91d8667a8cff0062018c46884ed1d421d84449812d10b91d86460801f038206e475781a51e6222e21a9c453042e1de2017c76106a600bc461802f11b20d4c3b0835100ca018c37b8889068a0dbc6e387d789762232017c8d90df2227c3b0802f00621bdc45e836f0fae14d4065c8ef1b8e12ec479402f82ba03142b086c70182018c030801f002e14547b48ea11c2a236c04f81b91c8a3abc01780cb0f1d236601887610df213b429688f891870d44448419380c6018400f88bd06f6064a45ec06500c60d1244ac5390a6e225244bc5350a72225a45bc52d0a72226a0c9c1b7040204b428a819286c30c441b0489f8df2150a442c5150faf00c429a88f68f7312ec46643538ec200c437c88bf09da03142b088d50a8e1ee41a98cfd10f50d4e0ae80651d860184031802106a60d14767836f06f60a8443285ef1b711ee601886f9117e23542a380c50ac21d84276806500c601843dc8ec51c221f5c746487386de0d123ebc7d710bb05ac43d47d78a2a14d445e47b98a8a1bdc46345458ba636122a1c0310a86151c2a288f88ee322442a388808ec300c467f869f8a5a244233bc93f0a8e24122a8c06300c2007c00b8143028213161008198806300c447d86f9098a1b5445b44c58aa2230c01888fb00c6137c26288eb0a5e242a2a8c031099223ea270c4fd19ed132637c8cec898b00c447d8cff123a14041a888848977019403083090c3e0a02018c031122e11ae03283c70c1e3a5a1e3c06500c602a636986c5069500c60328063068a0dbc03083c7050200c425f8cff123a0314184891f0ac202a448d43c780ca018c1a2836f006233fc48e84bf018a247c2b080a90c3e246a054c5c5018a1a0c32d8dc70cfe13142638eee80af0c4425d4031878e139467f891d006222141a888c3062a33b44068ab30dee08b448a8ac9122d00c6018806500c6018400b802100ae02a4461834506f60dbc48f88d9062211ac2f785cb050209fc48b82fb0dee33ac128446b878e13940188cff123a1b9c032870110ca2aa442984c90caa174c25d89170b16419a054c3c7015206347ad40a980c60184270819080af018c0308dff02ba00c425f8873018a019402b834508d60644729837d123e158474a8e9b01aa0b5c054854f0aa23dca235c06500c60d140ae83c7031a11ac73d44e1825604c444f853d11d511ae03180611bfe034c01884bf10e6031402b837b123e158474d81e70a9e07fc3c287830e6a35c43828dbd096e0b5c7418e9315563a521e3ccff123a031403183c71d321bfc74e861f0c1e246c48b867f123e196c74f43c7897e33fc48e80c500c60f1c44284f1123e15848448ea0878f018c0308199032e0f1c475846b025614f444f446b803e005c1008142878f018c03081970222066409888c319fe2474373806500c601841a2837b06de0df448f88d9050209ec18885ef045a0cac3dc86771e0e217439184c3195d00c625f80c500ca018c74380311d16130c2b08e8c8063019403180311ca234040ae8e8700c237ec28a818d11d639e40698ff90ea6173c235860f0c320f7c1ec8917122a3a2474283c707461d82235c06300c201946fd80d31ff21d4c2e78e871d1e0a042708e89088a14ec23544e180c601840328dfb1ff21d2452a8e8719fe247406283d31d0a0e3c4808e910d3e246c57985f7083a340a018c06500c634040ae8e8700c237ec67f891d018a044401881970a2a01bc47587490e962954270908b1d1e0a043b883d31d0a0e3c4808e910d3e246c57985f70fad1dc6032806300c237ec0188e871d12111429d8770a117340403180610222065c28a88eb00ca37ec0188e870c1e18641ef83d9122e24547448e85078e0e8c3b84d0180c6019467f891d097e22142788e8b0a3e2214031806100ca37ec67f891d018205d40bc83511ca239e468088c2a113153448550878c961cbc18186a6a10b027c16950818dee33b283fc41f0c4d41f61748384a0cf1bdc2f64fd987722e5a66dc22719b521d6374887483ef1c640fb41c385b6070a410c09b10413f2e30790668c2b187c30a4d138e623e02670cfcb1fb108fe327823e830303f40c0443380b610ca419c7311065209e02d8d128ebb0b643b48f950eb91de62e9877919ad1d060b28ce11e661d040088003104d41ee14282caa0f30fd47fa8c649ea714447a950778d021a92837c07b02ae14240cb4d6186420c7c37b8ceb0b26419c6328d611b6121964328caea0cb023c42750139b6236a27bec15506953dd60ab8f7d0daa232206fc0df0141379636986c506912cce3718b328bc3178436b4c4f8412077a615c205071508fe2cc823f082108a611482aa926b077c0ed80ff1269) (ReplayFast.packedGroup 6 0x166c2ce830d14da41a408f90590f4e25340b78ea8909b183c6f5803106370c6c7e5906886371b7c18d830d0dee0402424c60f0f7120ae2d7824b14d208b417482750612099c5378cef14e21a9c2f38a6a8ed71a9c53585f71b86210440b85ad0b161bdc2f246a78cb61cf45d28dc28b5f092c534822d0b5e0ba41398275061218246778a708c1329bc32a8dc30bee210c6a0876b074232bc27283ec8b5f16bc3cb86830d4e182403c867f0fab183c3b7c26305011a9e338836f07061dbc79b467194e217dc37186550ee21c8453588690cea205c5ba8a6c8c1300c406344ad84c60d12175c07705d612b42d7ca6f0c3e1822254c86910d6205c3dd884d0ed616bc195849509521c041d08111205e2902304c3090e5e00c435786a70a9f116c7ae44ad944a0c44116803119fe29c41a8894d0ce21ee44158a69047a0934256836f0faa098c535854f14a22a7c369832120f1153e2fa854f0c122a9a3eaca7106a22534018834502aa00ac2cb9078895b1b8c39088690f761f541958aa9095a0444272854f14822b0c528482b8ce21ee4371822d105621241b7872110da1d146e1807b1a992126116882b109229ac37b85f70ce21a0c0188c25068e1b4c18f8fcb00f600ac140824505d22212424c771088e0dbc6728a509057094c131887514d51ee632a865b0cb229ac53682630dee1c2e2cd85e48ce319c43078a6a8ce308b43388869102e1cf430c8a688ce309ac6c48dbf06de339452886098a9a296a260c27519dd0bae38782850db229c2142c359045a0d444a6837b11ce0c74142821f1f1a29bc7928a6b0cb617d454f8a51088e29a417582b8888f17d430442eb8bea196c450889d048e093450282eb05da1304822854f1b8e2a9c0f984471055153e272803109d229041dc852b9e020cd2260c8a1113a210c41f876b1e0e37346c48dbf09ca15040f98f7506ea294464b854f017d0ae6116868f1082205c384873d14d2091c15c8a0480ef14ac53887b914d2130403b8a6f0bee19c417482fb140a203450783510462253444288e7050a0ae43d4866b0e16212439e868f14d619544494885940a29bc512888510821a3c32a865b14d6224e1319066910b0c4411888170f76342419583a1022212bc6b28a408ce31ee4534852b098201dc537869f04f614ac4498a7106a219c234fca710bee1b8c450889d04a6098c535858d0cb621d42eb863b0e6621b44218dbf1b12411434781f305b2227c34f467180f6253203bc89306121cbc2958a710dc600c41a8894d110a182c53588ab04f601dc459836f06f62894063867114da19846c78285051a0b3450248b3868a3c9c1c148ab8612182c535858d0bde1cbc018825304be09c445c8a6d1b3e0dbc1bd833d0ce2031c105886703320a8427284050caa2aa2338ce770ce20c4a260c7b914d214ac53880310da61b145ed8a0f06a22534455834706f6289418888b30da63d8c52886c5068e0dbc1a581550d7a1b2c2c586d1006217dc2608a6b202e243c0158073117f183c13f44c18dc636246e3886910d6213439984c11a3122ae29587b914e21b4c5ed8a0f0b1629a437188a1113a094c1318a6b0be622ac53788750cb608c42eb863b0e6621b44218dbf1b124114347844703e63702455c031115522e62f986e30cc2175c31d886d1ce522ce53788ab8c3e221639783090d5e1a9c141845b01d6031a431c36f04a60d1a3dcc52b14e21b8c018861314de218c3dc86191fea10441d8858b0da6164c2ca8597156629ac33c8a0f0bea3b041948e7100a200ac07e834b0692094c1b785d715de18ec43647b98d8a3bc2295c7b914d2185c2958ba28f7322143dc8a6e910b183453585f10cb6221417482fb0d1e281442088170e7a227e1188893901a283a442c60d14d61cac439886d1caa3622439c65b0be21634374863b0bae094c82647b98e560c2430e87b90d5d218e32c865b14da29ac2ca8d8a8faf092c40647d58bea29ac5cb8dc9077228c429d8a408f7310b41f082828c270c243978e430c261abc353841108b62b7a3cbc0310c1a1cac535838507160dbc3b88a6f0c3a1abc7eb86a68ee33624294873c8edf08043b0c31510a23382351c20107051a7e06e84471edd19de02990508aa30b5c3cb454581de3e72197c0dd065d150e02c8fea874f107c1d344ef88a21fba262c4c70fdd11ae07580611b2d0c3e2258393079106e60f887d4835718d433e41a58c82186443141978c8a1864573419386fa06420bac68d20fe32c207bc0651afd032e0c9817501ee00bc01880cb034a235427283c7032d0696032806310e5065e2a3806510ca17bc2f488c71b8e1ee2065c3510062032c442889081970d442a384e500ca018c1a283c706de14d443285ef0bd2065c06585150fad065e2728dc711121454477419382ea03dc2728907097622f4481836f1b8e11ac47f417582ea33fc4824175832603142b0802f0062018c0308cff0cee065c0b181751c09065e468893f00ca018c030834506960dbc18787af10d21eec195822d04f609fc30c82fb1165064e07b80311a4633fc29a851511e903de0628561005e00c403180610326065c07b81a51a4613bc69441a59e9e241207bc06300c2065c07b888109f234a207bc06300c2065c03284ed1a5222443b88cf51dd63b147508e570a8a03da0c9c5510356241c01780310326)) (q (ReplayFast.packedGroup 6 0x5fc679428581a6198a0c7c18f05092e8657089b8951f2e845478a01022e27f2547c113022a2a3a5d0c961128204644ad4b9784ce0e0a57fc2d90a851b062228d3c828701440a14425883e109235cc6b90d820d2a573c923104e00441e44a4592a2291408b8a1295c336bc7d68a1a95bf042c0db4ac9841e0e0a555c07b0edd21ce1db887281171434045488b8772222c55c4a9f877217aa3d2c50d15c107ee06e81fa8c4b0a3c14686250f49199e3978666952b1b4c1bb43b187b60ec2538c6c91aad29b671085a91c55067e3ab819f19950fd632683f494cf14e429a8a42943f299c299852f143d299e511853d16ed28965128b850a72288a512c5330a5a289252dca670a723142528c5670ae23cea520cfcf14da14cc6254a198ade079c0ff496f881610da48fc40b0625247678b81c292373c3439e49178d7a1ae478c49158e2a1c646d04913842e0962488c2090b09241638a8905018d243e3b88c2280ef01dc539490b841e264a482c5591985240e5ff84f9136123fe27984f713b523ee5258117143123e627984f713bd23de60f85f1182923d6100819a91d722ac35248e189ee26fa46dcc5d187e278a41ac4fd09b914a641a852916e90e6e1cd841a91b31b741a590031972056a46ac53b135923463078e4e9187091c460c64f082122e607382129167404c01548ab88c240b2450ca9515fe0a345ad466f81aa1a2c33747278e4e36f244fc49d0df2055c26f41bd8dd606f439140df892e1bac3d7854709ce06f2020c04101bd22765c084fb1127014419a488588c219f2439c64d076121be3748f3a90d71904818484d987a27bc2758c1490931b1c633482b8b9618223e4c6f504c2417401547b988a635b23bcce2b1c4638b42298217071e1de23d3c16702f205f47014797820204ea3b5c22705411d6e15882d505dd1c9e78b82ee8db30dbc6c146a7867a0e0a2dbc5b7084107ee10c82af03f51a7e0f1816710de052a338c08105aa0abc7b7466f85aa0bda2e6c5cd0eb50b0e16382c304551976082815a8087010c0a04653862a013c186461d8b9233643ce86070bf1182e2e58ce70795182642383cb0b730034009876c8b6b115433745498c960b32260c65d0a921c7a254c15703311096221846c8843014c128411f9ea200ac08f830c8747122c1c3c72d115d0bae098851506b90ade09b8f5a831f063c4b384f312c10a1655a8ad909ea25ba0c7c4f909ee2ac20c6c70d0c861b620bac65b114e1dc440b836f108230a203bc077031a0adc0ba8a71031e0a14537418f861218744c9842d0506039c0c7428594d61c5c32d82eb05d20bec5028387146219343218a6914da17c41428d5e870f1c5c53582eb05d2196c1c38a6d0c8229a42c685f10d1e210440b85ab07420e8c52085130f910e1e20e871714d60bac17d86830c46194c30b8cee85d70e141b78d8910da21cc5348617174610b414186c507b60dda0bac2b714d601dc0c6871705d629bc0ba86410c9a29b4518838705d20e141b78d891b3621b43a2842120890e1e2fa865b0d1e21044168c8f07f6296a0bac2b714d601dc0c68a6905d61bec35381750c8a227c50242eb8c96191c31f8a0514d229b42f98661050a21a417542b780ee063415b831b8612182c15cc26304f90ade15b85930c0a088215bca6f109201dc0c6860d14e21b8c38b82b7107e3c1c390836f070e183c131827f1e4e0d1215bc077031a18345388a6f14d2370c174860f0d3e09f20baca7114de29a42fb86e30e2e29b432c81750ca22814142884110d2370c2d78834850b205c4168b75209e08c41468a0f056e28920baca6f14da19645388a690bee1b8c38b8a310ca60bec1c2836f106a21a44368817105a1d140ba422184c63a5a0c6c18d141e0ae43068a71050a098c1108a690c0a16d474b4221831a283c3068a71044229bc1318351129a08b418d82e904e609d43dc86090ed50c6e3068a71144a0c4438b8031070a0e2c1b7820b018e19c430785f70dee098c37187b90bca1c842c584a884431bdc131864b0612191c4c9860b05020114793825104420d2a15cc22d14d60ae4537864714d21a9c3938a70857329ac11686830cb60ae41b787711b1229a4434864f0c82093432685b9105a29b433c8a31014a109464742b98cb60634507822d0e2e0e1417482fb140a0c6c53882850d4e17d45128a69057219041468a6c86371c5c2608384831b08b438b824b14d20c6c538860d14d606345378cef0ee209d472a418d8c1a0c244c9863f0c3a2e8c21686c9061a063479b82130d0203bc354431b848628141258a69045a00c437186a714d60c6c537830913263e3431f860b06de29b43cb86a90caa363c146837b14491e5e23d80ef018d0c6e116824b14d21a9c53587170d0617dc18d879706de183c1c282e904e6099c30485e686371b8c1258a69045a1c4c018905914da166c18d4797849629a42fb823b049208b401884e50f2e21a440b85b316ea0e84536864314620e8c2958a408f2f183c37187b90e411a9e38b85f3114e205478382eb14de1dc435385af86de41f2175c717061218fc7398a6c80ef01dc1758a0f0b5e20ac3cb8a6f0e5e3f1a3cbc22d049629a4415879714e21e9c53588750ee2111c129836f14a21be418a83468f4f092c534822d10561e5c53885f70dc616bc12182490062183c424884d0da6) (ReplayFast.packedGroup 6 0x172c0c38e3307b638ac1c784431c6a11441e587eb1f0a1fa47998259001e06e222acfb51c61061e1ca81871c6201847eb41878e96061c71b4395872a11261ed8e330e9638dc1eb8e31030f061c71643958e9638dc7118e390b920b9422a856d1c6618741398e270dfe17f44128f1f0d76095c1ca87ad0c4611222b6c74b1c6e0f84718856d1c591156715874b1c6e388c2e486871c4e09cc7108a6d19b21e743f686070bf638cc2218e3508aa38b41c787fa8bf71bfc2fd461d9c4229b430e474b9c5a1d2c13c82771c46388471382d71a361e743f68c3f1c721f6c67a87ef07ba38aa3a5c0e700c209a413682711c42389c71b80c71c5a1d2c22d8e31074f0e9c0c38cc28e97018471c856d0b8e1a1c71880cd07c2115c71a8e331c5e1bfc261830f1f4617f225ecfd71c721a1c647442b8b9638b21cac0ad04b50bce2b18e34801700240058cf0852b078c6af42378eee386a0afc0811c5a017c2ee8e370192030c0af8ded01d6039c05a8e311c3e389c222868b05aa0abc7d482f303ce1edc71a85cf03161b04719415f843208b471685dd1c6e171406480c3006601b43aa87490e961d44717879f02be12f47ca8e2705aa0abc14a823705e6188c536868b072a38c4215841482bf03c47188d4d01da387c0788e310192030c01985c5010238b40af8ceb097e1d3c2dd876501720b7c714833d1c3605942658e35204215826c1c1071fb51d9602c87650e0a357e70d81e50eef0cf471444e385aa0abc393414f99a633440858da901ea051c25f80650d8a177c271814f0eee1fb47168acd1cca3334318830f1c5d19a603c80c90cd1138e70d816f02ce05ac7198e1f1bda110c27141519f260cf470d816b02a122b67ee8e22829b188c15540118022004c0a688ad04ad355e3f487eb1e663e140a6800f04ad1e6e2e285cb0cfe1a7471b40b580c202d2105ce350416130c71981891c3e079c78f8d2302ba0164064879b1c520cf47118ff90e9e16ec6ab8705001609526abc1e70192030c0608d3d1abe38c23cdc1e70fa2348c0aa815d00b203246c18d571c4e03c4718856f0f3607fa6c1c07f0166000470e837500d20d646b2c1c1036d082e71a8d2314aa082c70f80670336057406483c9000e0e3c6a88e2b0e9e16ec6b283d31c6135960f3815d1abf15bc0ff4d5783ca0b64382442f879610bc7fc4d418c6a3332691c0631a4635040cd8d4d1c623f5c71c8455019a38d26a0cd411c6235362228e2c9a8311040ab8e2d08a215dc71a4d3d85ae41d47134d238fb638b248cc397123100b60328cd319a236f46a88e21005a087401a802b072e38aa66fc15d02fe2c0471947fb8796172c66f444380c2039c1f08e2d1c620f9471b8e650ad9062e0f181e11c3638740c584d10cb9108e06d81f500be110c04182791c4e340c2118cc703c6078423b8e1a8fe338cc0c58b008847340c6b8842303ca078c7148e1b067a388c68d82771c41108e681805f0106110c06d87050ff60f9406d84431c66108c3f84d0385ae340a211c3dd084534661e585cb1c6d2bfe71380dd006601b43a48f1f15fe388c16b8d1a95ff389c06e803300da1d2452a84410f9e38e4230845f1c6a38bc041830f097e132c2618e1b1c66062432e833d1c3a38a40f58afe9a2f00cc3aa47db88a21f6c71a4d0384e2388a680c623052a389261fcc3f07ba0e3c7154cfd84f2389a67accf51a0233f470d4d01898e1ff267ec0e700e133d62308e3509861ff61f28e32874f0e3c2b6860b1c4e03743458cf308be38bc21287fd074d33ce0738061018d33ae06b806c8bf317e41e5460b830e38cc1ed8e2b071e11141398e210c16337e1368e228adb061c71983db1c560e3c71c832f0d0a389c1398c8e830f039c030856d072638bc0c3881f88be031a2e1c0711c3510b606e8cde830f13942f784451c720cbc2e38e270dfe170c1e784bf098e386c0c3815b085a09b408483fd0bce21322e1c6850b8e170a2b6c56d1c72171c48086850b871fac2e1881e8adb039c222856d0792131c2618e1b1c6a1184038456d81ce01840638dbb0ffe1fac7c2844508c238d42b684711c4e09cc710826d1c4634ec673c37d1c5111c606e868b08e133961f28e36998738cc1ed8e2a991f171c53689010bf33e8c2fc439b88ba0e6a3b6c05d204a1db40d18013080d319e0408d168ff3096c3b38f1f00021fe2625c3e31c6e1a1c2e9845307c238cc37f85fd104a295478f8c4a838731743d881c298bb174c2298dbb1ae2312e1e58c418026335a408c0dd05ca1ee23edc44508d638c23d6c68705ae0854009821b1c4a0a9415682f30f6236ec4808e2c88931a1c16b87db089211547188e350f5a00142358c411bd91eb634385c905ae3e6c12b466d8002002c40841b18362386a334cff91bd911de70e81df1b89081e23b8e2903d607bc70e8e1b1b8a081c697447799a633443bf432f8386171c16d868901ba11143d887ad0f6e36ec35d85cf12020f3c334866d065e11c41c683930a8e188c20e8e2f08ee38d23e7ce2705b61a2406e8c4b1c6e1f3c628c7eb0ea242344804c4b85b603743dc8e230d1209ac710803318833fec0364c3f84e209dc71183531c411e363c684e2811f023c0ef4c3d86161abc075828298532f6c7ad804f027920d624e8834974713dc27c8bfc970714245c146638cc6382c0b58e7c8cc7))) (q (q (ReplayFast.packedGroup 6 0x38cc0d688390fea16d43ac83058c460b7c71241ad81ae38c422c8e3508ae38bc29380af07f216fc0d68553038215940fc8d6f1c3d0bf622785730aad0b9e1738e3885e7174c71642e78582388c02e81051c3a01fc00a81eb0cbe331c6dd87691f0a38b4170c5d30fc50b7e1b582aa8583098c716833d1c5205640828e1d003e0b0406480d7018e38c422b845b08b238bc71c8e350a4e1c746168c630986171c71983df1c6d0b06716805f020a387419e8e2903d6041c0848cd319a20d0c36b807f002a0b0471c82df1c6211143b481c703d6005401284b906ea38941ac863305550b7e0828e1d067a38a471682c11c72007c7eb845b018e03c435342c180be07ac03f8015003e00942298769038e3e540a98e310582031c49c80f11c3e389c11a8837055a12e41ac82a11c490b0671881eb002a116464c8e3482a7114c0748ded0f9e09bc56085c71c6d05362038359029903767ca8448816706e40a581531c6a12fc26385611c6615e42fc401586420b0471c80b3002a02e405680f519a6334416f8e2705aa0b647128e290c660cf419f86d71c36043470e82e11bda003c13882691c3e38dc0b380dc85c305ac2fe42df84ce09b41378e211bda38dc2ec84431c610b067168015017a02b417382db1c52389c1608e2f07260cf470d826d04de37b471b816b0b8e10ba160c0b305c2389431b82db1c4e0b9c7148015015a334c6688321067a0cfc36b8e1b021a3874133826d1c4237b4019816b0f1d0a46019819f8522052a059c015003e02cc71c82e105b638947138d330582388413782fd04da38dc0638ded0886160c718415f833e054a059c0f50166118422f8e2d1c6a38bc0af8e1b099606e40cfcf35061d057e00a8cd319a204140848343067a38a466d82de8167005400f8025018e02cc1558e2505aa389c0cf815f04f1067e185867a8167007c00a80270032334c668832301661a042ef85e08167009c1ac80f5021204342528e1b0836387471786810b8a38b40cf82f2802b007c0128e2305ca0b5c16e8e391c4e389400a80b3054a0c1433e40b39c460b7471282e31c5202cc1b38027003e0064191801505ca38e40128cd319a218cc1c88e350ac612946d584d7021d0e4671182dd1c4a0b9471c86351c5e188c1718e2901660d9c70e8359017a03d42938ccb0f02068c05bc407072638b2059ce2305ae389c00a801f018e0b74712802506020a8200ac01f1c461d0c71882dd1c4a0b5c71382e31c520b9471c80ad01ea00946698cd108c238d400a837d05560c8470f86330ade400c1a0869f1c3500561728e3908be38bc716839308c238d400f87431c620b7471282d71c4e0b8c71480bd016e02cc07a802700320d6419183671c3a149c665877d0f0236ec0d184070722188c7158d431c42085c00a80331bda0f7468c474385ca38e422d8d3c8e4f05fc71946b79a9e389232fc4531c5917f62fe814a8c3b05940f180f5000624b46b280688bb309bc71b8583060e41c216fc2df1c49160e0d08e2c89df14e40ff44db806609e61338e2083eb38b40fa85c704f238da0fac56f03ce07d42a08e2d071e111406b8465079636ec3ff875f0d0a38dc1f28e330b06130c277865f0e3a1adc3a18e29010223f470e8e2509b60d9c7b8440188ba02d422e84011c72176470f8e2d1c5611946f683eb0e4e174c30e4727888a035c0bc88288bb338b422280d7001e03b46f690711c46174c1728664880311747168e2b08ca02d46f683eb07d21a742ec8e1f01da1004838860b1c3608bc71145d98d3a117405a8ded088a035c6698cd10fc21714414815d02ca386c0318b010032009c08485d91b691b0606b8e231c5a085c66b879d0b9e003c70f87790d821a141ee8e368dff1e7478f87ed0e920f2c003806e8d7738dc0d08e208d6f035c02f800f07ba387c71581e71f41182e305861d84de388a305c5c50ba61f8471c4607904e0f2206dc7871ff1035e06b80db0b81036606c80d50b83387c0078dec88930b6c224455581aa0b643938375055a0abc71283591e1d037671084b50eea17043b98e3307c20f6c7168e311c5629b41c780dd0aa917f6799874f1ff117ee1358e208bf3059c70f45558d1611142fc44ef898613bc2aa85738b7e1fa22b6c16b1c3512f626583ce88931a1c17b4443815a03c4838845b08ae38b471c8e2f0b8e09b46f682671a2e3882212c5cb039510060768070834311140198ceb0ea6173c06b81a11c721a143a641a1888a00cc675874914aa117c2308e2f1c6a0e4c18784c3099612fc7198e1b006633ac3a785bb0e921adc0d084010312096470f440182b6197407a833d1c3a38a40f58527074f06b429f840084b3035c0bc8a18830f38ac1c78c8e81d309b41388e27065e38da06ec0dd1c72171c67240dd81d2388c06e844500f203a4711800f1c3e01840c388011cca09c471a8e370ade11c2074c00f1c3e018412c85d30b9638e471b84231c5e207c0748e2705ae0e9c68d4259842e09641d3c1870f310e5671783930795061e0078e1f01b6059c0f185bb0ae607fa007c449001e38b43a58e3704d238841d38e3104da389c0308e2b071e12f206ec26d1c4d003e71681871c66110c71a83db1c560e54711874b1c6e039c03085cb071e11441e58dbb0ffe003c70d80711fae117c7188e2f0c16389c06e868b0849003e711874b1c6e) (ReplayFast.packedGroup 6 0x38b400f87cf04ce09bc35d902c816703340058e35010e38b405b8e1b002a12fc2638e33021605240598e3901d237b40b28e1f0af207b4717808302a502ce05b8e1b021605240058e35010e38b402d801501ea068c23080bf1e6602ca085c0cd001638d404380b71c36005407a810b1bda003c70f81e301d238e40d1843281d303a4716410b9c5a02dc70d84c71c6612fc066800b1c6a021c00a80f5021610cc0f181ef1c3e38a414c8e3906fa1f3a14cc46115ed07b622e855a8217002c71a8027010600047178d5108ba104c3a9855b083a173c6e940cd801638d40438e2d016e386c00f8e31019a116470f80c703c603ac6f68165021612fc26385771c65042e7168015184d021e00f80c901ae031c22c8e308017002c71181ed016e386c0f88e2d099605ec70e810d0216005407a8cd319a2021c2e88081010638947178367199e18dc19f86d6810f38b406c82e7010e389c14c8e3883db002c7118e2d003e07b406480d701b238c47138fb51c72021c14cc5c703f309bc71b41ed9c5238b407a80b71c3607c4265817b1c3a042c00a85d1034638e4464871d1211002e71681ed1c72174c05b8e1b03e2132c00a80f5010e002c2e841ed816e386c0f88e2d0996005407a82e7034617420f5cce71c3d068e0138081010638940d18e2e83af059c49141a78ba606720d1c45f0c6a106a0cec8470b720f420bdc19d1c4e007c06c81d7018e05ec71180b71c5a386c0d184450fb6069a0d1c19d1c4e03640d1419d833a38e40bd8e23016e386c0f4801505ce075c05a8fdd1bd9075e0ce8e39016e386c0f4807f1c5a016c00a844108be11848128e2f1c6a1fb41c984cb079106ce19280c6834f24e46f6873f1c3d0676716817b1c46174c0438e2d08a602dc70d81e9002a01fc02d90250fda1da47c2817b05c2388a043ce2d016e386c07a801f0192035c0638e3108b2115c71a80871c5d05ee71680b71c3603d400f817b0192035c06c8e311c4e41c47da80f908ae38e471a826f1c5e38dc2e3808682f705ec71c807f016e386c0f4801500b606740d380bf1e6638b407a81530ba206e471884bf098e38d471984590aed05ee03f80b71c3607a400a805b033a069c05f8f331c5a03d40bd41a79c5a02dc00f844108a238d40638321021e129419241a3816e386c0f4807f002a03d42198fb102ce17020bdc1b91c6a1184059414d800a01b2083c831000b001412a40d38cda1d9a05bce2d016e38e400f80d3018e03241608e23020a387400a85d308a6041c70f81e10c11041e06480d5801e1ee46f640b7803e034c06380c902f638a41608e2300ba041470e807f0212041c00a8cd319a2053431181a31c5e03540d982fd0dae18cc712821b096e1e546b88d631fce331c14c81a7016d06ce0bd83411c5103566688cd3020e04240bd8e29029a068c71785c501aa38b20d1c63106821b5a0a6c01f01a6031c06482c11c46005401386810cfa17143418e2d01aa38bc20a841d091238c4222846d0f6a096a06ac01f01a6031c06482c11c46041470e8015089618240f08e1f001e19946f640d39c5a0b0471180d3029a3894220805d020a387403f801501ea035471c846108be38d471781ed0a4e0e4c05f902507f2068c1d340d5843611040828e1d002a335c2e9879d18ce1fb40f681b31c6a0e4c22e8e2e81a705ec71482c1020a0b9c0eb8ded01aa034c713837d1c3d075e70e80d71c62115c71784591c6a149c71c800f03ae07ac1f185e683d7003c70f8e2301ae38c471685d314be07e423c8c48829b11041608e23020a387400a814d03da078471a8e1f08c2003c71c8e2d1ada37b20a6c4410582388c02e81051c3a01fc00a80bf0ed2331c81283f91f0a36ec0d1814d1c7238b42e98c41036711041e541ad8e4e3fe20a6c44101ea0094230845f1c5a38d4717852719960e4c0a6417b8582388c02e81051c3a01fc083801501ea00941b781eb035a0b9c18583f902f61104230845f204a38b471a8e2f0346149c665839306b60c14203417b835a0b9c0828e1d03d60dbc1608e2300fe04240838015004a334c668817b0b8a38b41918e2505be06cc31186351c6a38bc22885270ed90c8e0f58015004e086c1ad8c67196e112c3ca8e2f1ac6106c311829883670b7c319842f0dad05ee00f80c7035a0b9c0828e1d0582388c0848107004e0bf41c8817b1c5e0c8c795417b835a0e4417381051c3a07ac1608e23020e042400f80c705fa0c2c1fc836f01ea00940bd82df1c4a0d6c29281b282f701746698cd10c4610bc36b863302f510be26b8562872306b417381051c3a01fc00a81eb0582388c02e8027020e042400f80c705fa40940d1830b07f20dbc07a80251c6a0e44717852719960d6c71282df016f188c05b43919c3a106c191c05d0c4618d40bdc17b1c490bf619182fd1c690c8e6698cd11c5a11147188323089638ba191c67f0912124466086d709ae1582185c1ad05ce041470e81eb0582388c02e807f002a02fc6a68107035a041470e81eb00fe00541608e2300ba0b9c05f801f08820bf471a87b30f320dbc0128e3101f2389c17b86831c5a112c717867f0b8a32dc712863505bd0bf62288e2c85cf007c06480d708a906b60828e1d03d60dbc1608e23020e005407a801f004a38e417380c901ae031c718845908ae38b471a8e2f0ba61c7429382fd0986)) (q (ReplayFast.packedGroup 6 0x1940bd82671c4238b42e38e39010e01b202ec42b001f003c0068ded00ba01940318e1b068a05ac0c9888880bb003c03280630bde3562008c91300661dea007c00f1c72004402e8e228023003c71c9071088238b403e8e3108ae11642218e2f1c6a00346f6839312021fa464b808303462b04055801080fb035c03e8278815f1fb43a98cea80fb00346f680330eaa38bc22b806d834238c202ec0c705ca00346f6844100ba1994716405d816e1fac7c2825a801f00346f680871c62031c22f8e2f1c5a1ce43f687530fd63e1422080d7001e388c036800d09b637b2007c00d084a37b2006c0cd1c4e02d471680cd1c4e09cc710826d1c46003471b8061001e035c71880871c72172466c879d0fda02bc22b8394801f033471382731c4209b47118217001a38dc05a8441001e0b9471c81b3085638b4717839319c60f2a007c00d1c6e033471380b5088209b4711800f1c3e017471c84611c5a38d42e581e70c1101760068e37019a389c05a844104da388c02e82731c42003c70f85c919b235c403e8cc703ce38d422c818b1c621b04719407d9c6e388c2e486550bce01f20a6c153036d03360668e3101d601840a68e2d019a38c40068e370d0e05a41eb818682d3033471882691896388a0a6cfb51c710336716800f1c3e033470d816703c603640068e3700c20cbc71c814d0ade38d403c8e64829b11140ff878b08e103360078e1f019a388c0068e370d1606c419e8e291aee1edc71685cf088a11c2066c00d1c6e053470d81b11c5a0b5c22285cb08e203343ff414d85ae03640068e37001e387c0f18e2d088a20aa006ce2d0386389c681817d1c360f8c718800f1c3e035c3fe844503c605a4263814d001a2b9a0a6c1690299070e0eb81c31c71075e1f18e31001e387c0d98e2d084638ba0e1c3dd1c560f8c718800f1c3e38b40fa84231c6a100471741b388be02d20bec00f07c638c40d9817d19f906ce70f81e108ed05f60be8e2c8363003c70f800b0ade15d43f88e3482fb0f940078e1f084638bc222805f1a06035c719857502fa09c40ff8e230f0a1e243c18c5d1f2a1c1430482f71c7202042e286830d6d05360f184c70c0d03a67168e2305ae017c06b8441038638e422f84611c5e38d40418393029a18243b48705198e172c7c287491b7638dc1e484c301d238ca0a6c1e703e2387c70d800f00de37b418787eb0fda3e143a9814c834707c40f9823682f70354838415386b220da0a7ce2702f20a5406c800b0db238a419e833f066e386c016874906f63e4c30e814a829309ac71b40d581e238c413385d91c4102fe05f874f0b7a05fc3b940bf81920352033ce3704d638840a4874914aa38dc1358e2102921d447ca80670192030c0a780ad017e38a471382d9208619fa0a7ce3704d638840a487530b9e1d243cf80691c62111418783c91c5e0e341378e210186389c0a7867b1a9e34020a7ce271c420324061868308da107420a8d411a01052601980f5819201b205fc4e500ca002c25f84c70986386c71a815b08c240b40cd40ad898e0cf470d40719c4a2bc470e4069815a389c06c8e3708b60f8c1ef83d51bda38b47198e2b02fe3fe43a48a5500d203bc8388e231fae01c405f8e1b01761312034ce370d36116c03480f51c4501a671b83df07c6066c70f80ad1c4e37b406c8e3302fe3fe43a48f1f14aa0f547158e2d071e1a6c22d800b0e7e386c031815b097e12dc1e48e25017605e406c81491c5600d469880690e9e16ec277414985ae05e406c880f1c42087c005805320a238bc716844b0ff2171433f40f58bba19fa06ac17f1ff102fe0308063017b06c46f640ad9c6e02b471685dd1c460f8c6f685c507aa38ac1178e1b00c6021a056c45b1c6e1a6c33f40ab867a3264714406f801612fc261815b031238ca008c0d91c4e035c7188e2d015e02b470d856d0022132c71a80f900ca388c2e586ff04b500462b68e1b01b2389c06b8e311c5a02bc05580ad00de38d407c80651c46172c0088d57079501be2b68e1b1c5a02bc03780b7097a01942e58e2280df1fa43f68f330ea63484001806e816f032406b8e311f6a38e40638e2d08ae24041c98e2e81671914169408781e23ed200acded015e02ec05e801500ca22b200ac48d1965002e0138e2d00161104228844b088a38d47178e31082611fc697400b801638d406a8e390346021c05f80b71c36005407a80b31c3e078c0eb40b381aa38e40058e350166388c00a801f001e22ac6f68e2702921fac3f68f850ea6041a0a4ce2d0166388c00f80d51c72002c71a88ab1c4e003c6f685510b9638dc2e280b71c36005402d80bf010e068c39b87e10d2a1184063830f040e38ba06ac00b1c6a38b40598e230ba6021c05f80b71c3600540ce81e301aa387a05fc00b1c6a021c71680b71c36131c71984bf0166388c0058e35002a02fc0f18e1f001e0a646f687b91c7102fe71680b71c36131c71984bf001638d400a80f5017e38e40d182990bf210ca074c14d07ca37b205fc0b31c4638b405b8e1b00b600542e980bf198e03366dd8d710fc502fe0058e35003e020c717845d036502ce0058e3502f6387408680b71c36005407a801f010e02cc05f8e390346118406385d103c6387c0a782110ac102fe05980cd001638d40438e2d016e386c0748ded0e8202fc70f410b82d63fe205fc0e91bda) (q (ReplayFast.packedGroup 6 0x1c70d81e91c3a00040088e23005a002471380c9001a37b400580591c4a138c710826b0cde38da02cc20515e100ce00080111c4600b40038e1b000603240068ded00b23eba016c0030016334c668808100fe389470e822506ce2bc44788ccf0c8a1dfc0474011801a37b40038e1b02d600040038e1b000603240068ded001e1d243a780110b76387c0f184ef0509004678f8f93000e386c001800b040a12dc25a8070801f19a40014009800e386c00180ed1c3e078c064800d1bda01647844001800e386c71481ef00060324060800d1bda002c0088e23005a020404180091c4a38bc112800f1c5619dc71080011272387c0b282908003002c0408e25044a020c7178003018219dc71080090002001c70d81ef019200346f68465006a03cc148816d00661d247c98cc9097e38b40dc8e350af207b2019c00d1bda03d4001400f805a002400080071c3607bc00180c9001a37b40078e2701da387c0b2819e801f00b403f8e1d0012001c70d81ef000600346f6800b001e24e470f8165029621c43ba81c1038e0532007c0071c3600346f6800f1f2605ac0a5400f801a37b43a4800e805b001c70d81ef001a37b401a8fb11c4d004e10e89188023001c1298344800f000c0068ded000e03b470f81790026388c0088f1f096e389402e86f90006001c0768e1f01e238c40068ded19a63344180802d05421dac10a84cf04aa38cc05c825c805b004c71180110fa2000c00380ed1c3e0d641bd8e2903ca2172009c003001a37b406a800680231d24001800701da387c064800d1bda05e47fc40079c5a389c0088e2305ae017425f80070e92295478f802d00d2095c00983cc805b017425f80070e92295471380111c460b5c78f8e31088a0f240098254800f00346f68e270022388c02e84bf000603240038e3509a206b2003c2d7001a37b40018451005a079c70f893919d6041c00388130f3900b600180c9001a37b402c819d00d200cc71840119c4e017425f8003019200346f6805900161be419e833b1c520b6471680110e9200b466f81791c6a387c22881a3127200ce39b800119d50046716800d1bda389c005807d067a38a416c805d097e000c064805914aa004471b80bf1c662c0471a84510346356a008c33b00ba1be425f8cd319a200442e285db00da1b5c26a8e34802317bc3e8800d1bda002c19e8e2905b2000c064805904d638840088e33160238d422881a30ce211341bc8e251c5e1c746a08e38802300346f68033000605fc03385551c720a5400889391c3d01f60ab805c80db114452a83ce80bb000c06480c1001a37b40058cd319a2056c0ae8d231c5a0174713806d1c460cf41a1833b1c520b6401687490e9e1d443e8820b0b7a3e541ab82f700fa388410e89191c5620a42fa814880fb057400180c3001a37b42aa82951c3e08342b0406d80ba38b4005815b02ba000c06480c3001a37b4036806901e608347fc87490ac2082a036c05d1c4e0b5c0068ded1c5a002c0ad8d2300060324332405d9c5a002c0ad8d2302ba000c064800d1bda0174714833d1c463fe43a48f1f0396000c06185d30f3638e202ec0031c5a002c0ad8d2302ba03240068ded006a388c171880f1c4201b42e5805c80db000c064800d1bda0b8c0768e1f03ca034a02ec2751c6d00d6001800d01aa37b2001c0031c59003e01a8cea800b078c70f40038016000c05d805d00da12fc691815a8007000c71180051c6201a400782d7001a37b406c866480df06240ad40698ba601a2036c05d00c601bc225806d1c5d01be0028e31001e000c71182d701b206740d380698b9601a471c406d800a3e74718405d801e000c711800d0179001600780031c460b5c0068ded01b2204407484451c7219942e285cb1c6e017471280c700c6386c0368005010638bc30f8d4e800b016466385431ae2001202ec0031c4600346f6800f05ae111406c86650b9638dc2e288111c7203a402e85c300db334c66881f11c6a1f8434c8f4480bb000c711821b010211140068ded001e0b5c06c80591ef100460068ded123a33aa001c065000638c47ce8e2f1c5a000c71880650022365c71a40118896020c0018e3100ca003c06c800d1bda004471b80691c720b6c0d18543006617ea008c00f01b200346f680c708b638e406e8c508007019400780d9001a37b402c80111c6e1a2c06384411c5a0cbc71c846108be38d471781a30106000c70d833d0eba38a2001c4cb02be0c3c00180ae802338b41358e2100ca003c174800d1bda031c0a78aff1c3d003e713800f1c6e38b400880691c72017471183d51c560e3c1a982751c4100460088e2d00da38c40378e2f018e41c471180631c3600346f687390fda1d4c06b807d01a20b8c714837d02e63fe203ec1e303de07aa037ce3100fa00448388e231c5a01b40378e39015606ac71240ab888a00346f680d705ba199203ec01120e2388c7188e2d001e38dc34e8e3900df0b940068ded01ae1ee2008c00f00da38b40628e37001a37b413a826f1c42388c01980111c7233643ce8f1f0fda1d246988e1f19d638c407c84571c6a38bc3ab844f00de386a008c00d1bda01a471880d7002101b6716800f00ba388c0368e31061200346f68e3704ea3884019860b19d638d43a4874f1e3e16ec69d825903d501b603482f31c7101760fc800f801a37b4007805d1c46) (ReplayFast.packedGroup 6 0x2ba175cf0105d502d632880b48207040c6a542f58c2e0bd21b2c5370a7e01da1afcf031912310c2738c1e86bb0d445aa435b86a22d721accc8119050d5e2748b86856b0ad451b853917990d4e1b28ade86872d3c2a68b2a86773fdc63c43339b9a21641d9432386463c72197cae315ea2be43b88aea823302f44aa811913010cae29d8a36864714f429d8a38861f11bc54d430b9dea1a1c76d4305994e32b42f88c9c8607308c27a8c8c86031b5c1868103123105ee0be817a85fb10ec695843685ef026c3288d9485e7187c3e242e7853a08aa172c4a102750a56250829485c7145403442e18b4608aa16fc15717050b766d8802b0b4632e2089cae1174229340898b2685ab08e4122802a858b127419a4115858a23ec08a811316490b164db89570232260a160c35113c50ad629b853f14dd0ac629a8a0e852f13dc14b42af991213d460f4299890a1aba14ac09902750a461378ccf059500be0178cf685172ea463741a1824204bc015416d8dd205b20a9c153034103b619080ec81b3092c06c42858dd63e5a13cc60f122d09c6067875a84cb191c30941a38a2a068a12ec7311ea50966398891084af11143f7425595ba0a2a11bc59510d5088e11185b6845f0c0c2a442258a02227a10ec6f520b9086e30f905a83e31bec0f842178c96412a07cc1d501f1082e3208804840f127444e41ff8642400a0fcc511106507d6836836c83e31b8c37641ef8e6232fa0f6c0e11ba907ae0278f5483cf1b1c6a941e5826a04943e041e38c9a11fc79e41cb8e5a3db20d0c1a10099071e1838c2a81b7421c2a780da836312546c98082834704bc1dd835c80e301c4814419f8b2622142f1415f84ca08aa038c07116ca1884394407180e208240d140719196067c0eb819f09ca01c42688b2f09ca01c40a381cb036101c60cf815f16c6071c03885f716a6221431541c796ce067c2a0815f038e2d8a0ebc7311161072e39884e9092e2d9c0cf8541080606f20e3c865154e0dbc32d834504c62d6a06ec61901b9070e1d5833483732e6c380419f8e62067a0d9c6191a3906b612381a78c3221ca0cfc19f02be2d8c5b381b3034e13940d68b65195e216c3a2869305d233140d141b396ce057c5b181ad16ca067c0d384e51e722d6c2fb850d16a62c846e4853b162106c62868b20835b14640d341ab8dea127426c41a79222068e50a8533167906863288cbc833f067c45a8b20833f067c29e8a14833f11947c041938db633ea0afc15f0a1a2c842978b3c82bf122c0af872d0b01062e3968f7682bf122c396818b1bce064c5b2818b0a821cb432a815f09ca2d9c55385ef1711057e32a819316ca062c2a0872d119616240af85ef03422cbc0d18b6716422a9c27b819e83431cb42c4872d1196062c0af85ef0caa064c5b2854103422a9c5b341a38e5a232c0c585890ab212745c0889d1e8e1aac34086f50f1a23745ec41a183262d94278819f841e25fa0cec2110b11064e28c82c503161cb430d848b0d4a118483b418b967a19242988b108313193c17d8f0a830f16b43df815c82fb05f46518661195105f632c865b194105ee6538cad0cae32aa0bbc6f509bd05b62c886610bad05a62cd859f055505965f684f7139101f632d807c82bf23ac357415d86220caa0a9c643197902262b29052807700ec1d285cd0111054611888170f761ad42d6414f908a1c9207ac4610fc203d4340414d817e16947a1801b0275052e522814b022a04644be414b9362044c58f41498e6232f208bc659209d042e14683b2820f040c6eb41058c521f341af40f981c2012404f40f58e5a03a2079cba9191900a601482a081e3105c2d640ed86f63cc4082834881d31c3442540dda0f23fd44b68c651969036e397864b06061aba06ccab30c322a5206bc3770da60cca06ac3c10661034e2c986031f710346329880c819b098c6bf40bf804e007409d40bd817a045408b8a16817b29240898b228167349c05984f709f22f8205dc8ff120502e622e80c6800b00147208e3d055e38fa05bc717070902ce69380b3186d02d623f843e8167349c27a8bea815f02bc4f089b709ce271a057c0af20ae26b2057c4f3135102b64ca899b09e62692055c0ab1cfe05ac70640ab82f2059c702408f9e6e1582041c6c70daa0d22040c9f906a22daa03ec5f10b1a1a345d285aa80e32d6c2fa8b6280270194009406d8f4e198a034c3b506d1019e327837280bb1b1c46b40598a762c2a01acfc51f8500ce07f902a805b194469b401597521c7a008c6d30d8a0d1a007c6570b221892006cd2902de05fc0bb400ba03a032a003c06107b635aa002c0051d9a0acc75d4005856a0ac475c40038cf219fc22f83f68003003c71180071c3600346f680051c3e059400080030192002c00a8e2705aa0b647128e29044a3fe400887490f42387200ac00f006a388a008caf1011e23c2007c0050002002c17182dd1c5238940078e1d03be2bc2007c0071c36000c0068ded000a387c0b280c901b50016000800301da389c16c8e2905b638e416b8e230172001c70d800d1bda38b4002874902a212fc05684cb1c660a6471a4005800600346f680071c3603240854001800238b40038e1b001a111422984511c6238e400a8e348003001c70d800d1bda05ac0038e1b0066000400240098166333a000c003127200cc00787511f2a))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc00680170042008c03283c500162a7409580c51a2a1fdc21880c11a261504321836f01b203dc065822d003e05040e2803100fa0f2443289288183002c065800d002e00840118065078a05fc54e812b018a34543fb80c10f2200bc0ed837f003e054c0df40d9805e032c0bf800d002e00840118065078a04ac0628d1500162a74060801f01b222f41bf87f702a61e44098c1bf03b5036600680170042008c03283c50256007c062814102fe002c184847f088a221468940cb802e0084095801f018a20340a04065802e04ac010801f018a050403280610496186413f40c5805e106c006802102fe002c54e806500c6008c00b80c5078a077c21a87f706890316010812b005e05cc43f800d02fe002c17d80c1002e0edc0508c4f1a4a06da017c00b00ca018c098400d805e032c006402f818a003406c802f001601940318061068a2034840836f06fa09d40e2807d02f3381c0bc8e80818b003406280cb804204ac44783c709920f3420940c5805e003406c80c500ca018413f800b00c60d14840836f06fa071403e8166818b002c13a880c805f0034116880c801b003427281b70016005c0958021003e05041fc400d802e04ac010801f0282002c17d830905d2018c03083e907da003423285ef0c1e18644468879110e21ec444869304622e9439e402182fe031401085eb07960f3c065856304b100861dc817f00160bec0328061002e00840f383cf04a209fc1ea802f0e623d220f3c2b702fd06de1e3841282ff04ac0bf81e7036e04ac00580c100c6018400f801707ae04f427e84e113a201b436482130af62f6c13a83ee87af03040318061001a05cc281821283cf06dc032806307ae079c1e386f90826139426f43d7802e007c095813b080106de03180650016005c00f812b036e04ec1eb8407002e007c09581b70276019403181e7078e104c27283fd0799104e0328063068a0dbc00583090256108c37b85ed1d2e19542f78d3e880f005c00f812b036e04ec095888f0803002c1fcc06500c60f5e0988172836f019403187d7068a2034840836f045a06dc0e2c00b061224ec493893f0ee224ca0dbc01f00ca018c1a2837b036e33b4370800b101a09d4116837f06fa0dbc84087d702560c24030807d038a1394209806d111a221c0ba8888838b005c060800b05f60274184812b00c60184380842310aa205c20383d70a0a3a040e28e3a87af01840b3c16b02ce383a0bfc877025614cc441413186fa0d12095c12b07ad01f6125830902fe01f40bf83f8825704c40958417088505fe2f985f7125d047e3988b9880fb0c24125892480631b8c49b400b801601f4031806100621cc4212838b041e15f408f842b001a21fc29e8876823f01f40188731071615f4381806500c60f540f3833480631c0c03e8031023e0f541e588b6823f10cc01887030bde0184032827b045a092c25d860f089205fc3808855102e14d408f417f806213e4279887f0256225a08fc8ed11e61cf4477407d8e0601f400584330bde1cc4032806300c2186430f860f04f6105c2128449071608b408f842b061a1b54364878d079a1c0442a8817080e05fc1e48401088b2a741e8c643152d05fe29e88ec823f1cc41c2836f084a1b7c030850d115e0fa407a83a1076a047c472853f1145047e2a085b3102a18e4783885b1ec21c0449e817f023e21f20bfc06300c205fc0b78dfd1c121a24700411f8a62220a03ec00b08660194030803107a20fa41f783a10bde186430f860f04f608b42248445076a047c22584f9111a221c444887d08ce01f4448444b8e02215440b85b30a6e2392222c6190bde00c4222853510fe23b427c8fff0b6511263708cec888b04ac221c89700610f461e883d90e050f46018800b0866019403083eb07a204ac28480d91ad2183c13d84430a722262221c22d025617bc27286e70e02215440b8539080f22a4451873d11490f4620380310016030400b83d10796084c04e838b0e2e10fc44a44078016132428f400b8866002c032806300c2007c00b828104f612ec2f786190c1e08b446688c5118e1cf4372863910b61c0427283d710f6003427c813b084a00c2005c43300ca01841a8828104f612ec30c860f045a002a1ebc41707ad002e0328063068a0dbc0058417111a221c20388888017002c1eb84e5084510ce032806300c20a0413d84bb0c32183c116893b124e24cc1a2836f0ee224fa217c64910bd10ae00f80170e6210945c5813c884b1cc46624423911e22344488dc71111106e03280630d711006200853311c5105e28d84168257018c030820102550f46032806105f60f4220bc06300c2083c0cc43cd879a2204274887e882b04ec36a83fc882722442788906880f1dc4448402f805e032a201c3d906e5100629f853111350fe62fa892087ef026c32882d287af018c0658cf91ab904c628a813116690f46121827a825704ac0c843cf89fa143406543cd89ee13c447443cb826e412419843c98e02215440b9059114e24aa175c515023f04c459a88510daa0f240d1811f07560baa1e4c31910a10e9e32683bf1a3d04360868de8874b206455d84e915610e56013801f1eb61f4c406400980120b2a1c9c6850d163b821a1c8bb06862cda1c8c66b051d00de7528eb71c9200dc737438f86f6333a1bcc50d06d10db678083308167128c45940af8166) (ReplayFast.packedGroup 6 0xf041b442798a5e14d45c242238a7e14c451f421d91260ff20f5c0810bde098c0f580c7025611c20b2c16509d213c44dc41eb8ce6179a0dec1bd187213e44e441bd89da30ca043c53d0561020610e85f30bee020404381bd0a0611bc4f681eb18262e0416283ab09220d6a0f5c5f70be6075c29e8a80837b1bec0438081043a17dc2f98c7d037a304c3f9853717a906f610e85f30bee021c29a8c7c8347097c140419d875600aa043c279010308742fb85f30102021c244819d16ba20340688f5b0476068c540853d1826036424d849083470adc609852f18bd06762f985f70345037e07b819d018d021e37b821d0bee098c06f808703ca2cc2043c0df010e08742fb86f704c63f2c225898109e217bc59f81bd16d5037e1a88087043a17dc06f853313a506f637b8a710379037e13186f7010208742fb80df086a285c0f2cfcb0895037e043821d0bee020421a835112a9021e0f58081843a17dc2f9808118fa14e410e85f30bee020463e8a8101be2d7415b808681bf08742f985f70102037c0d1c35113d9037e10e85f30bee020463e80df0a722a0206fc5f30bee1174043c5351825020610e85f7010e1bdc1318fcb01be14e404040df8896051a043cfcb0dee098c22a85ef00f609fc16a81b70ede113411180cd010e0faa040c6f7043a17dc1318fcb0346020422580df12aa0d4450b40df8dee098c7e5844b0bee17bc0a380df0dba033403583cd11b20d2c1a386d103ca19740ec833103ba0df41c083b51faa1f6415c43cd8daa079c1dd8986828f2d2c1a889de81bf1bdc2fb85ef079a2c8c5988e970da600441a5836f028e037a1e6c5f706a2050629a89b48103068c10e85f7151a08742fb814101010e561ca8c3509e2277a1cac4f909da27120d1c2630dee08742fb8455072a29bc52b8a8d089a1b4436983cd00220d2c0d1836f028e037c52442dd8e1a0b72248c127086511be281807b041e12a2227c0cd0b3622146e5421d88de12444f3844f14f2087429e8c0d06a22d54251c80d01a23d6c093823b01b210cc24dc3ab15711246244821c891b049c015446f8bea11bc2278a750a66314a244c5ef0a3603dc7de447180f21dba237c44f08de098c37b8fcb089611c42448533167112261a885331399120e1a889ae88ef13c427489ae88e328441a8894e88df08740f5c6f704c6115410785ef1f96113428d807b0da21b2c35e827f03d6066a0dec54d09360d1c1a5836f028e06f2236c53d0a5e297222ac3211ef9113e227821d08aa075c2868c0d0a5e315a22ac5f503ae1434604852f18a50d761ae89e688a3146c0eb444f843a10d6212830701ee344c09980cc872b0504227421d843a10d463a85f518e205045a2844f159508762288455086a3d6c09b846c82831bdc7af83150bde3d6c1ca880d04c605041a5821d02b511562288b5508aa114421a845d08db14d4606445d80f604b428a88f488ab0d444f34451886a11442fa8f5b101a050409b8fcb0a6a302213cc5ef04c6087437b82790442033436586d30b36167c442867d08b62b34797807504fe0f241f5445188a2115222bc9bf06a22cb222ad00506a237c2228c4350bea1bec22785370a6a2f4c8208c08889f098c37b82010bde01ec3b7827f05f6113436886cb0d7a167c3e38d730252077a226c5ef04411126092800a888714dc29a8baa886b10d42218c750bea3f046384443888614e453c4443886a17d429c8fc114e910d622482630dee110c21a85ef089a289c53b8fcb089629f4508865906a20c444a7807b0ede0bec5038e97051a162c008836f0209113629c8533188d112e18a8f5b1b4e10ca224c4430bea31c42fa853914e9110e53c853918e910d622185f50bde10d453a859b044111160ff9034888729e421ac5390e1a17bc63a85f518e2098c7e586f70b36179433a8435168a0d444ec807b07f21dba21ac6df03fe10ce0db880c8863299c29e8a68885708447b2442381fe04f20fdc1fb0d190a663248298883713ec16244178e5a12142c44413851a045a203c2fb04b31cc45c541d78412075c12c44018cea031a1fdc28d0b1e2dc41fd882f0b6218b21fcc307018d05ae36a88d882c705ac0b18df487af0ff425083d5837e07721b6ce1702d63a8a005c00b06d902ce00580b285bb002c16e41eb801607aa180c00b06010b5600582d48343002c0d041e5801607921e7c00b1fad075e00581d681b7002c06d40b9801602e2083c00b020d0f3600587c08797002c3f343c980162462043c00b010d0f1e0058904878b002c6da4391801625b21bfc00b0a550d8600587c885e3002c17840dd80160372168c00b13a90aee0059050849f002c6b5424180163d420fcc00b0481079e0058db0838b002c24141b7801641a20bfc00b18c905d600581f882e7002c81b415380163e2a0a0c00b0fa504ce0058e648257002c7a340c78016031a07bc00b091900ae005802a81b3002c78040cb851a0aea062c00b11be342c2a2882081830dbc1b0409d85fa027400e8f2a80db01b45ba407d8ca2026c168406d87222072032c5411a25018e005824e80c3002c4b440318c8a1c6a017c3af0669008e1b381ba8043002c0998f9e803f03f40ad40179b06056a006c5f102e9002e67f806300c2008c00b800b025600840068065078a032c13a802f003e139403683ef10fe11fc692401f917a)) (q (ReplayFast.packedGroup 6 0xeec1d5813901b21aca185c24705f60a0a086c3930615040638986d702020432290c8610a4115ce617853914a50cae29a8b22835713f40d5420b865614fc10541618e62083c0b0435786ae2fa427b89c48adf14544e1456d8a662e9a2b2c52d1461157e2af8a0b0a7628222afc53d1f5514962928fa7148d149629e853f175d05560aa852489d313cc2748b2a8ab7156c52485391805156e29a853d14dd155e32c8c948aab066c07e81988aa7253c29f899c834303640d045258a4a2ec22a8c45b0cf9153e1dc8df28a930ed421f45458776013c1b4454381b2068409d802b0756002a0d0c51507fa14540e181a08677377c19d44c789e613b45f343ff898e13cc1ff4511803608e4842449b8a222ffa21acf4d0869110e221849b178d086e666821a86a740f421f429997460a620a2c353028a0c32295cb0700b3016458d45278a4e293429d8a3a8a4f14f429f8bb48a331bd4674443194ce10c45fe43f181460fc2273c5310a6e3122265c53318ad0fd61fa8a370a62298a1fac53f0a662f02195ca5d0a6228ca105c5331775078e371872082ab14f419540898112417c7ef413d820204f2043c0871f12282a06bc3bf07e9010e021815503c60ee406b84d9099617d41058b470a6e14e458784891425082e1dc850d0415132e2f7804302aa0ee406b84cb03c6139c50b848904162c4c28685371695139e273853f1625139e326888b0a722d2a06bc24b01ad078e1a881e2841717bc26a84e70669078e0f185f502aa010c2f783b909b2080c10589510912267c29b89db0f4a143455c812509aa127c26b420b8bea082c282c53f133d082e2fa85ef0c9a222c29c89da83c7010c2f781e304160ee40aa41e386a2078a280c50d15721354273c49f0942135a0f1c04302aa132c2f785050406078c4aa8489134614dc4ef84bb8a1a075a244c5ef074f19341d3812501b9078e101853f134627b44fc81e30a72277a101c3b900f614541f6415582aa010c10185f509121f5c26c8b1e8913010c3eb82030bea05542828535168e010c2f787310f463f42101c1550996010c28080430fae010c26581550bde122436d82030c9a0fd43658f1309cd12261db82038a762c4a0aac35102a906ce32781b282ab080c0aa85f50a0a26c402184bb076e2eb429b848917fd12ee2fa89b10bea01ec2f7848917fe133c25d420382aa141410185f5091214bc4e7451189d230c2101c1550a0a17d429a852f189105561a880430bde14441058641099614644da80dd076e01ec0aa8bb109c2146c0cc82030a4b14fc52445198a32144402185ef0416190426580dd076e14ec29e89a3146e01ec28d82030991146602185ef0a22082c26583b709c114461a884cb0a0a144428c8489136914662658519091227e228cc5190996010c2f781e30a7612244d141e390e6078c1db847f07e60fd41f5807b04d227cc008836f1b351466265848913d9144626585111682300a288c4cb0a2214d44ef45118996138403d80430bde0edc267450589b2010a280c7d7164513be17d842489cf2c8c29a8b4a828305044ef44e389762f2429d8bfe89c3138460185371761138629a8fb289b723e460184f9136913662f785930441135e126823d00550f4e107819a833f3ca426b83d31a221c5c6aa819f0b0d135e68887171aaa067c2c244d586ee1b4419a40d78bde0ddc06b85970b3204e2267c1c507d5124e5798f4b0925132e2658042899b1b6c38685951b39132e2f783090896199a264c11d1e35131e60384ed17d911de23b88e117c5131662280411ad10fc6622804107e1130e2618be509e226c2261c4f709d2270225ec52d20e512ee29a8537175912e627689c087f73d0c6ce429993b213cc4d741eb8756093a040c53912a1010e0408f8f0085022e32e83448087020439785ef008612e418486ef0532264c10880c708fa022c0f583fb096b3524248cbf10a66290a1fdc5f3079f35247f0419196c20d444f8412f80320282021c0810e5e07ac2f784b5025e0c240218f5b13260f3c357863f0c921a0479b80eb826e373a021c5ef0102036c18484b906de04bc25a86550e5e07ac075804303221abc31f864907f612441a884188923273429689d887f707c42f983fb0be60d440388b611142363a1fdc98f12fa25ac4e7899f13d60c4411883fa8323112c04040438df602040f584b5025e12e407585ef01b60c24397851f08961abc31f864913261a046668f371c260f9c1f780a1030a010c1ea40eb8bde0c243978191093a03ac357863f0d0211847f140eb8df217bc22d80c701d60a0419e8cb3106906462f780db06121cbc22586af0c7e19244c9868108c23cdc56681bf092237a40ee8fd51ae904be25a80810e5e17bc25d82eb0972036c184812f0a2a3ef2097c5ef0d2e116c1e780c701d630f4140833d04be06440978250897707ac04085ef0972112c184861500f63dac48a82811ad20a0c19b833f030a004a25ccf8d010112d604085ef0612112c354433b8676311a24dc53b17f911ee0c08344870f14441078588811717bc045847b070d12465ef804307d50d0e46d835106851236061855e88f708441be81330d5111c658a8537169d113636e80d90789112e23d848f018d10d62668bfc86b72fbc68642c5862a056c07e830c827304e424642b785620ff419a83af03410ac624f80d90342) (q (ReplayFast.packedGroup 6 0x14bc4a540039eb6000c4c9872f061200cc10981370c2a373a019c61f091e01e42ee876f0435000e4068003024601841bd803304ce4032030c061101a000c67f81370a3e048c2198dcf0752071409c408f84ea09ac23d838280c3000c0918cff101a0cb4124823b0dbe1be4030808f01ca03ac2f780430866041c64f80b1072e094c23583e681d70394406823b0492000c0918061011e0dbc37c8cff049604dc19686df014a049c07586d10b4a0e5c64f8541027211940e2814502ce0abc27a830302f621ba0b3c4db01761a845e84145976621945e8413987ce09dc1f440eb901a018411d82490006048c04780a5065a03aa093c80d00c208ec12480030246023c052832d0dbe018c05940e5800604dc67f80e5008600d2058c70d02f602c2072c80d04760924001812300c2023c37c8137065a092c05280e5069609ac13480eb00c617e42d240eb8dbe02ca072c6df09a2134c031839d0cf206fc6e78f41038a118a052c70d0cf2029c13a8273050d023e11082630c1e179c2ce859b1e5e19f2030c6f90006048c406832d068e09ac1338269070a1c44129880d0df20cb41a38267070a1c4405b80030486098c787834902460924125823b0dbe134c03085a5072e10f4075800280c316842bf8f2f0cfd000e406824300c2034411d832d009e011c07f813900060a841b78cff015e147c1628249049608b42ae8305011e0d2c36286e1014a178c33c833b04a902960528166811f1574406826b04d20392001ccff015e147c16280d1101a090c6f2834504d6099c1348f0f070602dc047840500060394021825481cb0c54072406180c215e40e1837b101a13f41638267006501860a28061028a049c09c880d0492090c11d80a503021b1c0ce83348387049c0e1843284ab03cc0bd8efa83032034196818102b60d2c135826704d20954129c23b0dbe0f241f64145824e04e4162880d0496090c11d84e50a26051412986c50dc20ad402190108927103440542b5845a0ad41b782a10bc6404419dc70110aa214c40b8f07148209045ba833b0e450ad62ae82b501e6056c1a2826b04ce3c3c05b8003080a181a15ac22d0e02215442988171e0e056c1a282671e1e02dc2028a4104822dd419d871f0aae132a129c139101a0cb40ad834b04d609a42fb8432828b144c25984e5024e04e4162880d0492092c121823b014a124c3628253054205141a085e102cf0dbc11681670c3a0e0415a8fe91fde0034273461d87161c5c2028ff1056a3fa46c8903882cf09d4139837d02cd094e116815b068a094c15a8fe91fde21d4273460782f63bfa249c80d048609240528139065a06040a2815b069609ac134849302ce17860218ff089273cdc1c0849307d5059e2ae816711b6392470c8eb70fca3ac20c0c5e103020d22182c0430be6181c182461b89ee278a21ec385087a1c44356443d816e0e0c0ea843c8aaf195c2ab461798b214bc607461387b60f64140403380660e0a27ac9ef182a13d463f4303860627ea157c2af13ed181e303860b950614f460a460998d614b464446078ee217f663b853914f517ee26d89f68273203411d8ce1024e04e41d585ea8bf3373c2fbc3a9099d17d682c88a713d517ce545853318d517b660f852f18d50a2e77f80f381e614b414545758aea0ad47f886f31fd1178e321840488c7118c06345e1972e0d1a2efc53318b1177631f86ae81cb236c77c403380660392163cf3106f6022a08dc2c70235103e20780c6880b000c202457f80c610120bcc57f0f25059e0b3817886db2a1429e8c18862b0c541b64423950e14f460d40d19eb603442118f30862b0c54027442b99222dd206ac731085501862bc833507fa0ebc09380d500c104360868efd1dbe1a2477945db851a2ad2186c53d0a5e2992027cbdb061a013c79145d99822302c0068c1c8ba729dc544800d14fd1746544853318d1173e5fb85331491140630c83b90a0115b65db85331459139e2738bbd0a5a2f22111c2230ada28aa2e6caa31401172e03d8ada8b7328842998b7e8b2f16e429f85968b9327fc2998aa48b8f171c29f85311445171e5b785331439170e50d8533168517062e08a0d0a5e282a2e0c53d0a662c622dfc817105a32c48138626892311b424845bd8a6614c4518440994d614cc6244119823214ec29a8bca813b19242838417090a072c106809d081116ee623853314d116e65048531141913a62748b1709da2c6a265c4cb14f116de50b8533167d04ae09586aa8b6b14e429e89ac8b6314cc4e545af92e613cc4bc4391826a04941c842bb9a160aec01645ab824a0b5208ccbaf0a6e300205ec119017a26d2262c44b0d5d028e05184c48537036414d8cdc8acb159451740d58daa03521f1c3e32031088630782208a9f18442a745198c0614621c3c731070d0f4638683d08b471cac42b4047862a30a2003c047000d130e261884c8b3f183c6b045978a662c222c3c6051e51160e3288093109d15f64d0853f12a515ee4e9852d13bd0c666c885af0de50be682a8c868483296c296853314e506de296853914b904e609c81b705f1035618c813901aa0902162c3150dee098c162834a84f302242bd8fcd051a09e22bdc57b051a2ddc2968b788af72fd460041e58dee098c0f245798daa128424f80608aef15dc5308531146915de299853f177d15d6811901e8727) (ReplayFast.packedGroup 6 0x7b62e6853b1f3106ce2828950833f0d942b2418f8dba013a0bfc52d0b7900be24f802e82df1864101416784d60a42003c3ab000d046608c8b1282bf0e84005412f8dba2f3a08cc53b1645040629c8a1081a71be40ac84a509bd028615582cc8083097c1734039834a00e402085930b0e180c0698d8d0dee2304050804d054e057c1d686db03ce04040bf40bb84020e2a050c6f70c06390c104819e808300e402083b90c320ddc033c6d107220cc2020c039034a1864020864f0366062411f832d065e0daa020c0670072069402180a106de0dec132804105d20c1c08f81190176136c0b3868f107e3c1c6c48bd0823f04bc1cb4041814209940d2837b054e0dbc30c80670072010c37d8283084a0104002818f01ef13845e88dc709c502860d2803914520134001806701ee0a9c18382e91f1a186402186fb0cf2046405d84db031e059c76c8ec10566393405080490a560ca473840f79452013430c8283016e01d407b80dd1bca03f47b88de880cf00e40d2804308a2080408f861900f62e7c174811909ca019c2aa86f10e2e037208fcead007300e408f858707723c8208fc16f06de00e40d28043023e09cc0c9c4e506c505be08f8305023e153c01c81a500861bec13982a305d215d20b3c0eb0cb6195c163411f80723c8207bc37307ba104201cc19309ca09cc0d2819309ca047c132837b008600e42c986030dee0cec46083f106fa083c1538005077a2ab201cc11f03261cc401c837d09ca03da033c37d0c3201ec0cc833d04fd00e60d2811f06f61cc401c864f059a0aac2cc81ed00cd00e600181a50326139408f8259027e099433c837b0086169c153861904fa0fc4002833d151e396473880011cbe396c730816f05b600e43838ae912e1047e0c984e504e6059c08f8d8d0e26164c37b86db077a005c2564167800606941148679023e04fc02186190abe149c0b38e7106523b02114c3090569064e180819305d2069402182650725064e0d281930466193c1ce82cd055608a42cc840284670ad40d281930a3608cc1bd82a706da0694001813f008619e430c82831fa6001454783571ce10a8e30c8283016e0ec20c9c731070a193c16988230546064a1c2c1a50006010c12c861904fa0fc46998384877b098c28c43a99e623c141fe821d1bb50e763988e74825f06fc0978358872f0824652411989c204643798bd0872714940aa86f30a4d0e1e387831d06f63d9c04586c51971022e18e837b11ce34cc0454385827e3b4c75e8e471cda0acc547436d8c0a0ae20afc31f02bd0dae11f82aa86c740e45e28da309cd097612e9083070d0cb61bd832c86c30dec155435984120d8a1abc1670a4d06466578cbb03210d3e10084a883db0b4c0f6838a8677180c0cf432f877a0eb4168432d8c3208a2193c7310ac6161218ac7311a6a1624186c21107950c162728272860715a434643018c320ee428684d485f3116c2308ace85d713cc30d42c789ee27d20dcc6e703710b160e2843e856b191c30887c480470d3c011810e855f102c06342a19e5a206a0b2c16514ca14c451c41658a7e059207bc0f70b1109d66fb8c00836f06dc2dd42738772186426a42678d8e1aca12ac02b020e03f426e42239a92088a129c3a90055092e2c589908117022c1b542498d8e2e32121c77110c621d211dc401157d086e34684650b7d08362e7853d0a5e298a0cec19d0a7a14cc55741e58b7213c44c585331289070e4b2853312810676500852f140506065c9853516f5059e1e7865b02a904f64d3853b13710146028804901a104e62cd89311e1e179209bc60f06c104ae1068559079604aa010c0eb0a6a0d64640802105f104c660d85db16f903ae0758db31b6d00a62d080290925048e2a883ea8237030c33f40eb9842305c60e40e5861a2fe42998a4a81a311fc321843e816314d44a3404f8e1a1eaa023c8a709cd000e00182eb008e146c0eb81610a3a0c8c00180470a3601ec1078199023e0d041e98259101a0cb413a85551216079402180a504a5011e0018f5f0ec1008632d8c7a801f0a84202400380060354007861f0dde18541848f8d09161ca41b786a90caa06740998acf09ca0c8c0218aa90a4d003e7ad800301aa203411d8243001e048c5148425041200841bd827504e603dc1f585f715da04c2007ccff101a0cb41258243047608b400180d50e621b7c193811b03020a940ce8047009e05141b780c701ee03940078589159e0df444280b90ab2029c06684391e860c0419f80b102f60d543e18f1f01a2130c41e8491006604dc48740d19d9212dc76a40b181d604e2007c19d008e000c398880d065a013c0a280e501ee0dbc67f824b047603440c082430236092411686df09ca140c1628f43027202c4197813d067e059c21c861308460ba42f6860b001e287a0b3c17b06de0fcc2f984910c1617c43b8842b0ba104e602181f1092241641b685d30a7a1762072c19d008e000c40680f70496061409c880d045a092c0ce80030e620cb40b340d181ca03420c0c00307a220341258181033a011c0c280f702710676251800283032034125800307a20cb411687310a1a059e281804f058a049c0a241658a662f0a0a2c38504ce0d1209bc4eb0a7a2962093c36f096a05541e787710a4d03ae261835702ca003423b40e5872615e455c406181ee0fa2019cd450a7a)))) (q (q (ReplayFast.packedGroup 6 0x205c07b40b9800602b414b83510a6e2352051c07b0a120d3a02cc07d0012183c30f800300861bec05c82fb084a07c4057819110aa205c02c83f7045a031482c807106a217d202cc0030df602bc0c888531e0e215440b81270146046402c853701422c3a093c6fb015e03de1a8813d02820d442718d0f01423ce4214899a817301f4004860f0c3e0bec21286a304020dec058809b03bd02c61b780f700f6139478183ff03321a9c1a0833904f608b412184e2810f021c1a885b501622532059c2fb0ca20354398850308fe0e2c2c08559016501f6001807d001200ce01983510b8101f603e816100123382059c0b902e610ea050d00704ad01f6004860f0c3e00f202ac503018e0f1c2ac8c9f1b961b54059403d800a08b42d38f210e62049c42b4009807a002416883b5005e01f417b4009807a015414e808105f6002427283d907ca13f4124827b04be0bec06c800b024a00ac13b816707160e0c38b837b0141059e0ea81cf1e62059a13bc64500c64194207839e849308e400180430016023c0f5c36f068621945e24009807a0bec0f586f90bd6127483583dd0756049426f82d5001209ec0ea86a683d700f417d808100aa07ac071825f025a092413d41eb807a015411c80e280ab02541228075077604d402a412d804a0c7c12f903481c707ac1bf408180f637bc28a82bd07760eac36886d50942093c16a825f045609ec14d80e3025900f615880410ca2183c3f981f1053a187c00180430aba0d0c01e8d81013202ac272870110a63c1c12082591b7e40042048351010102ae7b482e500d100f60208651076a183c3f981f10dba000c021822d0472091413b800b01b2150c01e808f01fa0cd41b7877f09ca0f7c16280ab20b2219421b8093055e27d2158c005048a0a74307861f0006048415886f909fa1274835818302750ac630f860f053a0014090822d0006010c0f8834305621394380804790aa205c02342b1800a183c0f8861f024209ac1228239045a010c1bf83a10b660ac41b78849011e0ff2158c8150c723c1c42d8723037a1c02090c225000a08b42738fe906ca0964223856c808319441da807b0a2a0b8c19a802f02421b4436a82b105aa097c020827b0586365214ec00300860a5628681d7080e04bc05a83a9000a08b411c82450b2e036435981110aee171c2c78186816b143400183b51ed201a405a85cb052904b628a812d07ad0a4632190090522190c1d7840d086d0246321843b06260244099407d805e0ed47b4806905f204d403e829d01b10be611c824508920b5213ac4c704e90bae1758bdc818b026c3218d81005a0ed441080c5081a16aa016c09b0c8636040168934858f19641634257995e216c3a2863b10aa205c371858d114e343c8228dc70cb6175c2ea8d3b1f7e095a10dccaf0632196442a885b0e2e1d1410d42f3a08e36920efc1df03b60bc608e81be858f32bc6c8836f058d0b9e30783e682a7190c0df81c512de054a05dc2fb017500b610280c7081611cc01642d187b20f7c68542c790aa205c65883a110b61d1441686270d1a1a3c1f9846505d210dc38b838885831b0c48642978b5e13dc27c8b1a83df344c0f78475018d02b637d8297015905ae32a80af136205ac4d9429185220b4214fc481053d072e48d8cba8257190c242872d082e04ac0e5404f8dba1cc402742b3928614cc4bb41fb8c860c242428d35062a195418684e50bfe2aa208bccaf10b61d1442a882d0dc6416432c86f303f6045a151cd09095e054214fc3b50add0a4614f82f084cb11fc1da88af0a1a2ae41bc858907362b4c21c425d8caa16fa12cc2590a5a14cc5374259989a14e4531425584aa14b42998a0484ab2b1429c8a028497187c06d42338aaa352a117c25f1ec5085e20d824b197108462cd83c483db0d444ce41e592f613e45a2419f85822d3a07ac2fb01ea3aac141827d016e208c1c782ca82ff0d94082416b8b362342002c00506ca05560bf8bb90a72067a082c351133503d617d86451d55002617d827b1b020b2c00480b706ce3cc2006c2630019028e7c88b2680db0c2430f8b9e80c314dc5864005800a11bc12e820f101a006e03d851b0aaa066c0a18060801b01ec45f4005800a20343988039001a0bec42b80d504060dbc1bd80c708f2165c1a881b31a8e04bc286857707ea171c32b83110036082c2c6907b0209006e4118dd507d100360518351001a256429f89a6801b028c1a880390aa6028c1a8801b0dba00340028043101a055411880f509ca05ac0d986f704c63f04101860f05d209fc6b381e500da01d42be859b11b207fc20a416b82d614fc4cb8447134505ae4aa8447129103d61188043195e215440b88a703661bdc13180f482ab250429f895e81eb010c6578855102e1b8c1188d0902a241642d683a1022215f42c583310e1a05aa051c80d0b2d006e406855f06a2351a006c039101a037c25a880d01be0014281855f0036149c398815503da0f3c118800c8037113c11040058636001436e830915ae03d41d14005901a04fc7c7831b0612006c02187310916187c56b82f301460a0c2ee862f0d02001422f82f9151e399c1ed8e631cd2107c2e4401b845e085c4338d7d04220dec063809f08fa006c6c383cb055508a62568c2502b5037e28687310df2106c1038ac3075604ec01282550ab2037a101c60f0571) (ReplayFast.packedGroup 6 0xb637b82630475005e00b803119c1005e0008225006200b41208255200208c4272836502aa0adc18f805f00ee14cc7b483b5002e1b1c12c8243038a3124307856e80bf14e429684ed149d00b600082250062017c8008043195e2154016837b1e623714041804504a900b60218caf10aa1f2c40b8255144a08c40228151114e125436a802d00ee10240e480c103f900b60218caf10a63c1c29c852d149e00b452f405f848200c6228803080b301640238ad10a5e2ada023c231008d016656a8b26808f0afc07887a90d6235ea018c04708ba0804000805909ca017c37c815700620d3c0ca8073020e137a02fc4e504020e94274807b03361324088812913263c0c021815110d2373c02f84f31691017e5f7835b1ec20f0c32a836f04ea0e0c0318643123e0fe202cc0a3008e010c6578855102e08044c9845d0002022402c805f05463eea02fc043195e214c7838bef06b6300c6df8655019a2ffa02ccdcf008632bc4298f07132614d45a0852d06b60b1c0508bf30caa31cc37b82630c1e1c2a016c2630059011e22e8b90804f081c5c0813b004a09440134045902e05447f98d08807b141c095809c806f2fec5a74031863e08ba016c0430f5e151c1b78abd0371005e30f829e802736b4038400180060002004c70d0421000600b87310026002406d804305f6035409e8857084a0dbc01686510c8a00140258361045a00c409f8001017a044c3718529101100067308e5f000209c43d887351ae212dc72e8269067a37d472c8163100500c60218295002d00b600b800901b600b437b8263019a17a403586bd1e2500b600b82fb084a004c0218009005a04fc398885706de04f406d803106c219e416680a7045a3c4c682803d022500c600b82fb084a004c0218009005a04fc06a873110ae031c1bd813d0062001413e82d30d7e07e4205833d066e02640dd81d1021e094a018c01705f610940098043001200b409f873110ae0dbc06d822d006e00c401ec0bd0ee2052a01bc13f0086044c018cd05006100b617d87310716109442b813d0dba04bc789836105820a1c2b582cd008a09a4016401785f6005a013c7f30009005e00b80270dee004c004813d0ede0ae41318fc1008a00dc38b82c9038e031c7e58f2f03ce0d2c7b88126806f00f415c876f008a098c156803704c6171402186fb00b202bc28f8de31bc23b7c76382d704b635c43d882350efe3ad201ec2b90ede04f4003cfcb000e0be201bc0cd026e01e40998acc802f004c0438027002600243b780170e2e22e41c5401785721dbc0228263027a1bdc06c802d002e04dc27e815902ed00b606c88231bb20ed400583211b4d005e15c876f008a3f0409e86dd0dee0ab402182cf15ba01f40b48cd5089a005c2b08cf3017e0d0c01b402785f6009c01683f70026002406d8043027a0a0c05c803d0e2e191405b838b06c20b2c04a81f7000e002a01ec2cd05a6025406c8007066204940e9802b1e6209dc155402d85f6009c002865105a6026404982cd0026002409e8283010e03642a180ab076a0f8419881d101fe3cc415782aa804f0bec01e81c10026002406d82ad00861bec2d38239048a009c20e809b18da011c016867900be0d8442b87110e2a0fec0e282ba80bf02bc28f8edf1dfa391c16d80cf0119011e04d865100830ed416240278026002406d803d008602e40138645016e0dbc12282390326038a013c03d0086002406d80130172091411c802709fa038a013c0430012036c009803d01720104122823901b2009c1c180e309ca07aa013c6dd0086081402380c70882009a020c24504720b5412781250081009e021802702b60d14134805f07560cc202fc0f9039e0d0c2ae8ee31dce392470c8ea510760b643b1403d85f600f40098086807b00f43f9803d0012036c0098245047208b41568043013e0e0c1bd80a50192046c819834303763adc77f8eed1dc63ac422982db00be01fc0f08f6e814b0e0c1b7801301b2010c06381f11ed207141da84e503a241641a1840b10ca174204fc6511e6e031c04980ef0a91011e052877e807b002406d8013048a08e402185a7007a02e438987170e32191405b838b0426039c06c8281067e0cdc36b82a1029a0e64005403d8026002406d80430172004c00480db048a08e402180d9007a1be40238383014a027c31c885b032213941fe81830a85027e36e8245045a16b407b858b0f2d011e122809f048a08e4167817101b21b7427e8c9f091a3c5201ec0130012036c1168043007a0e0c1b780b1008e0642058caa1037a0e541a8817f0ee212e201ec245007a027e070809e807b0b3c0b8803c8083139407b8f0d032100f679b86dd045a010c063817900f20fbc272819110aa205c68385b28027101c00482fb15560bec00480db173e010400986f902ae41bc05181031ead004e00480db05f62e7c020807b0502010c143803d19c202ec10086a30e2a237c19f8337099e0474009403d8012036c17d8041007a080405886a2808302040208120827b097c11c827c824f03f40ee41198dee098c22a8fcb05aa0032046c2ef1f4a0232040d041010100c6386803081ef08b411c824502be16ca03ecfc10555016613186f70451002600180430c3e183c004807d00b21be417d8425014602e41fb8c6d047209ac0628523055502e600180b9032221544298f070a56)) (q (ReplayFast.packedGroup 6 0x944012827f07fa0f6c1984019859e0b4c10f83608013187c26240018032002467f8001003a0c5c07284870dde109451485ed05d20dbc0fc8d130a822214066817d029e23dc2f8852f18c1006e64685351845002600c8009009e000425d8165016a006a01dc00300c9006e39884bb04ca0592004ccff094e006400d800100c610748088009038218543f983b50c122ea4023855d166619e40bd871f1dd221a443688170e121d1401f809b05f60bdc7258ee5071a033c01d403f876a3ba43f9838700de00fc36384a1025a016c258802e80b7002c04b83d4807f0e1c1da8ee90fe6107425380030b4e37741988125003e06fc7538f411d66016c03f80fb03d200fc10a831f04be3b2c05482a704560714063822d1dee110439e842c807f0aa4128802b1dae3afc1c68219007e1f72037c68f0be216a46508aeb051e2e72031c001203500660008019003a33fc03140698c86030c205847505f9018e18b80e500a3190c39884251e7e0fe40fc840b0122344a00eccff0069006600c801d009f143c7ac401d803a006c0018001009e143403480510155013e0b2801d825e1cc4104903b031e01d200cc001003633fc00c90110dba1be424e801d09fa013a00ec70d063e097c796822705c10066808901b010e063c00c801d0d8e04b406c401d831e00641da8331024a018c037802b04be0072037c40d073d007609283b5079a0d341bd81528033006400e8ddd026a322c1e686c7070201bc1a440778aba03cc77c40758e62071c08f406589f6075c06f4059937a14b44dd404f843a038a017c02f049e0f0409a83688093088406681ab0b362212023cfcb0dee04b401680d90056009419883b5203500b630782630dee006403a83bb206a09fc36a8fe4804b0c8407e805e80370094016820f0006114400d402d804a33fc016404580f6000c051906f05be142406981431ba23c441f4402d800200d2013c07b00061bdc08c87d5001a183c1848307004e09840668421024500960ba802480530c24001807b00da187c0d18250804b117400080252021009e2cd802c804b145c7ac40178aba0a2a004cc8d0a5a31ba000c0030002009400b800909ca075c0194001804a005c019802500121cc400080430412109451481c720760ba41b78359023e02140fc8d130a82219402c4025802e0024000802909ca075c2d3873109ca00941da80ab00d201240688264804b009c27280050a8a0944012812d0276099a01ec06510c900a600b800900520d44000803d008a27f42998a90808b005c004800100520d4401e85a7004e01140218d9910aa20b43988597008e01c402785b706121214324825d0d55013e2098116808f013c2cb404580520d442e1403d8e62010c104842503ae28a40e3903b05d213ec1b780c71b32047c1ac847510aa063c0428d130e1201c42a08865061e032c582402980121b7439880170002010c01e8caf10aa205c014870f063a05241bd8f31070e085c514865d0c8605140024029807a005c0048001008600a40e181d7145213ec1b7896310ca15344b24029808632bc42a88170dc61b742d38029004e0acc1188045114e1b1c36686d10daa111478782630bea06cc0fd85e28053010c0eb8a29005213ec1b7897510c900f600b800100860c3c4c28231007a3f047c789f1039627e201ec009002e000418789850052256429989d68053010c21282e9008e02141ac40098006002400b80290dfa0a5c1758351008600f4039cd39135900f637d85350ae2159c29b80ad0c2a17ec52886590d4205aa014c00905e6002400b800100860d440448b91195e215440b81511a1212bc4d5852d13590026004801720020d4401485b100ed00a629685391295002600b8001001201cc01e8017000200a2039c009002e01cc55087f3083101ce00b800106a208c4272804300e6272c2988105005e023424e8ac3043a044409282dd13ba0e1c2c7818713190236272808780d20ed47b4813506fe1b1c09640738df614b44cc87f303e9002600b8001001200a40d48a9280530d444b2852d12cd0026039800100120dec02681c50521002600b8073010e02340218caf10aa20b436e8095097e12746ee80290a5a2bf400480991695002600080430436095c0388009168d00a624e8ddd097e010c6578855105a1b7457d8029167e0266397830901d23e34217807116e6029a014c0010086086c12b8028812b005c0398087011a010c6578853100e1b8c36e800106862a9c432836f1f1a02545a58b2b0436196c0d88071168e37740044095808621941b78caf10a6201c78386e30dba00042968b29167e06c410d80a11bba00a60388b3b001300a4004408d808632bc429880710aa205c371835104621fcc02288a706861b1c36686d10daa219446c836f04c606c44e04087802e402c1a889d70a5a278a039c01708320d444cc81050a62272a02fc2631f0d00f64ad84f9152500c6238835113c614dc4d340178006005c01884e5041e1cc42c282ff08b2017c23584a88063005c000803102ea010c0398caf10aa216c0ce85c1102e05443a282311a122dd41d084af044600f4106808d05d2011c04381cd0c86291a046c20f0e62010c564836f03f22b1c43240878d26109c023403d841e00f4242818b0c920c940998f7a8107001411983d280e7005c018817502c2149a02fc20f064d) (q (ReplayFast.packedGroup 6 0x37e45eb8c3b1926119c2a38600802b2d144ec835118ed003e012801d0055003617d86510136031463683f70032087c03e8679001a00bc00781c5015e0432009c35d1935003e135808f068a19740ee400d81361944020851e80170024005800d048e186407a400d80023fba005c0090002002c0d684308017002400081ad19fe00b400585fd00860d74290819110a63c1c1a180651b7e31c2004c009001a003c0ba820f08a2058428d807b01050036004800d0dde0c2400a82b50025005630a800d80121cc4006801b0412071c00a401b801e00cc004800d0a02004e000820a801b0024398800d0c321e8a006c00d001e002439880430df60004016835d0026075c02884e5063214bc62a4013800211b2006c0090e62003c021801b0db619340a4800d041210940098f13003e0b04367834b04da09bc143400d8036002430c800c8037003c00480430df6000401680210036075c51484e506de07e401e401b8002006c01d84568043120c58e401b8e6212fc019847f115e09940348562802f14f460740138e62082421281c720760fe42ac81ef023d003e0048731001e0bd42808619002608240e387a3002b40ec08f4013801a0c8a007c009000233fc2ef8a7b03ae143430b400d88fe19341db83528013004c007800d000218540048b45178e0d444ec8ead1fd9004e0098015001a003c0228a9f00c50056007800d0026006c023804319fe005c0b780270cf20084018870107fe0d7c1d2827500522104421883f105a1ccc78381e30e3e07cc24d816d076600540d784b6806305bc00d8027004219e4023885b10a61d140148c3518fa300c5a58c830ab6125c2c8804d00ae0602014c61900f6010c0b780270d1e0ba41408d3311ce09e476c4027846e0edc6e74017808e010c0cf805b028e005c27280af00ba09cc1dc812d049a0dfa00bc70110a63c1c1a18dbe8027003c0068001168a0d444ec8045001e00040068b4506a2276463a8001004e31c463c81b7009e117421a400f801e0024007800d0086005c37c8619003600d40228f83153e004c29c8535006e0d4401840138dc600a400982970e022a9c42d874506060caa014c6e306a214d44c480eb12c226d44d989b1051a29441994017801e186401480490a7211c401b803f002e286a024c00d001e00a430c83510a7214d4018816f172100c60188959074e26e2014c00d001e006c02180290a5a00fc11b8013207e2ca201fc3b7077214aa00dc6190db61bdc7e58dc90b3e098c2c9862b003600e2014c00d06a2003c29c8535005201640b78be5147a2fa437180430cb629440274029801a003c014857b02de2d02014c4ed0086151c553852d0cb6273c0b784bc801f0004007861519fe0044014807b00da014c2258d6880230074030400f801a010c67f8001001e0114016803f04c6012411080cd05321d1c008403f8002010c01f8b5503ca2d4432d8f390ad22a9a01fc3510a6a26bc3f9801d8a6e00fa007c00d001e009c00e402b96aa2d645968d7916a10076000801d0a5a316a00ec0010a5a14e429a802b003a302422e8a74805715cc22e8be2803b010c00084ed0a8e2a9c32d8c56801f00340218cff000200b429086e30e02214c783800f16aa2cb48038547050a2d4429b86550dee183c7e08b0d02720f0c038400f80020d444f389bf200e14d44f2801d135d003667f8001001a31dc0048cff001a323456c8b4d000231dc644800f0df20ef401a8c7f190a00ac7c18b94805716443748311021620bc39d8a9f0931003e0068cff000231dc007816f1809005608583b305120dd2007cc8d186e1bac6448ad9001e32140458b95002a31fc6e480751765005632c810b0c7a21b400a400f846e0ee4007400d801a00ac004c6470e5e0c24004402b801a33fc0008615004b14dc5eb400d804a33fc006800116ae0ef45af803516da01145b486e900e2195c54c88cf11a600ac1aa8fb716061f0c1d9863d105a21b44208fc915de13042a583710e0a0bb402f4025801a33fc03783bd001a0094022c2250089009667f800d00de009429a8a9f183d009601a802b0a6a2a7c60d8b7d156a009460a405f88d21a4201ac237034a13341d684d6804b042c41787bd0069006e02f834709ae01ac08487de802f019c06b400d80e633fc00b801b0dee00347e5826308aa135a00dc16f00f61864012801b11ce34cc152823d04fd006e0bd85350036307c55a8beb182a2df460d82851efe042a012c16f046e0edc5d94017802e02bc28f800f011600940bd86790a6a2ecc09881a720c63b52012c61909b201da007c6db0e1a06942ca8641047a0374012800f0dee098c0ff40258a3e02bc79881b50aba009200bc619077208dc03a817b0cf214b429c8a652036122400b40758dee167c7ec82630b261c4c46c407399fe01be000901480cb37c41a88100805b00b45ac4025822a04fc012404f808632bc4ae804e80c70bcc1a8807280b7276c1a88b46809f010c32d8dc70d1e0dbc17486a2808f1b9c3728c30806b14dc2968035201e2f0c57283bf00ce193408883731ffa08b40ae8b8e807f07b45eb402d93d20d4464e401f9ee2007c0ec402b9f061be404540238df2084c1498583048a09ac16a81e7094a0564011402581e639aa005c6f7000604b41da802d0a860094005401d8c1e3f2c37b812d04c6000c01680d90056) (ReplayFast.packedGroup 4 0x180090496002400584ef000e002c00482fb01aa0034000800f000a012c11c824515ba0152007c0090166001a006c1ad001d0006003800b0012101c01d84ab0002005c53d400b8012002c00682470025003600380450016000437d80150022000437d8015000e1fcc29a802080170024003800d0c9e1be401a861901ba08fc005400d8002003467f802518ed00360048007001a000463b87f320c1003632882fb0b46006404d800c80330bec395838b0b463d6427f860d19de142c328813f0426024c08d80191a5a008a003c00704960022009c1a70071001e0048013000e01ec30c830a8027001c00484070026000422180070012020400e8013000e002408c807b00020bec00f8005050632742f7801b1935007e11c82450341006e00d8c76803b14740034013800e00242038009000e004c00081b68027026c17d82010d46237c0ed837b05e100360c68018800f002400680070012000417d84250416000417d8425016a1242007c64f0e620bec0c4885701aa14440cb8360800f0024003800d8c9e065c30c80dd047e230c362800b831203b41554007801600240008cff0026003400a800f05f61bdc7e587d5040604b416a8079000e0614063851f05ce116c1f1400f8002003c29b8bd28037)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35381 : (runProg 6 (evenMask 217) (s35381,get4 s35381 0) p35381).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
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
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h69 h79 h84 h87 h91 h94 h96 h99 h100 h109 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s35381 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z796 96),Z4927,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1893,Z5770,Z1893,Z1893⟩,⟨Z2694,Z6759,Z2694,Z2694⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4014,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5048,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u100 Z2068 100),(R Z5846 u127 127),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R Z2877 u87 87) u127 127),Z7200,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4603,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1222 96),Z5336,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2272,Z6148,Z2272,Z2272⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z573,Z4796,Z573,Z573⟩,⟨(R u96 Z1642 96),Z5552,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R Z2501 u110 110),Z6452,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z4970,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u46 Z1926 46),(R Z5787 u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6887,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R Z296 u69 69),Z4095,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5234 u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u121 Z2119 121),Z5864,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2916,Z7287,Z2916,Z2916⟩⟩,⟨⟨Z470,Z4674,Z470,Z470⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5378,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u46 Z2297 46),Z6232,(R u46 Z2297 46),(R u46 Z2297 46)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z603,Z4855,Z603,Z603⟩,⟨Z1712,Z5581,Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z6524,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z899,Z5014,Z899,Z899⟩,⟨Z1977,(R Z5813 u127 127),Z1977,Z1977⟩,⟨(R u126 Z2803 126),Z6990,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4282 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,Z5281,Z1103,Z1103⟩,⟨Z2191,Z5996,Z2191,Z2191⟩,⟨(R u121 Z2953 121),Z7566,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z490,Z4734,Z490,Z490⟩,⟨(R u91 Z1386 91),(R Z5395 u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2401,Z6300,Z2401,Z2401⟩,Z3326⟩,⟨⟨Z652,Z4871,Z652,Z652⟩,⟨Z1756,(R Z5729 u109 109),Z1756,Z1756⟩,⟨Z2611,(R Z6632 u99 99),Z2611,Z2611⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),(R Z5032 u109 109),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2023 71),(R Z5830 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2836,Z7126,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z362 71),(R Z4418 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),Z5300,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2240 u99 99),Z6060,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3018,Z7729,Z3018,Z3018⟩⟩,⟨⟨Z548,Z4774,Z548,Z548⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5411 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6384,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3385⟩,⟨⟨(R u7 Z707 7),Z4887,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1862 100),Z5754,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2657,Z6694,Z2657,Z2657⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z800 96),Z4941,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1898,Z5774,Z1898,Z1898⟩,⟨(R u100 Z2698 100),Z6763,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z269,Z4030,Z269,Z269⟩,⟨Z1027,(R Z5053 u127 127),Z1027,Z1027⟩,⟨Z2072,Z5850,Z2072,Z2072⟩,⟨Z2888,Z7222,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z428 65),(R Z4619 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u84 Z1226 84) 96),(R Z5365 u109 109),(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R u100 Z2277 100),Z6172,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R Z3120 u92 92)⟩,⟨⟨Z579,Z4816,Z579,Z579⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5561 u109 109),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R Z2506 u110 110),Z6472,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3800,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),Z4975,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u46 Z1935 46),(R Z5792 u109 109),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6892,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z303 7),Z4110,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1074 u69 69),Z5265,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2145,Z5869,Z2145,Z2145⟩,⟨Z2927,Z7292,Z2927,Z2927⟩⟩,⟨⟨Z477,(R Z4690 u127 127),Z477,Z477⟩,⟨(R u28 Z1302 28),(R Z5382 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2313,Z6248,Z2313,Z2313⟩,(R u126 Z3302 126)⟩,⟨⟨Z618,Z4859,Z618,Z618⟩,⟨(R u100 Z1739 100),Z5710,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2576,(R Z6576 u99 99),Z2576,Z2576⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z904 84),Z5018,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1987 7),(R Z5818 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2812 126),Z7034,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z334,Z4295,Z334,Z334⟩,⟨Z1121,(R Z5287 u109 109),Z1121,Z1121⟩,⟨Z2200,Z6016,Z2200,Z2200⟩,⟨(R u121 Z2957 121),Z7629,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z500,Z4742,Z500,Z500⟩,⟨(R (R u91 Z1390 91) u92 92),Z5399,(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨Z2409,(R Z6324 u99 99),Z2409,Z2409⟩,Z3351⟩,⟨⟨(R u46 Z659 46),(R Z4875 u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1787 u36 36),Z5733,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2620,(R Z6648 u99 99),Z2620,Z2620⟩,Z3589⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3882,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z999 84),Z5036,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2050,(R (R Z5834 u109 109) u127 127),Z2050,Z2050⟩,⟨Z2848,Z7165,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z366 71),Z4554,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,Z5304,Z1182,Z1182⟩,⟨Z2245,Z6084,Z2245,Z2245⟩,⟨(R u57 Z3029 57),Z7816,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z553,Z4778,Z553,Z553⟩,⟨(R Z1495 u94 94),Z5415,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u46 Z2456 46),Z6400,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3412⟩,⟨⟨(R u7 Z716 7),(R Z4893 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 (R Z1866 u99 99) 100),Z5758,(R u100 (R Z1866 u99 99) 100),(R u100 (R Z1866 u99 99) 100)⟩,⟨(R Z2663 u99 99),Z6708,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z804 96),Z4946,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1918 u109 109),Z5779,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨(R u100 Z2704 100),Z6815,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z288,(R Z4046 u127 127),Z288,Z288⟩,⟨Z1041,(R Z5200 u109 109),Z1041,Z1041⟩,⟨Z2076,Z5854,Z2076,Z2076⟩,⟨(R (R Z2902 u54 54) u64 64),Z7226,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z440,(R Z4642 u109 109),Z440,Z440⟩,⟨(R u57 Z1242 57),Z5369,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2281,Z6188,Z2281,Z2281⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z593 u92 92),Z4822,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u1 Z1666 1),(R (R Z5565 u109 109) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z6488,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,Z5005,Z882,Z882⟩,⟨Z1962,Z5797,Z1962,Z1962⟩,⟨Z2757,Z6896,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z308 7),Z4235,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,Z5270,Z1079,Z1079⟩,⟨Z2166,Z5960,Z2166,Z2166⟩,⟨(R u57 Z2939 57),Z7395,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z482,Z4699,Z482,Z482⟩,⟨(R (R Z1337 u92 92) u94 94),Z5387,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6268 u99 99),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z624,Z4863,Z624,Z624⟩,⟨Z1744,Z5714,Z1744,Z1744⟩,⟨(R (R Z2585 u54 54) u58 58),Z6592,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z915,Z5022,Z915,Z915⟩,⟨(R u7 Z1995 7),(R (R Z5822 u109 109) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2818 126),Z7040,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4306,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1127 u94 94),(R (R Z5291 u109 109) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2222,Z6030,Z2222,Z2222⟩,⟨(R u121 Z2961 121),Z7682,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z518 u27 27),Z4746,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u28 Z1410 28),Z5403,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2420,Z6344,Z2420,Z2420⟩,Z3357⟩,⟨⟨Z680,(R Z4879 u109 109),Z680,Z680⟩,⟨Z1791,(R Z5737 u127 127),Z1791,Z1791⟩,⟨Z2631,Z6664,Z2631,Z2631⟩,Z3606⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3886,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1006 84),Z5040,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2055 u36 36),Z5838,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2854,Z7172,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z370 71),Z4571,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5308,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2252,Z6108,Z2252,Z2252⟩,⟨(R u121 Z3047 121),Z7841,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z557,(R Z4783 u127 127),Z557,Z557⟩,⟨Z1568,Z5537,Z1568,Z1568⟩,⟨(R u46 Z2465 46),Z6420,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3425⟩,⟨⟨(R u7 Z723 7),(R Z4897 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1870 100),(R Z5762 u109 109),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2667,Z6733,Z2667,Z2667⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z4950,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1922 u69 69) u109 109),Z5783,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6881,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z292,Z4086,Z292,Z292⟩,⟨Z1049,Z5206,Z1049,Z1049⟩,⟨(R u57 Z2089 57),(R Z5859 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2909,(R Z7274 u99 99),Z2909,Z2909⟩⟩,⟨⟨Z459,Z4655,Z459,Z459⟩,⟨(R u121 Z1270 121),(R Z5374 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 Z2285 100),Z6212,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z597 u92 92),(R Z4851 u109 109),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1695 65),Z5577,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),(R Z6508 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3822,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z891 84),Z5010,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1972 u110 110),(R Z5801 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2766,Z6900,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z314 7),Z4258,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5277 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2186,Z5976,Z2186,Z2186⟩,⟨(R u121 Z2949 121),Z7510,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z486,(R Z4707 u127 127),Z486,Z486⟩,⟨(R u91 Z1379 91),(R Z5391 u109 109),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6284,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3320⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z4867 u127 127),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u100 Z1752 100),(R Z5725 u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2605,Z6612,Z2605,Z2605⟩,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z941 u20 20) u27 27),Z5027,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u71 Z2012 71),(R Z5826 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2827,Z7051,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z342 7),Z4394,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),Z5296,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2236 u99 99),Z6044,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7687,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4750 u127 127),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1447,(R Z5407 u127 127),Z1447,Z1447⟩,⟨Z2432,Z6360,Z2432,Z2432⟩,Z3375⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4883,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u100 Z1858 100),Z5744,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2640,Z6680,Z2640,Z2640⟩,Z3613⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3982,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1015 84),Z5044,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u100 Z2061 100),(R Z5842 u127 127),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z2873 u87 87) u127 127),Z7189,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4590 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5312 u127 127),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2261,Z6124,Z2261,Z2261⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7849,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u28 Z563 28),Z4792,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1578 u27 27) u32 32),Z5544,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2487,Z6436,Z2487,Z2487⟩,Z3441⟩,⟨⟨Z773,(R Z4902 u127 127),Z773,Z773⟩,⟨Z1877,(R Z5766 u109 109),Z1877,Z1877⟩,⟨(R (R Z2689 u20 20) u36 36),Z6749,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3694,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z797,(R Z4929 u109 109),Z797,Z797⟩,⟨Z1894,Z5771,Z1894,Z1894⟩,⟨(R u100 Z2695 100),Z6760,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4018 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5049,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u100 Z2069 100),Z5847,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2878,(R Z7208 u99 99),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z422 65),Z4610,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1223 96),Z5338,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u100 Z2273 100),Z6152,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3114⟩,⟨⟨Z574,Z4797,Z574,Z574⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z5558 u127 127),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R Z2502 u110 110),Z6460,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),(R Z4971 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,(R Z5788 u127 127),Z1928,Z1928⟩,⟨Z2719,Z6888,Z2719,Z2719⟩⟩,⟨⟨(R Z297 u69 69),Z4098,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1071 u87 87),Z5258,(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R u121 Z2123 121),Z5866,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2921,Z7288,Z2921,Z2921⟩⟩,⟨⟨Z472,Z4675,Z472,Z472⟩,⟨(R u121 Z1279 121),Z5379,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2299 46),Z6236,(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z606,Z4856,Z606,Z606⟩,⟨Z1729,(R Z5583 u127 127),Z1729,Z1729⟩,⟨(R u121 Z2551 121),Z6528,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z901 84),Z5015,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1981 7),Z5814,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2806 126),Z7015,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4286,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,(R Z5284 u127 127),Z1105,Z1105⟩,⟨Z2194,(R Z6004 u99 99),Z2194,Z2194⟩,⟨(R u121 Z2954 121),(R Z7615 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z491,Z4735,Z491,Z491⟩,⟨(R u91 Z1387 91),(R (R Z5396 u109 109) u127 127),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2402,Z6304,Z2402,Z2402⟩,Z3328⟩,⟨⟨Z653,Z4872,Z653,Z653⟩,⟨Z1758,(R Z5730 u109 109),Z1758,Z1758⟩,⟨Z2612,(R Z6636 u99 99),Z2612,Z2612⟩,Z3581⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5033 u109 109),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R Z2024 u99 99),(R (R Z5831 u109 109) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2837,Z7150,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z363 71),(R Z4522 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),Z5301,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2241 u99 99),Z6068,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u57 Z3019 57),Z7730,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u28 Z549 28),Z4775,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5412,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6388,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3386⟩,⟨⟨(R u7 Z710 7),(R Z4888 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1863 100),Z5755,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2660 u99 99),Z6696,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z801 96),Z4942,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1900,Z5775,Z1900,Z1900⟩,⟨(R u84 Z2699 84),Z6789,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z270,Z4031,Z270,Z270⟩,⟨Z1028,Z5054,Z1028,Z1028⟩,⟨(R u100 Z2073 100),(R Z5851 u127 127),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2897,Z7223,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z430 65),(R Z4622 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1227 84),Z5366,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2278,Z6176,Z2278,Z2278⟩,(R Z3123 u92 92)⟩,⟨⟨Z581,(R Z4818 u109 109),Z581,Z581⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R Z5562 u109 109),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨Z2507,Z6476,Z2507,Z2507⟩,Z3475⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3801,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z859,Z5002,Z859,Z859⟩,⟨Z1951,(R Z5794 u109 109),Z1951,Z1951⟩,⟨(R (R Z2743 u54 54) u61 61),Z6893,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4118 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5266,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u46 Z2147 46),(R Z5871 u127 127),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2928,Z7367,Z2928,Z2928⟩⟩,⟨⟨Z478,Z4694,Z478,Z478⟩,⟨(R (R Z1313 u30 30) u58 58),Z5383,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2321 u61 61),Z6252,(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z620,(R Z4860 u109 109),Z620,Z620⟩,⟨(R u100 Z1740 100),Z5711,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6580,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z905 84),Z5019,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1990 7),(R Z5819 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2813 126),Z7035,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4298,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),(R Z5288 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2207,Z6020,Z2207,Z2207⟩,⟨(R u121 Z2958 121),Z7631,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4743 u109 109),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R u91 Z1391 91) u92 92),Z5400,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2411,Z6328,Z2411,Z2411⟩,Z3352⟩,⟨⟨Z663,(R Z4876 u109 109),Z663,Z663⟩,⟨(R Z1788 u36 36),Z5734,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2623,(R Z6652 u99 99),Z2623,Z2623⟩,Z3591⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3883,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1000 84),Z5037,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2052 u36 36),(R Z5835 u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2849,Z7167,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z367 71),Z4562,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1186,Z5305,Z1186,Z1186⟩,⟨Z2246,Z6092,Z2246,Z2246⟩,⟨(R u57 Z3030 57),(R Z7827 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u28 Z554 28),Z4779,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1496 u94 94),(R Z5416 u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u46 Z2458 46),Z6404,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3413⟩,⟨⟨(R u7 Z719 7),Z4894,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 (R Z1867 u99 99) 100),Z5759,(R u100 (R Z1867 u99 99) 100),(R u100 (R Z1867 u99 99) 100)⟩,⟨(R Z2664 u99 99),Z6712,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z806 u79 79),Z4947,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R (R Z1919 u69 69) u109 109),Z5780,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u84 Z2705 84),(R Z6866 u99 99),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z289,Z4058,Z289,Z289⟩,⟨Z1044,Z5201,Z1044,Z1044⟩,⟨Z2080,Z5855,Z2080,Z2080⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7231 u99 99),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z452,(R (R Z4646 u109 109) u127 127),Z452,Z452⟩,⟨(R u57 Z1254 57),Z5370,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u100 Z2282 100),Z6192,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u126 Z3197 126)⟩,⟨⟨Z594,Z4823,Z594,Z594⟩,⟨(R u1 Z1672 1),Z5569,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z6492,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3808,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z884,Z5006,Z884,Z884⟩,⟨Z1963,Z5798,Z1963,Z1963⟩,⟨Z2758,Z6897,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z309 7),Z4246,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1082,Z5271,Z1082,Z1082⟩,⟨Z2177,Z5964,Z2177,Z2177⟩,⟨(R u57 Z2945 57),Z7396,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z483,Z4702,Z483,Z483⟩,⟨(R Z1339 u94 94),Z5388,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6272,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3317⟩,⟨⟨Z625,Z4864,Z625,Z625⟩,⟨Z1746,Z5715,Z1746,Z1746⟩,⟨(R (R Z2586 u54 54) u58 58),Z6596,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,Z5023,Z917,Z917⟩,⟨(R u7 Z1996 7),(R Z5823 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2821,(R Z7046 u99 99),Z2821,Z2821⟩⟩,⟨⟨(R u7 Z339 7),Z4307,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1128 u94 94),Z5292,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2225,Z6032,Z2225,Z2225⟩,⟨(R u121 Z2962 121),Z7683,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4747,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),Z5404,(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32)⟩,⟨Z2425,Z6348,Z2425,Z2425⟩,Z3359⟩,⟨⟨Z683,(R Z4880 u109 109),Z683,Z683⟩,⟨(R u100 Z1855 100),Z5738,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2632,Z6668,Z2632,Z2632⟩,Z3609⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3947,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1008 84),(R Z5041 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u100 Z2057 100),Z5839,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2857,Z7173,Z2857,Z2857⟩⟩,⟨⟨Z386,Z4578,Z386,Z386⟩,⟨(R Z1205 u20 20),(R Z5309 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2254,Z6112,Z2254,Z2254⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7844,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u28 Z558 28),Z4789,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1569,Z5538,Z1569,Z1569⟩,⟨(R u46 Z2469 46),(R Z6424 u99 99),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3427⟩,⟨⟨(R u7 Z725 7),Z4898,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,(R Z5763 u109 109),Z1871,Z1871⟩,⟨Z2668,Z6744,Z2668,Z2668⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z4951 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1923 u69 69) u109 109),Z5784,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨(R u100 Z2709 100),Z6884,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z293,(R Z4090 u109 109),Z293,Z293⟩,⟨Z1054,(R Z5207 u127 127),Z1054,Z1054⟩,⟨(R u57 Z2095 57),Z5860,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2910,(R Z7275 u99 99),Z2910,Z2910⟩⟩,⟨⟨Z461,Z4662,Z461,Z461⟩,⟨(R u121 Z1271 121),Z5375,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z2286 100),Z6216,(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R Z598 u92 92),Z4852,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1703 65),Z5578,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),Z6512,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z892 84),(R Z5011 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1974 u110 110),Z5805,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2767,Z6915,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z315 7),Z4270,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5278,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2187 u110 110),Z5980,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2950 121),Z7520,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z487,Z4722,Z487,Z487⟩,⟨(R u91 Z1381 91),(R Z5392 u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6288,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3321⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R Z4868 u109 109),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u100 Z1753 100),(R Z5726 u109 109),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2607,Z6616,Z2607,Z2607⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5029 u109 109),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u71 Z2013 71),(R (R Z5827 u109 109) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2830,Z7093,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z343 7),Z4405,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R Z5297 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2237 u99 99),Z6048,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7723,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z541 u79 79),Z4768,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1461,Z5408,Z1461,Z1461⟩,⟨(R (R Z2449 u79 79) u109 109),Z6368,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3380⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4884,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u100 Z1859 100),Z5745,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2643,Z6684,Z2643,Z2643⟩,Z3620⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3986,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5045,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u100 Z2062 100),Z5843,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2874 u87 87),(R Z7195 u99 99),(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u1 Z398 1),Z4594,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5332 u109 109),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2269,Z6128,Z2269,Z2269⟩,⟨Z3071,Z7850,Z3071,Z3071⟩⟩,⟨⟨Z564,Z4793,Z564,Z564⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5548,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2489,Z6440,Z2489,Z2489⟩,Z3443⟩,⟨⟨(R Z779 u32 32),(R Z4903 u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1879,(R (R Z5767 u109 109) u127 127),Z1879,Z1879⟩,⟨(R (R Z2690 u20 20) u36 36),Z6751,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z798 96),Z4930,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1895,Z5772,Z1895,Z1895⟩,⟨(R u84 Z2696 84),Z6761,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z247,Z4022,Z247,Z247⟩,⟨Z1023,Z5051,Z1023,Z1023⟩,⟨Z2070,Z5848,Z2070,Z2070⟩,⟨Z2884,Z7219,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z424 65),Z4614,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,(R Z5339 u127 127),Z1224,Z1224⟩,⟨Z2274,Z6162,Z2274,Z2274⟩,Z3118⟩,⟨⟨Z576,(R Z4798 u127 127),Z576,Z576⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R Z5559 u109 109),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R Z2503 u110 110),Z6464,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z4972,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u46 Z1929 46),(R Z5789 u109 109),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2735,Z6889,Z2735,Z2735⟩⟩,⟨⟨(R Z298 u69 69),Z4102,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5260 u109 109),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u121 Z2125 121),(R Z5867 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2925,Z7290,Z2925,Z2925⟩⟩,⟨⟨Z473,Z4682,Z473,Z473⟩,⟨(R u121 Z1280 121),Z5380,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2304 46),Z6240,(R u46 Z2304 46),(R u46 Z2304 46)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z609,Z4857,Z609,Z609⟩,⟨(R Z1734 u36 36),(R Z5585 u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2556,Z6532,Z2556,Z2556⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z902 84),Z5016,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1984 7),(R Z5815 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2807 126),Z7031,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4290,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,(R Z5285 u109 109),Z1108,Z1108⟩,⟨Z2196,Z6008,Z2196,Z2196⟩,⟨(R u121 Z2955 121),Z7627,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z492,Z4737,Z492,Z492⟩,⟨(R (R u91 Z1388 91) u92 92),Z5397,(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨Z2404,Z6308,Z2404,Z2404⟩,Z3335⟩,⟨⟨Z654,Z4873,Z654,Z654⟩,⟨Z1763,(R (R Z5731 u109 109) u127 127),Z1763,Z1763⟩,⟨Z2613,(R Z6640 u99 99),Z2613,Z2613⟩,Z3585⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z958 91),(R Z5034 u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2030,(R Z5832 u109 109),Z2030,Z2030⟩,⟨Z2839,(R Z7155 u99 99),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z364 71),Z4530,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),(R Z5302 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,(R Z6076 u99 99),Z2242,Z2242⟩,⟨(R u57 Z3020 57),Z7731,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z551,(R Z4776 u109 109),Z551,Z551⟩,⟨Z1485,Z5413,Z1485,Z1485⟩,⟨Z2454,Z6392,Z2454,Z2454⟩,Z3388⟩,⟨⟨(R u7 Z713 7),Z4889,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1864 100),Z5756,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2661,Z6700,Z2661,Z2661⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z802,(R Z4944 u109 109),Z802,Z802⟩,⟨Z1903,Z5776,Z1903,Z1903⟩,⟨(R u100 Z2700 100),Z6790,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z271,Z4038,Z271,Z271⟩,⟨Z1032,(R Z5055 u127 127),Z1032,Z1032⟩,⟨(R u100 Z2074 100),(R Z5852 u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7224,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4630 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1228 96),Z5367,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u100 Z2279 100),Z6180,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z585,Z4819,Z585,Z585⟩,⟨Z1659,(R Z5563 u109 109),Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6480,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3488⟩⟩,⟨⟨⟨Z35,Z3803,Z35,Z35⟩,⟨Z864,Z5003,Z864,Z864⟩,⟨Z1954,(R (R Z5795 u109 109) u127 127),Z1954,Z1954⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6894 u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4221 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,Z5268,Z1076,Z1076⟩,⟨(R u46 Z2149 46),(R Z5872 u127 127),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2929,Z7387,Z2929,Z2929⟩⟩,⟨⟨Z479,Z4695,Z479,Z479⟩,⟨Z1322,Z5384,Z1322,Z1322⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6260,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,(R u126 Z3304 126)⟩,⟨⟨Z621,Z4861,Z621,Z621⟩,⟨(R u100 Z1741 100),Z5712,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6584,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z906 84),(R Z5020 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1992 7),(R Z5820 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2815 126),Z7036,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4302,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1124 u94 94),(R Z5289 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2212,Z6024,Z2212,Z2212⟩,⟨(R u121 Z2959 121),Z7641,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z515,Z4744,Z515,Z515⟩,⟨(R (R u91 Z1392 91) u92 92),Z5401,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨Z2413,Z6332,Z2413,Z2413⟩,Z3353⟩,⟨⟨(R u46 Z670 46),(R Z4877 u109 109),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1789 u36 36),Z5735,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2625,Z6656,Z2625,Z2625⟩,Z3594⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3884,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1002 84),Z5038,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z2053 u36 36),(R (R Z5836 u109 109) u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2850,Z7168,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z368 71),Z4566,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1198,(R Z5306 u127 127),Z1198,Z1198⟩,⟨Z2248,Z6100,Z2248,Z2248⟩,⟨(R u57 Z3032 57),(R Z7830 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z555,Z4780,Z555,Z555⟩,⟨(R Z1498 u94 94),(R Z5417 u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2459,Z6408,Z2459,Z2459⟩,Z3422⟩,⟨⟨(R u7 Z720 7),Z4895,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 (R Z1868 u99 99) 100),(R Z5760 u127 127),(R u100 (R Z1868 u99 99) 100),(R u100 (R Z1868 u99 99) 100)⟩,⟨(R Z2665 u99 99),Z6713,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,Z4948,Z811,Z811⟩,⟨(R Z1920 u69 69),Z5781,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u100 Z2706 100),Z6878,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z290,Z4078,Z290,Z290⟩,⟨Z1046,Z5203,Z1046,Z1046⟩,⟨Z2083,(R Z5856 u127 127),Z2083,Z2083⟩,⟨Z2905,(R Z7241 u99 99),Z2905,Z2905⟩⟩,⟨⟨Z453,Z4650,Z453,Z453⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5372 u127 127),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u100 Z2283 100),Z6200,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z595 u92 92),Z4849,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1692 65),Z5570,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),Z6500,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3809,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),Z5008,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1969,Z5799,Z1969,Z1969⟩,⟨Z2761,Z6898,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z311 7),(R Z4249 u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1088,Z5275,Z1088,Z1088⟩,⟨(R Z2183 u110 110),Z5968,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2946 57),Z7484,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z484,Z4703,Z484,Z484⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5389 u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6276,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3318⟩,⟨⟨Z631,Z4865,Z631,Z631⟩,⟨(R u100 Z1749 100),(R Z5716 u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2593,Z6600,Z2593,Z2593⟩,Z3550⟩⟩,⟨⟨⟨Z87,Z3859,Z87,Z87⟩,⟨(R (R Z938 u20 20) u27 27),Z5025,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u7 Z1997 7),(R Z5824 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,Z7049,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),(R Z4310 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),Z5293,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2228,Z6036,Z2228,Z2228⟩,⟨(R u121 Z2963 121),Z7684,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u91 Z522 91),Z4748,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u32 32),Z5405,(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u32 32)⟩,⟨Z2426,Z6352,Z2426,Z2426⟩,Z3372⟩,⟨⟨Z689,(R Z4881 u109 109),Z689,Z689⟩,⟨(R u100 Z1856 100),Z5740,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2634,Z6672,Z2634,Z2634⟩,Z3610⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3955,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1009 84),Z5042,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2058,Z5840,Z2058,Z2058⟩,⟨Z2863,Z7179,Z2863,Z2863⟩⟩,⟨⟨Z387,Z4582,Z387,Z387⟩,⟨(R Z1206 u32 32),Z5310,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2255,Z6116,Z2255,Z2255⟩,⟨(R u121 Z3058 121),Z7845,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u28 Z560 28),Z4790,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5541 u127 127),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2472,Z6428,Z2472,Z2472⟩,Z3428⟩,⟨⟨Z758,(R Z4900 u127 127),Z758,Z758⟩,⟨Z1873,(R Z5764 u109 109),Z1873,Z1873⟩,⟨Z2671,Z6746,Z2671,Z2671⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z4968,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R Z5785 u127 127),Z1924,Z1924⟩,⟨(R u84 Z2710 84),Z6885,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R Z294 u69 69),Z4093,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1056,(R Z5227 u109 109),Z1056,Z1056⟩,⟨(R u121 Z2112 121),(R Z5862 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2911,(R Z7276 u99 99),Z2911,Z2911⟩⟩,⟨⟨Z467,Z4666,Z467,Z467⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5376,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u100 Z2288 100),Z6224,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3231⟩,⟨⟨Z599,Z4853,Z599,Z599⟩,⟨(R u65 Z1704 65),Z5579,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z6516,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z894 84),Z5012,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1975 u110 110),Z5809,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2770,Z6957,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z316 7),Z4274,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5279,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2188 u110 110),Z5984,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2951 121),Z7562,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z488,(R Z4726 u127 127),Z488,Z488⟩,⟨(R u91 Z1384 91),(R Z5393 u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6292,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3322⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z4869,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u100 Z1754 100),(R Z5727 u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2608,Z6624,Z2608,Z2608⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z943 u27 27),(R Z5030 u109 109),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2018 71),(R Z5828 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2833,Z7105,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z344 7),Z4406,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z5298,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2238,Z6052,Z2238,Z2238⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7727,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z546,Z4770,Z546,Z546⟩,⟨Z1464,Z5409,Z1464,Z1464⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z6376 u99 99),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3382⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4885,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u100 Z1860 100),Z5750,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2646,Z6688,Z2646,Z2646⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4006,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5046 u127 127),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2064,Z5844,Z2064,Z2064⟩,⟨(R (R Z2875 u87 87) u127 127),Z7198,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4595,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1220 84),Z5333,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u100 Z2270 100),Z6136,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u28 Z3081 28),Z7851,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u28 Z565 28),Z4794,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u96 Z1640 96),Z5549,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2498,Z6444,Z2498,Z2498⟩,Z3445⟩,⟨⟨(R Z781 u32 32),Z4921,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1885,Z5768,Z1885,Z1885⟩,⟨(R (R Z2691 u20 20) u36 36),Z6753,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z799,Z4931,Z799,Z799⟩,⟨Z1897,(R Z5773 u127 127),Z1897,Z1897⟩,⟨Z2697,Z6762,Z2697,Z2697⟩⟩,⟨⟨Z268,Z4026,Z268,Z268⟩,⟨Z1025,Z5052,Z1025,Z1025⟩,⟨Z2071,(R Z5849 u127 127),Z2071,Z2071⟩,⟨Z2885,(R Z7220 u99 99),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z427 65),(R Z4618 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5363,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2275,Z6168,Z2275,Z2275⟩,(R Z3119 u92 92)⟩,⟨⟨Z577,Z4815,Z577,Z577⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R Z5560 u109 109),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R Z2504 u110 110),(R Z6468 u99 99),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z4973,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u46 Z1933 46),(R Z5790 u109 109),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6890,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z4103,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5263,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2136,(R Z5868 u127 127),Z2136,Z2136⟩,⟨Z2926,Z7291,Z2926,Z2926⟩⟩,⟨⟨Z476,Z4686,Z476,Z476⟩,⟨Z1288,(R Z5381 u127 127),Z1288,Z1288⟩,⟨Z2310,Z6244,Z2310,Z2310⟩,(R u126 Z3301 126)⟩,⟨⟨Z615,(R Z4858 u127 127),Z615,Z615⟩,⟨(R Z1735 u36 36),(R Z5709 u109 109),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2560,Z6572,Z2560,Z2560⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z903 84),Z5017,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1986 7),(R Z5817 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2809 126),Z7032,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),Z4294,(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87)⟩,⟨Z1114,(R Z5286 u109 109),Z1114,Z1114⟩,⟨Z2198,Z6012,Z2198,Z2198⟩,⟨(R u121 Z2956 121),Z7628,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,Z4741,Z493,Z493⟩,⟨(R (R u91 Z1389 91) u92 92),Z5398,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨Z2407,Z6316,Z2407,Z2407⟩,Z3341⟩,⟨⟨Z657,Z4874,Z657,Z657⟩,⟨Z1782,Z5732,Z1782,Z1782⟩,⟨Z2619,(R Z6644 u99 99),Z2619,Z2619⟩,Z3586⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R u84 Z997 84),(R (R Z5035 u109 109) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2044,(R Z5833 u109 109),Z2044,Z2044⟩,⟨Z2840,Z7161,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z365 71),Z4535,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),Z5303,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,Z6080,Z2243,Z2243⟩,⟨(R u57 Z3021 57),Z7794,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u28 Z552 28),Z4777,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1487,(R Z5414 u127 127),Z1487,Z1487⟩,⟨(R u46 Z2455 46),Z6396,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3390⟩,⟨⟨(R u7 Z714 7),Z4891,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 (R Z1865 u99 99) 100),Z5757,(R u100 (R Z1865 u99 99) 100),(R u100 (R Z1865 u99 99) 100)⟩,⟨(R Z2662 u99 99),Z6704,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z803 96),Z4945,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1909,Z5777,Z1909,Z1909⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6791,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨Z287,Z4042,Z287,Z287⟩,⟨Z1038,Z5198,Z1038,Z1038⟩,⟨(R u100 Z2075 100),Z5853,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7225,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z436,(R Z4631 u109 109),Z436,Z436⟩,⟨Z1235,Z5368,Z1235,Z1235⟩,⟨Z2280,Z6184,Z2280,Z2280⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z590,Z4821,Z590,Z590⟩,⟨(R u1 Z1663 1),(R Z5564 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z6484,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z873,(R Z5004 u109 109),Z873,Z873⟩,⟨Z1957,Z5796,Z1957,Z1957⟩,⟨Z2749,Z6895,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z306 7),(R Z4222 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,(R Z5269 u109 109),Z1077,Z1077⟩,⟨(R u46 Z2154 46),Z5956,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2930,Z7392,Z2930,Z2930⟩⟩,⟨⟨Z481,Z4698,Z481,Z481⟩,⟨(R (R Z1336 u92 92) u94 94),Z5386,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6264,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z623,Z4862,Z623,Z623⟩,⟨Z1743,Z5713,Z1743,Z1743⟩,⟨(R Z2584 u58 58),Z6588,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z910,(R Z5021 u109 109),Z910,Z910⟩,⟨(R u7 Z1993 7),(R Z5821 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2816 126),Z7038,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4305,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1126 u94 94),(R Z5290 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2219,Z6028,Z2219,Z2219⟩,⟨(R u121 Z2960 121),(R Z7670 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4745,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1393 91),(R Z5402 u127 127),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2418,Z6340,Z2418,Z2418⟩,Z3355⟩,⟨⟨Z679,(R Z4878 u109 109),Z679,Z679⟩,⟨(R Z1790 u36 36),Z5736,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2626,Z6660,Z2626,Z2626⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3885,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1003 84),Z5039,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2054,(R (R Z5837 u109 109) u127 127),Z2054,Z2054⟩,⟨Z2851,Z7170,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z369 71),Z4570,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5307,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2249,Z6104,Z2249,Z2249⟩,⟨(R u121 Z3046 121),(R Z7831 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u28 Z556 28),Z4782,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1553,(R Z5534 u109 109),Z1553,Z1553⟩,⟨Z2463,Z6416,Z2463,Z2463⟩,Z3424⟩,⟨⟨(R u7 Z722 7),Z4896,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 (R Z1869 u99 99) 100),(R Z5761 u109 109),(R u100 (R Z1869 u99 99) 100),(R u100 (R Z1869 u99 99) 100)⟩,⟨Z2666,Z6731,Z2666,Z2666⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z4949,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1921 u69 69) u109 109),(R Z5782 u127 127),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨(R u84 Z2707 84),Z6879,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z291,Z4082,Z291,Z291⟩,⟨Z1047,Z5204,Z1047,Z1047⟩,⟨(R u57 Z2086 57),Z5857,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2907,Z7262,Z2907,Z2907⟩⟩,⟨⟨Z456,Z4654,Z456,Z456⟩,⟨(R u121 Z1268 121),Z5373,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2284,(R Z6208 u99 99),Z2284,Z2284⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z596 u92 92),Z4850,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1694 65),Z5573,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z6504,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z887 u20 20),Z5009,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1971 u110 110),Z5800,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2764,Z6899,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z312 7),(R Z4250 u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1097 u30 30),(R Z5276 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2185 u110 110),Z5972,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7486,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z485,(R Z4706 u127 127),Z485,Z485⟩,⟨(R u91 Z1378 91),(R Z5390 u109 109),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6280,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3319⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4866,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u100 Z1750 100),(R Z5717 u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2596,(R Z6604 u99 99),Z2596,Z2596⟩,Z3551⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨(R Z940 u20 20),Z5026,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2007 71),(R Z5825 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2826,Z7050,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z341 7),(R Z4390 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),Z5294,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2234,Z6040,Z2234,Z2234⟩,⟨(R u121 Z2964 121),Z7686,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4749,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),Z5406,(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32)⟩,⟨Z2427,Z6356,Z2427,Z2427⟩,Z3373⟩,⟨⟨(R Z699 u94 94),(R (R Z4882 u109 109) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1857 100),Z5741,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2635,Z6676,Z2635,Z2635⟩,Z3611⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3974,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1012 84),Z5043,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2059,Z5841,Z2059,Z2059⟩,⟨(R Z2872 u127 127),Z7185,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4586 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5311 u127 127),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2258,Z6120,Z2258,Z2258⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7847,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4791 u109 109),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1577 u32 32),(R Z5543 u109 109),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2485,Z6432,Z2485,Z2485⟩,Z3430⟩,⟨⟨Z765,Z4901,Z765,Z765⟩,⟨Z1876,(R Z5765 u109 109),Z1876,Z1876⟩,⟨Z2677,Z6748,Z2677,Z2677⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4969,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z5786,Z1925,Z1925⟩,⟨(R u100 (R u84 Z2711 84) 100),Z6886,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R Z295 u69 69),Z4094,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1067,Z5229,Z1067,Z1067⟩,⟨(R u121 Z2117 121),Z5863,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2914,(R Z7277 u99 99),Z2914,Z2914⟩⟩,⟨⟨Z469,(R Z4670 u127 127),Z469,Z469⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5377,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2291,Z6228,Z2291,Z2291⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z602,Z4854,Z602,Z602⟩,⟨(R Z1706 u99 99),(R Z5580 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2548 121),Z6520,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z897,(R Z5013 u109 109),Z897,Z897⟩,⟨(R Z1976 u110 110),(R Z5810 u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z2800 126),Z6980,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4278,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5280,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2189,Z5988,Z2189,Z2189⟩,⟨(R u121 Z2952 121),Z7565,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z489,(R Z4730 u127 127),Z489,Z489⟩,⟨(R u91 Z1385 91),(R Z5394 u109 109),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6296,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3324⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z4870,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1755,(R Z5728 u109 109),Z1755,Z1755⟩,⟨Z2610,Z6628,Z2610,Z2610⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5031 u109 109),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R u71 Z2019 71),(R Z5829 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2834,Z7116,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z361 71),Z4407,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),Z5299,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2239 u99 99),Z6056,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7728,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z547,Z4773,Z547,Z547⟩,⟨(R (R Z1469 u30 30) u61 61),Z5410,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6380,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3384⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4886,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u100 Z1861 100),(R Z5753 u109 109),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2652,Z6692,Z2652,Z2652⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4010,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5047,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u100 Z2067 100),Z5845,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z2876 u87 87) u127 127),Z7199,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4602,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1221 84),Z5335,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2271,(R Z6144 u99 99),Z2271,Z2271⟩,⟨(R u28 Z3091 28),Z7852,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u28 Z566 28),Z4795,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u96 Z1641 96),(R Z5551 u109 109),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2500,Z6448,Z2500,Z2500⟩,Z3446⟩,⟨⟨(R Z783 u32 32),Z4926,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1888,Z5769,Z1888,Z1888⟩,⟨Z2693,(R Z6757 u99 99),Z2693,Z2693⟩,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35381 ok35381)
